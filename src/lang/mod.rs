pub mod c_cpp;
pub mod config;
pub mod csharp;
mod embedded_sql;
pub mod extra;
pub mod go;
pub mod java;
pub mod kotlin;
pub mod pascal;
pub mod php;
pub mod python;
pub mod rust;
pub mod scala;
pub mod sql;
pub(crate) mod sql_scan;
pub mod ts_js;
pub mod vb;
pub mod web;

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FileFacts, Import, LangId, LocalBinding, MOD_NAMESPACE, ParamDef,
    PrimitiveType, ReceiverExpr, Span, SymbolDef, SymbolKind, TypeRef, TypeSource,
    normalize_type_name,
};
use crate::search::MAX_FILE_BYTES;

/// How a file's facts are read.
enum Read {
    /// The grammar for a file extension, and the walk over its tree.
    Tree(fn(&str) -> Language, fn(&Tree, &[u8], &mut FileFacts)),
    /// The walk alone: node, source, type and symbol around it.
    Walk(
        fn(&str) -> Language,
        fn(Node<'_>, &[u8], Option<&str>, Option<usize>, &mut FileFacts),
    ),
    /// A configuration format: the walk with the path of keys above the node.
    Keys(fn(&str) -> Language, config::Walk),
    Text(fn(&[u8], &mut FileFacts)),
}

pub struct LanguageLayer {
    pub id: LangId,
    pub extensions: &'static [&'static str],
    read: Read,
}

impl LanguageLayer {
    fn grammar(&self, ext: &str) -> Option<Language> {
        match self.read {
            Read::Tree(grammar, _) | Read::Walk(grammar, _) | Read::Keys(grammar, _) => {
                Some(grammar(ext))
            }
            Read::Text(_) => None,
        }
    }

    /// `tree` is of the file's grammar, `None` for a language read from its text.
    fn extract(&self, path: &Path, source: &[u8], tree: Option<&Tree>) -> FileFacts {
        let mut facts = FileFacts::empty(path, self.id);
        match (&self.read, tree) {
            (Read::Tree(_, extract), Some(tree)) => extract(tree, source, &mut facts),
            (Read::Walk(_, walk), Some(tree)) => {
                walk(tree.root_node(), source, None, None, &mut facts);
            }
            (Read::Keys(_, walk), Some(tree)) => config::extract(*walk, tree, source, &mut facts),
            (Read::Text(extract), _) => extract(source, &mut facts),
            _ => {}
        }
        facts
    }
}

const fn layer(id: LangId, extensions: &'static [&'static str], read: Read) -> LanguageLayer {
    LanguageLayer {
        id,
        extensions,
        read,
    }
}

static ALL_LANGUAGES: [LanguageLayer; 31] = [
    layer(
        LangId::Java,
        &["java"],
        Read::Tree(
            |_| tree_sitter_java::LANGUAGE.into(),
            |t, s, f| java::walk(t.root_node(), s, None, None, &HashMap::new(), f),
        ),
    ),
    layer(
        LangId::TypeScript,
        &["ts", "tsx", "mts", "cts"],
        Read::Tree(
            |ext| match ext.eq_ignore_ascii_case("tsx") {
                true => tree_sitter_typescript::LANGUAGE_TSX.into(),
                false => tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into(),
            },
            ts_js::extract,
        ),
    ),
    layer(
        LangId::JavaScript,
        &["js", "jsx", "mjs", "cjs"],
        Read::Tree(|_| tree_sitter_javascript::LANGUAGE.into(), ts_js::extract),
    ),
    layer(
        LangId::CSharp,
        &["cs"],
        Read::Tree(|_| tree_sitter_c_sharp::LANGUAGE.into(), csharp::extract),
    ),
    layer(
        LangId::Rust,
        &["rs"],
        Read::Tree(|_| tree_sitter_rust::LANGUAGE.into(), rust::extract),
    ),
    layer(
        LangId::Go,
        &["go"],
        Read::Tree(|_| tree_sitter_go::LANGUAGE.into(), go::extract),
    ),
    layer(
        LangId::C,
        &["c", "h"],
        Read::Walk(
            |ext| match ext.eq_ignore_ascii_case("h") {
                // `.h` is shared by C and C++; the C++ grammar also parses C headers, while the C
                // grammar loses every class and namespace in a C++ header.
                true => tree_sitter_cpp::LANGUAGE.into(),
                false => tree_sitter_c::LANGUAGE.into(),
            },
            c_cpp::walk,
        ),
    ),
    layer(
        LangId::Cpp,
        &["cpp", "cc", "cxx", "hpp", "hh", "hxx"],
        Read::Walk(|_| tree_sitter_cpp::LANGUAGE.into(), c_cpp::walk),
    ),
    layer(
        LangId::Python,
        &["py", "pyi"],
        Read::Walk(|_| tree_sitter_python::LANGUAGE.into(), python::walk),
    ),
    layer(
        LangId::Php,
        &["php"],
        Read::Walk(|_| tree_sitter_php::LANGUAGE_PHP.into(), php::walk),
    ),
    layer(
        LangId::Kotlin,
        &["kt", "kts"],
        Read::Tree(|_| tree_sitter_kotlin_ng::LANGUAGE.into(), kotlin::extract),
    ),
    layer(
        LangId::Scala,
        &["scala", "sc"],
        Read::Tree(|_| tree_sitter_scala::LANGUAGE.into(), scala::extract),
    ),
    layer(
        LangId::Pascal,
        &["pas", "pp", "dpr", "lpr"],
        Read::Tree(|_| tree_sitter_pascal::LANGUAGE.into(), pascal::extract),
    ),
    layer(LangId::VisualBasic, &["vb"], Read::Text(vb::extract)),
    layer(
        LangId::Ruby,
        &["rb", "rake", "gemspec", "ru"],
        Read::Tree(|_| tree_sitter_ruby::LANGUAGE.into(), extra::extract_ruby),
    ),
    layer(
        LangId::Swift,
        &["swift"],
        Read::Walk(|_| tree_sitter_swift::LANGUAGE.into(), extra::walk_swift),
    ),
    layer(
        LangId::Dart,
        &["dart"],
        Read::Walk(|_| tree_sitter_dart::LANGUAGE.into(), extra::walk_dart),
    ),
    layer(
        LangId::Lua,
        &["lua"],
        Read::Walk(|_| tree_sitter_lua::LANGUAGE.into(), extra::walk_lua),
    ),
    layer(
        LangId::Elixir,
        &["ex", "exs"],
        Read::Walk(|_| tree_sitter_elixir::LANGUAGE.into(), extra::walk_elixir),
    ),
    layer(
        LangId::Zig,
        &["zig"],
        Read::Walk(|_| tree_sitter_zig::LANGUAGE.into(), extra::walk_zig),
    ),
    layer(
        LangId::Bash,
        &["sh", "bash", "zsh"],
        Read::Tree(
            |_| tree_sitter_bash::LANGUAGE.into(),
            |t, s, f| extra::walk_bash(t.root_node(), s, None, f),
        ),
    ),
    layer(
        LangId::Markdown,
        &["md", "markdown"],
        Read::Tree(
            |_| tree_sitter_md::LANGUAGE.into(),
            |t, s, f| extra::walk_markdown(t.root_node(), s, f),
        ),
    ),
    layer(
        LangId::Proto,
        &["proto"],
        Read::Tree(
            |_| tree_sitter_proto::LANGUAGE.into(),
            |t, s, f| extra::walk_proto(t.root_node(), s, f),
        ),
    ),
    layer(
        LangId::Html,
        &["html", "htm", "vue", "svelte"],
        Read::Tree(|_| tree_sitter_html::LANGUAGE.into(), web::extract_html),
    ),
    layer(
        LangId::Css,
        &["css", "scss", "sass", "less"],
        Read::Tree(
            |ext| match ext.eq_ignore_ascii_case("css") {
                true => tree_sitter_css::LANGUAGE.into(),
                false => tree_sitter_scss::language(),
            },
            web::extract_css,
        ),
    ),
    layer(
        LangId::Sql,
        &["sql", "tsql", "psql", "ddl", "dml"],
        Read::Text(sql::extract),
    ),
    layer(
        LangId::Yaml,
        &["yaml", "yml"],
        Read::Keys(|_| tree_sitter_yaml::LANGUAGE.into(), config::walk_yaml),
    ),
    layer(
        LangId::Json,
        &["json", "jsonc"],
        Read::Keys(|_| tree_sitter_json::LANGUAGE.into(), config::walk_json),
    ),
    layer(
        LangId::Xml,
        &["xml"],
        Read::Keys(|_| tree_sitter_xml::LANGUAGE_XML.into(), config::walk_xml),
    ),
    layer(
        LangId::Toml,
        &["toml"],
        Read::Keys(|_| tree_sitter_toml_ng::LANGUAGE.into(), config::walk_toml),
    ),
    layer(
        LangId::Properties,
        &["properties"],
        Read::Keys(
            |_| tree_sitter_properties::LANGUAGE.into(),
            config::walk_properties,
        ),
    ),
];

pub fn all_languages() -> &'static [LanguageLayer] {
    &ALL_LANGUAGES
}

pub fn for_path(path: &Path) -> Option<&'static LanguageLayer> {
    let ext = path.extension()?.to_str()?;
    all_languages()
        .iter()
        .find(|layer| layer.extensions.iter().any(|e| e.eq_ignore_ascii_case(ext)))
}

/// Extensions scanned with the code. Configuration formats and Markdown are left out: every
/// `name` key in a `package.json` or heading in a README would otherwise turn up for each query
/// (a heading also counts as a def, which switches off bare-field and phrase lookups).
/// A Markdown file still outlines when named explicitly.
pub fn all_extensions() -> Vec<&'static str> {
    all_languages()
        .iter()
        .filter(|layer| !layer.id.is_config() && layer.id != LangId::Markdown)
        .flat_map(|layer| layer.extensions.iter().copied())
        .collect()
}

pub fn parse_file(path: &Path, source: &[u8]) -> Option<FileFacts> {
    let layer = for_path(path)?;
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    if let Some(lang) = layer.grammar(ext) {
        let mut parser = tree_sitter::Parser::new();
        parser.set_language(&lang).ok()?;
        let parsed = grammar_bytes(layer.id, source);
        let tree = c_header_fallback(layer.id, ext, &parsed, parser.parse(&*parsed, None)?);
        let tree = ts_generic_line_fallback(layer.id, ext, &parsed, tree);
        let tree = export_macro_fallback(layer.id, &parsed, tree);
        let tree = pascal_conditional_fallback(layer.id, &parsed, tree);
        extract_tree(layer, path, source, &tree)
    } else {
        Some(layer.extract(path, source, None))
    }
}

/// Module-level constants and variables (`const MaxItems = 10`, `static NAME`, `MAX = 3`), so a
/// file outline and a name query list them. Appended after the extractor's symbols, so call
/// sites' symbol indices stay valid.
// shortcut: Go, Rust, TS/JS, Python, C/C++, PHP, Kotlin and Bash only, top level plus Rust `mod`,
// C++ `namespace` and TS `namespace`/`declare module` bodies; add other grammars' node kinds
// when needed.
pub(crate) fn top_level_vars(lang: LangId, root: Node<'_>, src: &[u8]) -> Vec<SymbolDef> {
    let mut out = Vec::new();
    let mut cursor = root.walk();
    for child in root.named_children(&mut cursor) {
        collect_top_level_var(lang, child, src, &mut out);
    }
    out
}

fn collect_top_level_var(lang: LangId, node: Node<'_>, src: &[u8], out: &mut Vec<SymbolDef>) {
    let mut push = |name: Node<'_>, decl: Node<'_>, keyword: &str| {
        let mut span = node_span(decl);
        // `#define` owns its trailing newline, which would end it on the next line.
        if node_text(decl, src).ends_with('\n') && span.end_line > span.start_line {
            span.end_line -= 1;
        }
        out.push(SymbolDef {
            name: node_text(name, src).to_string(),
            kind: SymbolKind::Variable,
            signature: format!("{keyword}{}", compact_signature(src, decl, None)),
            span,
            ..Default::default()
        });
    };
    match (lang, node.kind()) {
        (LangId::Go, "const_declaration" | "var_declaration") => {
            let keyword = if node.kind() == "const_declaration" {
                "const "
            } else {
                "var "
            };
            let specs = named(node).into_iter().flat_map(|c| {
                if c.kind() == "var_spec_list" {
                    named(c)
                } else {
                    vec![c]
                }
            });
            for spec in specs.filter(|s| matches!(s.kind(), "const_spec" | "var_spec")) {
                let mut c = spec.walk();
                for name in spec.children_by_field_name("name", &mut c) {
                    push(name, spec, keyword);
                }
            }
        }
        (LangId::Rust, "const_item" | "static_item" | "macro_definition") => {
            if let Some(name) = node.child_by_field_name("name") {
                push(name, node, "");
            }
        }
        // `mod` blocks are named scopes: list the module, then what it declares.
        (LangId::Rust, "mod_item") => {
            if let Some(name) = node.child_by_field_name("name") {
                push(name, node, "");
            }
            if let Some(body) = node.child_by_field_name("body") {
                // The signature is the `mod name` header, not the whole inlined body.
                if let Some(last) = out.last_mut() {
                    last.signature = compact_signature(src, node, Some(body.start_byte()));
                }
                for child in named(body) {
                    collect_top_level_var(lang, child, src, out);
                }
            }
        }
        // `namespace NS { .. }` and `declare module "x" { .. }`: list a named namespace, then
        // what it declares.
        (LangId::TypeScript, "ambient_declaration")
        | (LangId::TypeScript | LangId::JavaScript, "expression_statement") => {
            for child in named(node) {
                collect_top_level_var(lang, child, src, out);
            }
        }
        (LangId::TypeScript, "internal_module" | "module") => {
            let body = node.child_by_field_name("body");
            if let Some(name) = node
                .child_by_field_name("name")
                .filter(|n| matches!(n.kind(), "identifier" | "nested_identifier"))
            {
                push(name, node, "");
                if let Some(last) = out.last_mut() {
                    last.decl.modifiers |= MOD_NAMESPACE;
                    if let Some(b) = body {
                        last.signature = compact_signature(src, node, Some(b.start_byte()));
                    }
                }
            }
            for child in body.map(named).unwrap_or_default() {
                collect_top_level_var(lang, child, src, out);
            }
        }
        // CommonJS `exports.LIMIT = 5`, `module.exports.LIMIT = 5`.
        (LangId::TypeScript | LangId::JavaScript, "assignment_expression") => {
            // `exports.f = function () {}` is already a function symbol.
            let is_fn = (node.child_by_field_name("right")).is_some_and(|r| {
                matches!(
                    r.kind(),
                    "arrow_function" | "function_expression" | "generator_function"
                )
            });
            if let Some(name) = node
                .child_by_field_name("left")
                .filter(|l| l.kind() == "member_expression" && !is_fn)
                .filter(|l| {
                    l.child_by_field_name("object")
                        .is_some_and(|o| matches!(node_text(o, src), "exports" | "module.exports"))
                })
                .and_then(|l| l.child_by_field_name("property"))
            {
                push(name, node, "");
            }
        }
        (LangId::TypeScript | LangId::JavaScript, "export_statement") => {
            if let Some(decl) = node.child_by_field_name("declaration") {
                collect_top_level_var(lang, decl, src, out);
            }
        }
        (
            LangId::TypeScript | LangId::JavaScript,
            "lexical_declaration" | "variable_declaration",
        ) => {
            for d in named(node)
                .into_iter()
                .filter(|d| d.kind() == "variable_declarator")
            {
                // `const f = () => ...` is already a function symbol.
                let is_fn = d.child_by_field_name("value").is_some_and(|v| {
                    matches!(
                        v.kind(),
                        "arrow_function"
                            | "function_expression"
                            | "generator_function"
                            | "function"
                    )
                });
                if let Some(name) = d
                    .child_by_field_name("name")
                    .filter(|n| n.kind() == "identifier")
                    && !is_fn
                {
                    push(name, node, "");
                }
            }
        }
        (LangId::Python, "expression_statement") => {
            if let Some(name) = node
                .named_child(0)
                .filter(|a| a.kind() == "assignment")
                .and_then(|a| a.child_by_field_name("left"))
                .filter(|l| l.kind() == "identifier")
            {
                push(name, node, "");
            }
        }
        // `if TYPE_CHECKING:`, `try: .. except ImportError:` still bind module-level names; the
        // first binding is the definition, a later one (`has_json = True`) a write.
        (
            LangId::Python,
            "if_statement" | "elif_clause" | "else_clause" | "try_statement" | "except_clause"
            | "finally_clause" | "block",
        ) => {
            for child in named(node) {
                let mut nested = Vec::new();
                collect_top_level_var(lang, child, src, &mut nested);
                nested.retain(|d| !out.iter().any(|o| o.name == d.name));
                out.extend(nested);
            }
        }
        (LangId::C | LangId::Cpp, "preproc_function_def") => {
            if let Some(name) = node.child_by_field_name("name") {
                push(name, node, "");
            }
        }
        (LangId::Cpp, "template_declaration") => {
            for child in named(node) {
                collect_top_level_var(lang, child, src, out);
            }
        }
        (LangId::Cpp, "alias_declaration" | "concept_definition") => {
            if let Some(name) = node.child_by_field_name("name") {
                push(name, node, "");
            }
        }
        // `typedef struct S S_t;`, `typedef int myint;`: a typedef of an anonymous struct body or of a
        // bare type name is already a type or an import alias.
        (LangId::C | LangId::Cpp, "type_definition") => {
            let plain = node.child_by_field_name("type").is_some_and(|t| {
                t.kind() != "type_identifier"
                    && (t.child_by_field_name("body").is_none()
                        || t.child_by_field_name("name").is_some())
            });
            // `typedef struct item { .. } item;` is the type `item` already.
            let tag = (node.child_by_field_name("type"))
                .filter(|t| t.child_by_field_name("body").is_some())
                .and_then(|t| t.child_by_field_name("name"));
            // `typedef void (*handler)(int);`, `typedef int vec3[3];`; a pointer's is an alias of
            // the type it points to.
            let written = node.child_by_field_name("declarator");
            let (mut name, mut own) = (written, false);
            while let Some(d) = name.filter(|d| d.kind() != "type_identifier") {
                own |= matches!(d.kind(), "function_declarator" | "array_declarator");
                name = (d.child_by_field_name("declarator")).or_else(|| d.named_child(0));
            }
            if (own || plain && name == written)
                && let Some(name) =
                    name.filter(|d| tag.is_none_or(|t| node_text(t, src) != node_text(*d, src)))
            {
                push(name, node, "");
            }
        }
        (LangId::Cpp, "namespace_definition") => {
            let body = node.child_by_field_name("body");
            if let Some(name) = node.child_by_field_name("name") {
                push(name, node, "");
                if let Some(last) = out.last_mut() {
                    last.decl.modifiers |= MOD_NAMESPACE;
                    if let Some(b) = body {
                        last.signature = compact_signature(src, node, Some(b.start_byte()));
                    }
                }
            }
            for child in body.map(named).unwrap_or_default() {
                collect_top_level_var(lang, child, src, out);
            }
        }
        (LangId::C | LangId::Cpp, "preproc_def") => {
            // An include guard (`#ifndef API_H` / `#define API_H`) is no constant.
            let guard = (node.parent())
                .filter(|p| {
                    p.kind() == "preproc_ifdef" && node.child_by_field_name("value").is_none()
                })
                .and_then(|p| p.child_by_field_name("name"));
            if let Some(name) = (node.child_by_field_name("name"))
                .filter(|n| guard.is_none_or(|g| node_text(g, src) != node_text(*n, src)))
            {
                push(name, node, "");
            }
        }
        // `#ifndef API_H .. #endif`, `extern "C" { .. }`: what they hold is top level.
        (
            LangId::C | LangId::Cpp,
            "preproc_ifdef"
            | "preproc_if"
            | "preproc_else"
            | "preproc_elif"
            | "preproc_elifdef"
            | "linkage_specification"
            | "declaration_list",
        ) => {
            for child in named(node) {
                collect_top_level_var(lang, child, src, out);
            }
        }
        (LangId::C | LangId::Cpp, "declaration") => {
            let mut c = node.walk();
            for mut d in node.children_by_field_name("declarator", &mut c) {
                // `int *p = 0;` nests the name under init/pointer/array declarators; a
                // `function_declarator` is a prototype, not a variable.
                loop {
                    let inner = d.child_by_field_name("declarator");
                    d = match (d.kind(), inner) {
                        (
                            "init_declarator" | "pointer_declarator" | "array_declarator",
                            Some(i),
                        ) => i,
                        // `void (*on_free)(void *);`: a pointer to a function is a variable.
                        ("function_declarator", Some(i))
                            if i.kind() == "parenthesized_declarator" =>
                        {
                            match i
                                .named_child(0)
                                .filter(|p| p.kind() == "pointer_declarator")
                            {
                                Some(p) => p,
                                None => break,
                            }
                        }
                        _ => break,
                    };
                }
                if d.kind() == "identifier" {
                    push(d, node, "");
                }
            }
        }
        (LangId::Php, "const_declaration") => {
            for el in named(node)
                .into_iter()
                .filter(|e| e.kind() == "const_element")
            {
                if let Some(name) = named(el).into_iter().find(|n| n.kind() == "name") {
                    push(name, node, "");
                }
            }
        }
        // `export API_URL=..`, `readonly MAX=3`, `A=1 B=2`: assignments nested in a wrapper node.
        (LangId::Bash, "declaration_command" | "variable_assignments") => {
            for child in named(node) {
                collect_top_level_var(lang, child, src, out);
            }
        }
        (LangId::Bash, "variable_assignment") => {
            if let Some(name) = node.child_by_field_name("name") {
                push(name, node, "");
            }
        }
        (LangId::Kotlin, "property_declaration") => {
            if let Some(name) = named(node)
                .into_iter()
                .find(|n| n.kind() == "variable_declaration")
                .and_then(|v| named(v).into_iter().find(|n| n.kind() == "identifier"))
            {
                push(name, node, "");
            }
        }
        _ => {}
    }
}

pub fn named<'a>(n: Node<'a>) -> Vec<Node<'a>> {
    let mut c = n.walk();
    n.named_children(&mut c).collect()
}

/// tree-sitter-typescript inserts no automatic `;` before `<`, so members starting a line with
/// generic params (`<T>(x: T): R` overloads) fail to parse and recovery drops every later
/// declaration. Retry with `;` in the indentation before such lines (same length, so spans
/// hold) and keep the result only if it parses cleanly. Not for `.tsx`, where `<` starts JSX.
fn ts_generic_line_fallback(
    id: LangId,
    ext: &str,
    source: &[u8],
    tree: tree_sitter::Tree,
) -> tree_sitter::Tree {
    if id != LangId::TypeScript || ext.eq_ignore_ascii_case("tsx") || !tree.root_node().has_error()
    {
        return tree;
    }
    let mut patched = source.to_vec();
    let mut changed = false;
    let mut line_start = 0;
    for (i, &b) in source.iter().enumerate() {
        match b {
            b'\n' => line_start = i + 1,
            b'<' if i > line_start
                && source[line_start..i]
                    .iter()
                    .all(|c| matches!(c, b' ' | b'\t')) =>
            {
                patched[i - 1] = b';';
                changed = true;
            }
            _ => {}
        }
    }
    if !changed {
        return tree;
    }
    let mut parser = tree_sitter::Parser::new();
    if parser
        .set_language(&tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into())
        .is_err()
    {
        return tree;
    }
    match parser.parse(&patched, None) {
        Some(t) if !t.root_node().has_error() => t,
        _ => tree,
    }
}

/// `class TINYXML2_LIB XMLNode : public Base {`: tree-sitter has no rule for an export macro
/// between the keyword and the name (`Q_CORE_EXPORT`, `FOO_API`) and loses the whole class body.
/// Nor for one around a result type (`CJSON_PUBLIC(char *) cJSON_Print(..)`): only `char *` stays.
/// Blanking the macro keeps every byte offset, so facts still slice the original source.
// shortcut: one ALL_CAPS macro without arguments; `class ALIGN(8) Foo {` still misparses.
fn export_macro_fallback(id: LangId, source: &[u8], tree: tree_sitter::Tree) -> tree_sitter::Tree {
    if !matches!(id, LangId::C | LangId::Cpp) || !tree.root_node().has_error() {
        return tree;
    }
    let word = |i: usize| skip(source, i, |b| b.is_ascii_alphanumeric() || *b == b'_');
    let space = |i: usize| skip(source, i, u8::is_ascii_whitespace);
    let caps = |a: usize, b: usize| {
        source.get(a..b).is_some_and(|m| {
            m.first().is_some_and(u8::is_ascii_uppercase)
                && m.iter()
                    .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || *b == b'_')
        })
    };
    let mut patched: Option<Vec<u8>> = None;
    let mut i = 0;
    while i < source.len() {
        let end = word(i);
        if end == i {
            i += 1;
            continue;
        }
        let (m0, m1) = (space(end), word(space(end)));
        let (n0, n1) = (space(m1), word(space(m1)));
        let next = source.get(space(n1)..).unwrap_or_default();
        if source
            .get(i..end)
            .is_some_and(|w| w == b"class" || w == b"struct")
            && m0 > end
            && n0 > m1
            && n1 > n0
            // `struct POINT pt{0, 0}` / `struct RECT r : rects`: an ALL_CAPS type, not a macro.
            && source.get(n0).is_some_and(u8::is_ascii_uppercase)
            && caps(m0, m1)
            && (next.starts_with(b"{") || (next.starts_with(b":") && !next.starts_with(b"::")))
        {
            let buf = patched.get_or_insert_with(|| source.to_vec());
            if let Some(m) = buf.get_mut(m0..m1) {
                m.fill(b' ');
            }
        }
        if caps(i, end)
            && source.get(end) == Some(&b'(')
            && source[..i]
                .iter()
                .rev()
                .find(|b| !matches!(b, b' ' | b'\t'))
                .is_none_or(|b| *b == b'\n')
        {
            // The type, `)`, and on the same line `name(`.
            let close = skip(source, end + 1, |b| {
                b.is_ascii_alphanumeric() || matches!(b, b'_' | b' ' | b'*' | b'&' | b':')
            });
            let f0 = skip(source, close + 1, |b| *b == b' ');
            let f1 = word(f0);
            // `FOREACH(k) use(k);` in a body is a loop, not a declaration.
            let in_body = || {
                let at = tree.root_node().descendant_for_byte_range(i, end);
                std::iter::successors(at, Node::parent).any(|n| n.kind() == "compound_statement")
            };
            if close > end + 1
                && source.get(close) == Some(&b')')
                && f1 > f0
                && source.get(f1) == Some(&b'(')
                && !in_body()
            {
                let buf = patched.get_or_insert_with(|| source.to_vec());
                buf[i..=end].fill(b' ');
                buf[close] = b' ';
                // The declaration still starts at the macro, so its text is read whole.
                if end - i >= 5 {
                    buf[i..i + 5].copy_from_slice(b"const");
                }
            }
        }
        i = end;
    }
    let Some(patched) = patched else {
        return tree;
    };
    let mut parser = tree_sitter::Parser::new();
    if parser.set_language(&tree.language()).is_err() {
        return tree;
    }
    match parser.parse(patched, None) {
        // Blanking a real ALL_CAPS type (`struct POINT Origin{0, 0};`) makes the parse worse.
        Some(t) if error_count(&t) < error_count(&tree) => t,
        _ => tree,
    }
}

/// `uses {$IF DEFINED(FPC)} RTTI; {$ELSE} System.Rtti; {$ENDIF}`: the grammar reads both
/// branches as one clause and loses the whole unit. Blanking every `{$ELSE}` branch keeps the
/// first one; newlines stay, so offsets and line numbers still slice the original source.
// shortcut: no `(*$IF*)` directives and none inside strings or comments; the patched parse is
// kept only when it has fewer errors.
fn pascal_conditional_fallback(
    id: LangId,
    source: &[u8],
    tree: tree_sitter::Tree,
) -> tree_sitter::Tree {
    if id != LangId::Pascal || !tree.root_node().has_error() {
        return tree;
    }
    let mut patched = source.to_vec();
    // Per open `{$IF`: whether it sits in a `uses` clause, and where its `{$ELSE}` began. Other
    // branches (`{$IFDEF X} TWin = class .. {$ELSE} TPosix = class ..`) hold real definitions.
    let mut open: Vec<(bool, Option<usize>)> = Vec::new();
    let mut changed = false;
    let mut i = 0;
    while i < source.len() {
        if !source[i..].starts_with(b"{$") {
            i += 1;
            continue;
        }
        let end = source[i..]
            .iter()
            .position(|&b| b == b'}')
            .map_or(source.len(), |p| i + p + 1);
        let word: String = source[i + 2..end]
            .iter()
            .take_while(|b| b.is_ascii_alphabetic())
            .map(|b| b.to_ascii_lowercase() as char)
            .collect();
        match word.as_str() {
            "if" | "ifdef" | "ifndef" | "ifopt" => {
                let head = String::from_utf8_lossy(&source[..i]).to_ascii_lowercase();
                let in_uses = head
                    .rfind("uses")
                    .is_some_and(|u| head.rfind(';').is_none_or(|s| u > s));
                open.push((in_uses, None));
            }
            "else" | "elseif" => {
                if let Some((true, top @ None)) = open.last_mut() {
                    *top = Some(i);
                }
            }
            "endif" | "ifend" => {
                if let Some((_, Some(start))) = open.pop() {
                    for b in &mut patched[start..end] {
                        if !matches!(b, b'\n' | b'\r') {
                            *b = b' ';
                        }
                    }
                    changed = true;
                }
            }
            _ => {}
        }
        i = end;
    }
    if !changed {
        return tree;
    }
    let mut parser = tree_sitter::Parser::new();
    if parser.set_language(&tree.language()).is_err() {
        return tree;
    }
    match parser.parse(patched, None) {
        Some(t) if error_count(&t) < error_count(&tree) => t,
        _ => tree,
    }
}

/// Drops the bare method refs from index `from` on that name one of `own`: names bound in a
/// function literal outside any function, which no symbol's `locals` holds.
fn drop_bound_refs(facts: &mut FileFacts, from: usize, own: &[String]) {
    let mut i = 0;
    facts.method_refs.retain(|r| {
        i += 1;
        i <= from || r.receiver.is_some() || !own.contains(&r.callee_name)
    });
}

fn error_count(tree: &tree_sitter::Tree) -> usize {
    let mut n = 0;
    let mut c = tree.walk();
    loop {
        let node = c.node();
        if node.is_error() || node.is_missing() {
            n += 1;
        }
        // Skip subtrees without errors; only error branches need a visit.
        if node.has_error() && c.goto_first_child() {
            continue;
        }
        while !c.goto_next_sibling() {
            if !c.goto_parent() {
                return n;
            }
        }
    }
}

fn skip(src: &[u8], mut i: usize, f: impl Fn(&u8) -> bool) -> usize {
    while src.get(i).is_some_and(&f) {
        i += 1;
    }
    i
}

/// `.h` parses as C++ first; a pure C header that uses C++ keywords as names
/// (`struct node *new`, `int class`) breaks that grammar, so it falls back to C when C parses
/// cleanly.
fn c_header_fallback(
    id: LangId,
    ext: &str,
    source: &[u8],
    tree: tree_sitter::Tree,
) -> tree_sitter::Tree {
    if id != LangId::C || !ext.eq_ignore_ascii_case("h") || !tree.root_node().has_error() {
        return tree;
    }
    let mut parser = tree_sitter::Parser::new();
    if parser
        .set_language(&tree_sitter_c::LANGUAGE.into())
        .is_err()
    {
        return tree;
    }
    match parser.parse(source, None) {
        Some(c) if !c.root_node().has_error() => c,
        _ => tree,
    }
}

/// The name `new T<A>(..)` is a call of.
fn created(t: &str) -> String {
    let t = crate::ir::normalize_type_name(t);
    t.rsplit('.').next().unwrap_or(&t).to_string()
}

/// The names of the calls whose results the receiver `r` is made of; with `ts`, of the
/// constructors too (their arguments bind the type parameters of a TypeScript class).
fn chain_methods(
    r: &crate::ir::ReceiverExpr,
    ts: bool,
    out: &mut std::collections::HashSet<String>,
) {
    use crate::ir::ReceiverExpr as R;
    match r {
        R::Constructed(t) if ts => {
            out.insert(created(t));
        }
        R::CallChain {
            receiver, method, ..
        }
        | R::Lookup {
            receiver, method, ..
        } => {
            out.insert(method.clone());
            receiver.iter().for_each(|r| chain_methods(r, ts, out));
        }
        R::Element(r) | R::Field(r, _) => chain_methods(r, ts, out),
        R::Either(a, b) => {
            chain_methods(a, ts, out);
            chain_methods(b, ts, out);
        }
        _ => {}
    }
}

/// The same for a local's source (`var w = Id(x)`, `foreach (var m in Many(x))`).
fn source_methods(
    s: &crate::ir::TypeSource,
    ts: bool,
    out: &mut std::collections::HashSet<String>,
) {
    use crate::ir::TypeSource as T;
    match s {
        T::Constructed(t) if ts => {
            out.insert(created(t));
        }
        T::CallReturn {
            receiver, method, ..
        } => {
            out.insert(method.clone());
            receiver.iter().for_each(|r| chain_methods(r, ts, out));
        }
        T::ElementOf(r) | T::Receiver(r) | T::FieldAccess { receiver: r, .. } => {
            chain_methods(r, ts, out)
        }
        T::Branch(s) => source_methods(s, ts, out),
        T::OneOf(v) => v.iter().for_each(|s| source_methods(s, ts, out)),
        T::Within { of, .. } => source_methods(of, ts, out),
        // C# finds the call by the lambda it passes (`takes`).
        T::CallbackParam {
            receiver, method, ..
        } if ts => {
            out.insert(method.clone());
            receiver.iter().for_each(|r| chain_methods(r, ts, out));
        }
        _ => {}
    }
}

/// The same for an argument.
fn arg_methods(a: &crate::ir::ArgExpr, out: &mut std::collections::HashSet<String>) {
    use crate::ir::ArgExpr as A;
    match a {
        A::Constructed(t) => {
            out.insert(created(t));
        }
        A::Call {
            receiver, method, ..
        } => {
            out.insert(method.clone());
            receiver.iter().for_each(|r| chain_methods(r, true, out));
        }
        A::Member { receiver, .. } => chain_methods(receiver, true, out),
        A::Named { value, .. } => arg_methods(value, out),
        A::Lambda {
            body: Some((_, e)), ..
        } => chain_methods(e, true, out),
        _ => {}
    }
}

type ParsedFile = (PathBuf, String, FileFacts);

/// Source bytes whose parses one query keeps.
const MAX_KEPT_BYTES: usize = 16 * 1024 * 1024;

/// The files a query has parsed, untrimmed, and the size of their sources.
#[derive(Default)]
struct Kept(HashMap<PathBuf, ParsedFile>, usize);

thread_local! {
    static KEPT: Cell<Option<Kept>> = const { Cell::new(None) };
}

/// Runs `f`, the lookups of one query (an `impact`, a list of names), which ask for one name after
/// another in much the same files: each file is parsed once (up to `MAX_KEPT_BYTES`).
pub(crate) fn with_kept_parses<T>(f: impl FnOnce() -> T) -> T {
    let outer = KEPT.replace(Some(Kept::default()));
    let out = f();
    KEPT.set(outer);
    out
}

/// Reads and parses a batch of files in parallel using `std::thread::scope`,
/// reusing one `tree_sitter::Parser` per worker thread with lock-free work stealing.
/// With `focus`, only calls and method refs of that name, plus calls made inside symbols of
/// that name or owner (their callees), are kept: one query looks up one name, and every call of
/// a large repo would dominate memory.
pub fn parse_files_parallel(paths: &[PathBuf], focus: Option<&str>) -> Vec<ParsedFile> {
    let Some(mut kept) = KEPT.take() else {
        return parse_all(paths, focus, |item| trim(item, focus));
    };
    let (known, new): (Vec<PathBuf>, Vec<PathBuf>) =
        paths.iter().cloned().partition(|p| kept.0.contains_key(p));
    let known = crate::search::par_map(&known, |p| {
        kept.0.get(p).map(|item| trim(item.clone(), focus))
    });
    let mut out: Vec<ParsedFile> = known.into_iter().flatten().flatten().collect();
    let room = MAX_KEPT_BYTES.saturating_sub(kept.1);
    let taken = AtomicUsize::new(0);
    let parsed = parse_all(&new, focus, |item| {
        let len = item.1.len();
        let keep = taken.fetch_add(len, Ordering::Relaxed) + len <= room;
        (keep.then(|| item.clone()), trim(item, focus))
    });
    for (whole, item) in parsed {
        if let Some(whole) = whole {
            kept.1 += whole.1.len();
            kept.0.insert(whole.0.clone(), whole);
        }
        out.push(item);
    }
    KEPT.set(Some(kept));
    out
}

/// Leaves of a parsed file the calls a query for `focus` reads.
fn trim(mut item: ParsedFile, focus: Option<&str>) -> ParsedFile {
    if let Some(name) = focus {
        let f = &mut item.2;
        let is = |s: &str| crate::ir::eq_ignore_case(s, name);
        // `getLastName()` / `setLastName(x)` for a `lastName` field query.
        let accessor = |s: &str| {
            ["get", "is", "set"]
                .iter()
                .any(|p| s.strip_prefix(p).is_some_and(is))
        };
        let indexer = f.lang == LangId::CSharp;
        let java = f.lang == LangId::Java;
        let ts = matches!(
            f.lang,
            LangId::TypeScript | LangId::JavaScript | LangId::Html
        );
        let inside: Vec<bool> = f
            .symbols
            .iter()
            .map(|s| is(&s.name) || s.owner_type.as_deref().is_some_and(is))
            .collect();
        let wanted = |c: &crate::ir::CallSite| {
            is(&c.callee_name)
                || accessor(&c.callee_name)
                // C# `p[i]` sites: a subscript's types are read from them.
                || (indexer && c.callee_name == "this")
                || c.enclosing_symbol
                    .is_some_and(|i| inside.get(i).copied().unwrap_or(false))
        };
        // Sites a kept call depends on stay too: the call its receiver is a result of (its
        // arguments bind the type parameters), Java `run(c -> c.m())` and C#
        // `Inf.Map(a, x => x.Cnt())`, the call whose lambda binds the receiver.
        let follows = indexer || java || ts;
        let mut chain = std::collections::HashSet::new();
        let mut lambdas = std::collections::HashSet::new();
        if follows {
            for c in f.calls.iter().filter(|c| wanted(c)) {
                (c.receiver.iter()).for_each(|r| chain_methods(r, ts, &mut chain));
                if java && let Some(crate::ir::ReceiverExpr::Ident(n)) = &c.receiver {
                    let locals = match c.enclosing_symbol.and_then(|i| f.symbols.get(i)) {
                        Some(s) => s.locals.as_slice(),
                        None => f.top_locals.as_slice(),
                    };
                    for l in locals.iter().filter(|l| l.name == *n) {
                        if let crate::ir::TypeSource::CallbackParam { method, .. } = &l.source {
                            chain.insert(method.clone());
                        }
                    }
                }
            }
        }
        if indexer || ts {
            for l in f
                .symbols
                .iter()
                .flat_map(|s| &s.locals)
                .chain(&f.top_locals)
            {
                source_methods(&l.source, ts, &mut chain);
                if indexer
                    && matches!(
                        l.source,
                        crate::ir::TypeSource::CallbackParam {
                            param_index: Some(_),
                            ..
                        }
                    )
                {
                    lambdas.insert(l.decl_byte);
                }
            }
        }
        if ts {
            (f.types.iter().flat_map(|t| &t.fields))
                .filter_map(|x| x.init.as_ref())
                .for_each(|i| source_methods(i, ts, &mut chain));
            // `wrap(list(new Repo()))`: an argument's type may take its own arguments.
            let mut seen = vec![false; f.calls.len()];
            loop {
                let known = chain.len();
                for (c, seen) in f.calls.iter().zip(&mut seen) {
                    if !*seen && (wanted(c) || chain.contains(c.callee_name.as_str())) {
                        *seen = true;
                        c.args.iter().for_each(|a| arg_methods(a, &mut chain));
                    }
                }
                if chain.len() == known {
                    break;
                }
            }
        }
        // C# `Inf.Map(a, x => x.Cnt())`: `x` is typed from the other arguments of the call
        // its lambda is passed to, so that site stays too.
        let takes = |c: &crate::ir::CallSite| {
            c.args
                .iter()
                .any(|a| matches!(a, crate::ir::ArgExpr::Lambda { at, .. } if lambdas.contains(at)))
        };
        f.sql_uses.retain(|u| wanted(&u.site));
        f.calls.retain(|c| {
            wanted(c)
                || (follows && chain.contains(c.callee_name.as_str()))
                || (indexer && takes(c))
        });
        f.method_refs.retain(|r| is(&r.callee_name));
        f.generics.rust_implied.retain(|r| is(&r.callee));
    }
    item
}

/// `done` of each file, on the thread that parsed it.
fn parse_all<T: Send>(
    paths: &[PathBuf],
    focus: Option<&str>,
    done: impl Fn(ParsedFile) -> T + Sync,
) -> Vec<T> {
    if paths.is_empty() {
        return Vec::new();
    }
    if paths.len() <= 2 {
        let mut parser = tree_sitter::Parser::new();
        let mut cur_lang: Option<(&'static str, LangId)> = None;
        return paths
            .iter()
            .filter_map(|p| parse_one_reusing(p, &mut parser, &mut cur_lang, focus))
            .map(&done)
            .collect();
    }

    let n_threads = crate::search::worker_threads().min(paths.len());
    let next = AtomicUsize::new(0);
    // Read first, then parse the largest files first: a large file picked up last kept the
    // other threads idle for most of a load.
    let mut read: Vec<(usize, String)> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..n_threads)
            .map(|_| {
                scope.spawn(|| {
                    let mut out = Vec::new();
                    loop {
                        let idx = next.fetch_add(1, Ordering::Relaxed);
                        let Some(path) = paths.get(idx) else {
                            break;
                        };
                        if crate::search::cancelled() {
                            break;
                        }
                        if for_path(path).is_some()
                            && let Some(content) = read_source_utf8_or_cp1250(path)
                        {
                            out.push((idx, content));
                        }
                    }
                    out
                })
            })
            .collect();
        (handles.into_iter())
            .filter_map(|h| h.join().ok())
            .flatten()
            .collect()
    });
    read.sort_by_key(|(i, c)| (std::cmp::Reverse(c.len()), *i));
    let work = Mutex::new(read.into_iter());

    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            handles.push(scope.spawn(|| {
                let mut parser = tree_sitter::Parser::new();
                let mut cur_lang: Option<(&'static str, LangId)> = None;
                let mut out = Vec::new();
                while let Some((idx, content)) = work.lock().ok().and_then(|mut w| w.next()) {
                    let Some(path) = paths.get(idx) else {
                        continue;
                    };
                    if crate::search::cancelled() {
                        break;
                    }
                    if let Some(item) = parse_read(path, content, &mut parser, &mut cur_lang, focus)
                    {
                        out.push(done(item));
                    }
                }
                out
            }));
        }
        let mut all = Vec::with_capacity(paths.len());
        for h in handles {
            if let Ok(part) = h.join() {
                all.extend(part);
            }
        }
        all
    })
}

const CP1250_HIGH: [char; 128] = [
    '\u{20AC}', '\u{FFFD}', '\u{201A}', '\u{FFFD}', '\u{201E}', '\u{2026}', '\u{2020}', '\u{2021}',
    '\u{FFFD}', '\u{2030}', '\u{0160}', '\u{2039}', '\u{015A}', '\u{0164}', '\u{017D}', '\u{0179}',
    '\u{FFFD}', '\u{2018}', '\u{2019}', '\u{201C}', '\u{201D}', '\u{2022}', '\u{2013}', '\u{2014}',
    '\u{FFFD}', '\u{2122}', '\u{0161}', '\u{203A}', '\u{015B}', '\u{0165}', '\u{017E}', '\u{017A}',
    '\u{00A0}', '\u{02C7}', '\u{02D8}', '\u{0141}', '\u{00A4}', '\u{0104}', '\u{00A6}', '\u{00A7}',
    '\u{00A8}', '\u{00A9}', '\u{015E}', '\u{00AB}', '\u{00AC}', '\u{00AD}', '\u{00AE}', '\u{017B}',
    '\u{00B0}', '\u{00B1}', '\u{02DB}', '\u{0142}', '\u{00B4}', '\u{00B5}', '\u{00B6}', '\u{00B7}',
    '\u{00B8}', '\u{0105}', '\u{015F}', '\u{00BB}', '\u{013D}', '\u{02DD}', '\u{013E}', '\u{017C}',
    '\u{0154}', '\u{00C1}', '\u{00C2}', '\u{0102}', '\u{00C4}', '\u{0139}', '\u{0106}', '\u{00C7}',
    '\u{010C}', '\u{00C9}', '\u{0118}', '\u{00CB}', '\u{011A}', '\u{00CD}', '\u{00CE}', '\u{010E}',
    '\u{0110}', '\u{0143}', '\u{0147}', '\u{00D3}', '\u{00D4}', '\u{0150}', '\u{00D6}', '\u{00D7}',
    '\u{0158}', '\u{016E}', '\u{00DA}', '\u{0170}', '\u{00DC}', '\u{00DD}', '\u{0162}', '\u{00DF}',
    '\u{0155}', '\u{00E1}', '\u{00E2}', '\u{0103}', '\u{00E4}', '\u{013A}', '\u{0107}', '\u{00E7}',
    '\u{010D}', '\u{00E9}', '\u{0119}', '\u{00EB}', '\u{011B}', '\u{00ED}', '\u{00EE}', '\u{010F}',
    '\u{0111}', '\u{0144}', '\u{0148}', '\u{00F3}', '\u{00F4}', '\u{0151}', '\u{00F6}', '\u{00F7}',
    '\u{0159}', '\u{016F}', '\u{00FA}', '\u{0171}', '\u{00FC}', '\u{00FD}', '\u{0163}', '\u{02D9}',
];

pub fn read_source_utf8_or_cp1250(path: &Path) -> Option<String> {
    let mut bytes = crate::vfs::read_file_capped(path, MAX_FILE_BYTES)?;
    if bytes.contains(&0) {
        return None;
    }
    if bytes.starts_with(b"\xEF\xBB\xBF") {
        bytes.drain(..3);
    }
    Some(String::from_utf8(bytes).unwrap_or_else(|err| decode_cp1250(err.as_bytes())))
}

/// The Windows-1250 byte of a non-ASCII `c`, if that encoding has one.
pub fn encode_cp1250(c: char) -> Option<u8> {
    let i = CP1250_HIGH
        .iter()
        .position(|&h| h == c && c != '\u{FFFD}')?;
    u8::try_from(i + 0x80).ok()
}

/// `bytes` read as Windows-1250, the legacy encoding of Czech sources.
pub fn decode_cp1250(bytes: &[u8]) -> String {
    bytes
        .iter()
        .map(|&b| match b.checked_sub(0x80) {
            Some(i) => CP1250_HIGH[i as usize],
            None => b as char,
        })
        .collect()
}

/// tree-sitter-properties keeps its scanner's end-of-file flag in a C global: two threads
/// parsing at once flip it for each other and read end-of-file tokens until memory runs out.
static PROPERTIES_PARSE: Mutex<()> = Mutex::new(());

// No wall-clock limit: it would make results depend on machine load. Only cancellation aborts.
fn parse_bytes_bounded(parser: &mut tree_sitter::Parser, id: LangId, bytes: &[u8]) -> Option<Tree> {
    let _alone = (id == LangId::Properties).then(|| {
        PROPERTIES_PARSE
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    });
    let mut progress = |_: &tree_sitter::ParseState| {
        if crate::search::cancelled() {
            std::ops::ControlFlow::Break(())
        } else {
            std::ops::ControlFlow::Continue(())
        }
    };
    let opts = tree_sitter::ParseOptions::new().progress_callback(&mut progress);
    let mut read = |byte_offset: usize, _position: tree_sitter::Point| -> &[u8] {
        bytes.get(byte_offset..).unwrap_or(&[])
    };
    let tree = parser.parse_with_options(&mut read, None, Some(opts));
    if tree.is_none() {
        parser.reset();
    }
    tree
}

/// A syntax tree of `source` for a resolver pass that needs more than the extracted facts.
/// A Vue or Svelte component's tree is its scripts' (`web::script_only`).
pub(crate) fn parse_tree(path: &Path, source: &str) -> Option<Tree> {
    let layer = for_path(path)?;
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    let mut parser = tree_sitter::Parser::new();
    if web::is_component(path) {
        parser
            .set_language(&for_path(Path::new("a.ts"))?.grammar("ts")?)
            .ok()?;
        return parse_bytes_bounded(
            &mut parser,
            LangId::TypeScript,
            &web::script_only(source.as_bytes()),
        );
    }
    parser.set_language(&layer.grammar(ext)?).ok()?;
    parse_bytes_bounded(
        &mut parser,
        layer.id,
        &grammar_bytes(layer.id, source.as_bytes()),
    )
}

/// What the grammar parses: tree-sitter-pascal takes ASCII names only, so each byte of a
/// non-ASCII letter (`Uložit`) becomes `_`. Same length, so spans still slice the real names.
fn grammar_bytes(id: LangId, source: &[u8]) -> std::borrow::Cow<'_, [u8]> {
    if id != LangId::Pascal || source.is_ascii() {
        return source.into();
    }
    source
        .iter()
        .map(|&b| if b >= 0x80 { b'_' } else { b })
        .collect::<Vec<u8>>()
        .into()
}

fn parse_one_reusing(
    path: &Path,
    parser: &mut tree_sitter::Parser,
    cur_lang: &mut Option<(&'static str, LangId)>,
    focus: Option<&str>,
) -> Option<ParsedFile> {
    for_path(path)?;
    let content = read_source_utf8_or_cp1250(path)?;
    parse_read(path, content, parser, cur_lang, focus)
}

/// [`parse_one_reusing`] of a file already read.
fn parse_read(
    path: &Path,
    content: String,
    parser: &mut tree_sitter::Parser,
    cur_lang: &mut Option<(&'static str, LangId)>,
    focus: Option<&str>,
) -> Option<ParsedFile> {
    let layer = for_path(path)?;
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    let id = layer.id;
    // Qt Linguist's translations are XML in a `.ts` file: a second each to recover from.
    let translation = id == LangId::TypeScript
        && ["<?xml", "<!DOCTYPE TS"]
            .iter()
            .any(|start| content.trim_start_matches('\u{feff}').starts_with(start));
    if translation || id.is_config() && content.len() > config::MAX_CONFIG_BYTES {
        return Some((path.to_path_buf(), content, FileFacts::empty(path, id)));
    }
    let facts = if let Some(ts_lang) = layer.grammar(ext) {
        // Reusing tree-sitter-xml across files triggers scanner state corruption/OOMs.
        let needs_set = id == LangId::Xml
            || !matches!(cur_lang, Some((prev_ext, prev_id)) if *prev_id == id && prev_ext.eq_ignore_ascii_case(ext));
        if needs_set {
            parser.set_language(&ts_lang).ok()?;
            let static_ext = layer
                .extensions
                .iter()
                .copied()
                .find(|e| e.eq_ignore_ascii_case(ext))
                .unwrap_or("");
            *cur_lang = Some((static_ext, id));
        }
        let parsed = grammar_bytes(id, content.as_bytes());
        let Some(tree) = parse_bytes_bounded(parser, id, &parsed) else {
            *cur_lang = None;
            if crate::search::cancelled() {
                return None;
            }
            return Some((path.to_path_buf(), content, FileFacts::empty(path, id)));
        };
        let tree = c_header_fallback(id, ext, &parsed, tree);
        let tree = ts_generic_line_fallback(id, ext, &parsed, tree);
        let tree = export_macro_fallback(id, &parsed, tree);
        let tree = pascal_conditional_fallback(id, &parsed, tree);
        let mut facts = extract_tree(layer, path, content.as_bytes(), &tree)?;
        // (A component's tree is its markup's, not its scripts'.)
        let name = focus.filter(|n| !n.is_empty() && !web::is_component(path));
        facts.spots = name.map(|n| {
            let spots = crate::resolve::spots(tree.root_node(), &content, n);
            (n.to_string(), spots)
        });
        facts
    } else {
        layer.extract(path, content.as_bytes(), None)
    };
    Some((path.to_path_buf(), content, facts))
}

/// Stack per tree level: the walks recurse once or twice per level, with frames several times
/// larger in an unoptimized build. Only touched pages are committed.
const STACK_PER_LEVEL: usize = if cfg!(debug_assertions) {
    64 << 10
} else {
    16 << 10
};
/// Tree levels the extractors may recurse through on the calling thread: every thread but the
/// main one has the default 2 MiB of stack.
const SHALLOW_TREE_DEPTH: usize = (2 << 20) / STACK_PER_LEVEL;
/// Tree levels whose stacks may add up over the parse workers.
const SHARED_STACK_DEPTH: usize = 200;

/// Tree levels past which a file is skipped like an unreadable one: extraction touches about
/// 4 KiB of stack per level (50k levels took 220 MB, a 2 MB file of one million nested
/// parentheses 4 GB), and no hand-written code nests anywhere near this deep.
const MAX_TREE_DEPTH: usize = 50_000;

/// Held by the thread extracting a deep tree: parse workers meeting deep files at once would add
/// up their stacks.
static DEEP_STACK: Mutex<()> = Mutex::new(());

/// A layer's facts of a parsed tree. The extractors recurse on the tree, so a deep one (a fluent
/// chain of thousands of links, deeply nested arguments) is extracted on a thread whose stack
/// grows with its depth; if that thread cannot run, the file yields no facts rather than abort.
/// `None` past `MAX_TREE_DEPTH`.
fn extract_tree(layer: &LanguageLayer, path: &Path, src: &[u8], tree: &Tree) -> Option<FileFacts> {
    let run = || {
        let mut facts = layer.extract(path, src, Some(tree));
        facts.prune_opaque_top_locals();
        facts
            .symbols
            .extend(top_level_vars(layer.id, tree.root_node(), src));
        embedded_sql::add_embedded_sql(layer.id, tree.root_node(), src, &mut facts);
        facts
    };
    let depth = tree_depth(tree);
    if depth <= SHALLOW_TREE_DEPTH {
        return Some(run());
    }
    if depth > MAX_TREE_DEPTH {
        crate::vfs::note_too_deep(path);
        return None;
    }
    let _one_at_a_time = (depth > SHARED_STACK_DEPTH).then(|| DEEP_STACK.lock());
    let facts = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size((depth * STACK_PER_LEVEL).saturating_add(8 << 20))
            .spawn_scoped(scope, run)
            .ok()?
            .join()
            .ok()
    });
    Some(facts.unwrap_or_else(|| FileFacts::empty(path, layer.id)))
}

/// The deepest level of `tree`, walked without recursion.
fn tree_depth(tree: &Tree) -> usize {
    let mut cursor = tree.walk();
    let (mut depth, mut max) = (0, 0);
    loop {
        if cursor.goto_first_child() {
            depth += 1;
            max = max.max(depth);
            continue;
        }
        while !cursor.goto_next_sibling() {
            if !cursor.goto_parent() {
                return max;
            }
            depth -= 1;
        }
    }
}

/// Links of a receiver expression an extractor follows (`a.b().c()...`): every call of a chain
/// carries its whole receiver, so an unbounded one made a chain of n links cost n^2 at parse time
/// and as deep a recursion; the links past it become `ReceiverExpr::Unknown`.
const MAX_RECEIVER_LINKS: usize = 4096;

thread_local! {
    static RECEIVER_LINKS: Cell<usize> = const { Cell::new(0) };
}

/// A node's span and kind, which a memoized receiver must still match.
type NodeShape = (usize, usize, u16);

/// Receivers parsed in the current source, by node: every call of a chain carries its whole
/// receiver, so parsing it again per call made a chain of n links cost n^2 (tree-sitter field
/// lookups compare names). Shared `Arc` links keep the stored chains linear too.
#[derive(Default)]
struct ReceiverMemo {
    source: (usize, usize),
    parsed: HashMap<(usize, usize), (NodeShape, Option<ReceiverExpr>)>,
}

thread_local! {
    static RECEIVER_MEMO: RefCell<ReceiverMemo> = RefCell::new(ReceiverMemo::default());
}

/// `parse(node)` once per node of `src` (and `variant`, a parse option such as Go's receiver
/// name): another source starts afresh, and a node id reused by another tree over the same
/// buffer must match the stored span and kind.
pub fn memo_receiver(
    node: Node<'_>,
    src: &[u8],
    variant: usize,
    parse: impl FnOnce() -> Option<ReceiverExpr>,
) -> Option<ReceiverExpr> {
    let source = (src.as_ptr() as usize, src.len());
    let key = (node.id(), variant);
    let shape = (node.start_byte(), node.end_byte(), node.kind_id());
    let hit = RECEIVER_MEMO.with(|m| {
        let mut m = m.try_borrow_mut().ok()?;
        if m.source != source {
            m.source = source;
            m.parsed.clear();
        }
        m.parsed
            .get(&key)
            .filter(|(s, _)| *s == shape)
            .map(|(_, r)| r.clone())
    });
    if let Some(hit) = hit {
        return hit;
    }
    let parsed = match receiver_link() {
        Some(_link) => parse(),
        None => Some(ReceiverExpr::Unknown),
    };
    RECEIVER_MEMO.with(|m| {
        if let Ok(mut m) = m.try_borrow_mut()
            && m.source == source
        {
            m.parsed.insert(key, (shape, parsed.clone()));
        }
    });
    parsed
}

/// One level of a `parse_receiver` recursion, held while it runs.
pub struct ReceiverLink;

impl Drop for ReceiverLink {
    fn drop(&mut self) {
        RECEIVER_LINKS.with(|c| c.set(c.get().saturating_sub(1)));
    }
}

/// Enters one more link of a receiver; `None` past `MAX_RECEIVER_LINKS`.
pub fn receiver_link() -> Option<ReceiverLink> {
    RECEIVER_LINKS.with(|c| {
        (c.get() < MAX_RECEIVER_LINKS).then(|| {
            c.set(c.get() + 1);
            ReceiverLink
        })
    })
}

/// The literal a node is, in any of the grammars. Where a kind does not settle the type in one
/// language (Scala's `sql"..."`), that language's reader takes it before asking here.
fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    Some(match node.kind() {
        // C, C++, TS and JS have one kind for whole and real numbers.
        "integer_literal"
        | "int_literal"
        | "long_literal"
        | "decimal_integer_literal"
        | "hex_integer_literal"
        | "octal_integer_literal"
        | "binary_integer_literal"
        | "integer"
        | "number_literal"
        | "number" => PrimitiveType::Int,
        "real_literal"
        | "float_literal"
        | "floating_point_literal"
        | "decimal_floating_point_literal"
        | "hex_floating_point_literal"
        | "float" => PrimitiveType::Float,
        "string_literal"
        | "verbatim_string_literal"
        | "raw_string_literal"
        | "interpreted_string_literal"
        | "interpolated_string_expression"
        | "text_block"
        | "encapsed_string"
        | "template_string"
        | "string" => PrimitiveType::String,
        "boolean_literal" | "boolean" | "true" | "false" => PrimitiveType::Bool,
        "character_literal" | "char_literal" | "rune_literal" => PrimitiveType::Char,
        "null_literal" | "null" | "nullptr" | "nil" | "none" | "undefined" => PrimitiveType::Null,
        _ => return None,
    })
}

/// What a node of `kind` holds first; any other node itself.
fn unwrap_kind<'t>(node: Node<'t>, kind: &str) -> Node<'t> {
    (node.named_child(0).filter(|_| node.kind() == kind)).unwrap_or(node)
}

/// The arguments of a call, each read past the wrapping that `unwrap` strips; a literal is read
/// here, for every language.
fn read_args<'t>(
    args: Node<'t>,
    unwrap: impl Fn(Node<'t>) -> Node<'t>,
    read: impl Fn(Node<'t>) -> Option<ArgExpr>,
) -> Vec<ArgExpr> {
    (args.named_children(&mut args.walk()).map(unwrap))
        .map(|a| read(a).or_else(|| parse_literal(a).map(ArgExpr::Literal)))
        .map(|a| a.unwrap_or(ArgExpr::Unknown))
        .collect()
}

/// `xs.map(u -> u.getAddress())`, `xs.Select(x => x.Child)`: the mapped collection, read as the
/// projection of its element (`xs.getAddress()`), the way the resolver already reads a collection
/// as its element. `None` when the body does not start at the parameter.
pub fn project_element(
    base: &ReceiverExpr,
    param: &str,
    body: ReceiverExpr,
) -> Option<ReceiverExpr> {
    let inner = |r: Option<Arc<ReceiverExpr>>| -> Option<Option<Arc<ReceiverExpr>>> {
        Some(Some(Arc::new(project_element(
            base,
            param,
            ReceiverExpr::clone(&*r?),
        )?)))
    };
    Some(match body {
        ReceiverExpr::Ident(n) if n == param => base.clone(),
        ReceiverExpr::FieldChain(chain) if chain.first().is_some_and(|f| f == param) => chain
            .into_iter()
            .skip(1)
            .fold(base.clone(), |r, f| ReceiverExpr::Field(Arc::new(r), f)),
        ReceiverExpr::CallChain {
            receiver,
            method,
            arg_count,
        } => ReceiverExpr::call(inner(receiver)?, method, arg_count),
        ReceiverExpr::Field(r, f) => ReceiverExpr::Field(
            Arc::new(project_element(base, param, ReceiverExpr::clone(&r))?),
            f,
        ),
        ReceiverExpr::Element(r) => ReceiverExpr::Element(Arc::new(project_element(
            base,
            param,
            ReceiverExpr::clone(&r),
        )?)),
        _ => return None,
    })
}

// --- Shared CST helpers ---

pub fn node_text<'a>(node: Node<'_>, src: &'a [u8]) -> &'a str {
    node.utf8_text(src).unwrap_or("")
}

/// A constructed type as written: a plain path keeps its module qualifier (`shipping::Client`),
/// which tells same-named types apart; generic arguments are dropped.
pub fn written_type(n: Node<'_>, src: &[u8]) -> String {
    let text = node_text(n, src);
    if text.contains('<') {
        normalize_type_name(text)
    } else {
        text.to_string()
    }
}

/// A cast's type as written, with its qualifier and type arguments (Java `A & B`: the first).
pub fn cast_receiver(n: Node<'_>, src: &[u8]) -> ReceiverExpr {
    let text = node_text(n, src).trim();
    ReceiverExpr::Cast(match text.contains('&') {
        true => normalize_type_name(text),
        false => text.to_string(),
    })
}

/// Resolves a generic type parameter (e.g. `D` in `<D extends JRDataSource>`) to its upper bound.
pub fn resolve_bounded_type_ref(raw: &str, bounds: &HashMap<String, String>) -> TypeRef {
    let norm = normalize_type_name(raw);
    if let Some(bound) = bounds.get(&norm) {
        TypeRef::from_raw(bound)
    } else {
        TypeRef::from_raw(raw)
    }
}

/// A call of `name` at `node`.
pub(crate) fn call_at(
    node: Node<'_>,
    name: impl Into<String>,
    enclosing_type: Option<&str>,
    enclosing_symbol: Option<usize>,
) -> CallSite {
    let line = node.start_position().row + 1;
    CallSite::new(
        name,
        enclosing_type,
        enclosing_symbol,
        line,
        node.start_byte(),
    )
}

/// `name` bound from the start of `scope` to its end.
pub(crate) fn bound_in(
    scope: Node<'_>,
    name: impl Into<String>,
    source: TypeSource,
) -> LocalBinding {
    LocalBinding::new(name, scope.start_byte(), node_span(scope), source)
}

pub fn node_span(node: Node<'_>) -> Span {
    let start = node.start_position();
    let end = node.end_position();
    Span {
        start_line: start.row + 1,
        end_line: end.row + 1,
        start_byte: node.start_byte(),
        end_byte: node.end_byte(),
    }
}

pub fn line_snippet_at(src: &str, byte_offset: usize) -> String {
    let bytes = src.as_bytes();
    if bytes.is_empty() {
        return String::new();
    }
    let mut pos = byte_offset.min(bytes.len());
    while pos > 0 && !src.is_char_boundary(pos) {
        pos -= 1;
    }
    let start = bytes[..pos]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |i| i + 1);
    let end = bytes[pos..]
        .iter()
        .position(|&b| b == b'\n')
        .map_or(bytes.len(), |i| pos + i);
    src[start..end].trim().chars().take(160).collect()
}

pub fn line_snippet_1based(src: &str, line_1based: usize) -> String {
    src.lines()
        .nth(line_1based.saturating_sub(1))
        .unwrap_or("")
        .trim()
        .chars()
        .take(160)
        .collect()
}

pub fn line_from_byte(src: &str, byte_offset: usize) -> usize {
    let end = byte_offset.min(src.len());
    1 + src.as_bytes()[..end]
        .iter()
        .filter(|&&b| b == b'\n')
        .count()
}

/// `text` with all whitespace removed.
pub fn no_ws(text: &str) -> String {
    text.split_whitespace().collect()
}

/// Each parameter's type as written without spaces (`""` when it has none); call it on
/// `extract_params(.., &HashMap::new())` so bounds are not substituted.
pub fn written_params(params: &[ParamDef]) -> Vec<String> {
    params
        .iter()
        .map(|p| {
            p.type_ref
                .as_ref()
                .map_or_else(String::new, |t| no_ws(&t.raw))
        })
        .collect()
}

/// The own type parameters of a Java/TypeScript declaration with their bounds as written.
pub fn decl_type_params(list: Option<Node<'_>>, src: &[u8]) -> Vec<(String, Option<String>)> {
    let Some(list) = list else {
        return Vec::new();
    };
    named(list)
        .into_iter()
        .filter(|tp| tp.kind() == "type_parameter")
        .filter_map(|tp| {
            let name = tp.child_by_field_name("name").or_else(|| {
                named(tp)
                    .into_iter()
                    .find(|c| matches!(c.kind(), "type_identifier" | "identifier"))
            })?;
            let bound = tp
                .child_by_field_name("constraint")
                .or_else(|| named(tp).into_iter().find(|c| c.kind() == "type_bound"))
                .map(|b| {
                    let t = node_text(b, src).trim();
                    no_ws(t.strip_prefix("extends").unwrap_or(t))
                });
            Some((node_text(name, src).to_string(), bound))
        })
        .collect()
}

/// The written type arguments of a Java/TypeScript call (`type_arguments` node), no spaces.
pub fn written_type_args(list: Option<Node<'_>>, src: &[u8]) -> Vec<String> {
    list.map_or_else(Vec::new, |l| {
        named(l)
            .into_iter()
            .map(|t| no_ws(node_text(t, src)))
            .collect()
    })
}

pub fn compact_signature(src: &[u8], node: Node<'_>, body_start_byte: Option<usize>) -> String {
    let start = node.start_byte();
    let end = body_start_byte
        .filter(|&b| b > start && b <= node.end_byte())
        .unwrap_or_else(|| node.end_byte());
    compact_text(std::str::from_utf8(src.get(start..end).unwrap_or(b"")).unwrap_or(""))
}

/// `compact_signature` of text already cut out of the source.
pub fn compact_text(raw: &str) -> String {
    let collapsed: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    let trimmed = collapsed.trim_end_matches('{').trim();
    if trimmed.len() > 140 {
        let mut s: String = trimmed.chars().take(137).collect();
        s.push_str("...");
        s
    } else {
        trimmed.to_string()
    }
}

pub const RUST_PRIMITIVES: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32",
    "f64", "bool", "char", "str",
];

/// Receiver of `path::name()` in Rust and C++. A lowercase last segment (`crate::storage`,
/// `std`) is a module or namespace, so the call is a plain function call; resolving it to a
/// same-named variable would be wrong.
// shortcut: lowercase class names (`my_class::create()`) also lose their receiver; check the
// declared namespaces if that shows up in real code.
pub fn path_receiver(path: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let text = node_text(path, src);
    let last = text.rsplit("::").next().unwrap_or(text);
    if last.starts_with(|c: char| c.is_ascii_lowercase()) && !RUST_PRIMITIVES.contains(&last) {
        return None;
    }
    // The module path stays (`grep::searcher::BinaryDetection`): it tells same-named types apart.
    Some(ReceiverExpr::Ident(written_type(path, src)))
}

/// `type A = Order`: an alias is recorded like an import (`A` for `Order`) so every receiver
/// typing path that resolves import aliases follows it.
pub fn type_alias_import(facts: &mut FileFacts, name: &str, target: &str) {
    let name = name.trim();
    let target = normalize_type_name(target);
    if !name.is_empty() && !target.is_empty() && name != target {
        facts
            .imports
            .push(Import::new(name, target.clone(), target));
    }
}

/// Records `type A = shop.Order` at `node` for the languages that follow aliases of other files;
/// one of a tuple, a function or an array names no type.
pub fn named_alias(
    facts: &mut FileFacts,
    node: Node<'_>,
    name: &str,
    target: &str,
    scope: Option<Node<'_>>,
) {
    let target = target.split(['<', '[']).next().unwrap_or_default().trim();
    let plain = |c: char| crate::text::is_ident(c) || c == '.';
    if !target.is_empty() && target.chars().all(plain) && name != target {
        let scope = scope.map(|s| (s.start_byte(), s.end_byte()));
        let alias = (
            name.to_string(),
            target.to_string(),
            node.start_byte(),
            scope,
        );
        facts.generics.aliases.push(alias);
    }
}

/// `typealias Handler = (Int) -> Void` as a definition of its name.
pub fn alias_def(
    facts: &mut FileFacts,
    node: Node<'_>,
    name: &str,
    owner: Option<&str>,
    src: &[u8],
) {
    facts.symbols.push(SymbolDef {
        name: name.to_string(),
        owner_type: owner.map(str::to_string),
        kind: SymbolKind::Variable,
        signature: compact_signature(src, node, None),
        span: node_span(node),
        ..Default::default()
    });
}

/// `new Storage(a)` / `&Storage{}` as a call to `Storage`, so a type query lists bare
/// constructions (`return new Storage()`) the way Python's `Storage()` calls already list.
pub fn constructor_call(
    node: Node<'_>,
    type_node: Option<Node<'_>>,
    args: Vec<ArgExpr>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
) -> Option<CallSite> {
    let name = normalize_type_name(node_text(type_node?, src));
    if name.is_empty() {
        return None;
    }
    Some(CallSite {
        args,
        ..call_at(node, name, cur_type, cur_sym)
    })
}

/// A method used as a value (see [`FileFacts::method_refs`]); `name` is the method's name node.
pub fn method_ref(
    node: Node<'_>,
    name: Node<'_>,
    receiver: Option<ReceiverExpr>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
) -> CallSite {
    CallSite {
        receiver,
        ..CallSite::new(
            node_text(name, src),
            cur_type,
            cur_sym,
            name.start_position().row + 1,
            node.start_byte(),
        )
    }
}

/// Iteration methods whose lambda gets the receiver's elements (`all.forEach(s -> ...)`,
/// `items.Where(x => ...)`, `arr.map(s => ...)`, `opt.ifPresent(s -> ...)`).
pub(crate) const ELEMENT_LAMBDA_METHODS: &[&str] = &[
    // Java streams / collections / Optional
    "forEach",
    "forEachOrdered",
    "filter",
    "map",
    "flatMap",
    "anyMatch",
    "allMatch",
    "noneMatch",
    "ifPresent",
    "ifPresentOrElse",
    "removeIf",
    "peek",
    "takeWhile",
    "dropWhile",
    "mapToInt",
    "mapToLong",
    "mapToDouble",
    "sorted",
    "min",
    "max",
    "thenAccept",
    "thenApply",
    "thenCompose",
    "whenComplete",
    // Reactor
    "doOnNext",
    "doOnSuccess",
    "concatMap",
    "flatMapMany",
    "flatMapIterable",
    "flatMapSequential",
    "filterWhen",
    "delayUntil",
    "mapNotNull",
    "takeUntil",
    "skipWhile",
    // C# LINQ / List<T>
    "ForEach",
    "Where",
    "Select",
    "SelectMany",
    "Any",
    "All",
    "First",
    "FirstOrDefault",
    "Last",
    "LastOrDefault",
    "Single",
    "SingleOrDefault",
    "Count",
    "Sum",
    "Average",
    "Min",
    "Max",
    "MinBy",
    "MaxBy",
    "OrderBy",
    "OrderByDescending",
    "ThenBy",
    "ThenByDescending",
    "GroupBy",
    "ToDictionary",
    "ToLookup",
    "DistinctBy",
    "Exists",
    "Find",
    "FindAll",
    "FindIndex",
    "FindLast",
    "RemoveAll",
    "TrueForAll",
    "SkipWhile",
    "TakeWhile",
    "ContinueWith",
    "AnyAsync",
    "AllAsync",
    "CountAsync",
    "SumAsync",
    "FirstAsync",
    "FirstOrDefaultAsync",
    "SingleAsync",
    "SingleOrDefaultAsync",
    // EF Core model builders: `builder.Property(o => o.Status)`
    "Property",
    "HasKey",
    "HasIndex",
    "HasOne",
    "HasMany",
    "OwnsOne",
    "OwnsMany",
    "Navigation",
    "Ignore",
    // TS/JS arrays, promises, observables
    "find",
    "findIndex",
    "findLast",
    "findLastIndex",
    "some",
    "every",
    "sort",
    "toSorted",
    "then",
    "subscribe",
    "tap",
];

/// Comparators get two elements (`sort((a, b) => ...)`).
pub(crate) const COMPARATOR_METHODS: &[&str] = &["sort", "sorted", "toSorted", "min", "max"];

/// Bindings for the untyped `params` of `lambda` passed to `receiver.method(...)`: they are
/// elements of the receiver's collection (see [`ELEMENT_LAMBDA_METHODS`]).
pub fn element_lambda_locals(
    method: &str,
    receiver: &ReceiverExpr,
    lambda: Node<'_>,
    params: &[String],
) -> Vec<LocalBinding> {
    element_lambda_locals_in(ELEMENT_LAMBDA_METHODS, method, receiver, lambda, params)
}

/// [`element_lambda_locals`] with a language's own iteration methods (Ruby `each`, Rust
/// `for_each`), which must not apply to other languages' same-named functions.
pub fn element_lambda_locals_in(
    methods: &[&str],
    method: &str,
    receiver: &ReceiverExpr,
    lambda: Node<'_>,
    params: &[String],
) -> Vec<LocalBinding> {
    if !methods.contains(&method) && !ELEMENT_LAMBDA_METHODS.contains(&method) {
        return Vec::new();
    }
    let take = if COMPARATOR_METHODS.contains(&method) {
        2
    } else {
        1
    };
    params
        .iter()
        .take(take)
        .filter(|p| !p.is_empty() && *p != "_")
        .map(|p| LocalBinding {
            name: p.clone(),
            decl_byte: lambda.start_byte(),
            scope_span: node_span(lambda),
            source: TypeSource::ElementOf(receiver.clone()),
        })
        .collect()
}

/// Bindings for the untyped `params` of `lambda`, argument `arg_index` of `receiver.method(...)`:
/// typed lazily from the callee's declared callback (`cb: (s: Sink) => void`).
pub fn callback_param_locals(
    receiver: Option<&ReceiverExpr>,
    method: &str,
    arg_count: usize,
    arg_index: usize,
    lambda: Node<'_>,
    params: &[String],
) -> Vec<LocalBinding> {
    params
        .iter()
        .enumerate()
        .filter(|(_, p)| !p.is_empty() && *p != "_")
        .map(|(param_index, p)| LocalBinding {
            name: p.clone(),
            decl_byte: lambda.start_byte(),
            scope_span: node_span(lambda),
            source: TypeSource::CallbackParam {
                receiver: receiver.cloned(),
                method: method.to_string(),
                arg_count,
                arg_index,
                param_index: Some(param_index),
            },
        })
        .collect()
}

/// The parts of `a.b.c`: an access holds what it reads from in its field `object`, the name in
/// `field`.
fn field_chain(node: Node<'_>, src: &[u8], object: &str, field: &str) -> Option<ReceiverExpr> {
    let mut chain = Vec::new();
    let mut next = Some(node);
    while let Some(at) = next.map(unwrap_parens) {
        next = None;
        if at.kind() == node.kind() {
            chain.extend(
                at.child_by_field_name(field)
                    .map(|f| node_text(f, src).to_string()),
            );
            next = at.child_by_field_name(object);
        } else if matches!(at.kind(), "this" | "identifier") {
            chain.push(node_text(at, src).to_string());
        }
    }
    chain.reverse();
    (!chain.is_empty()).then_some(ReceiverExpr::FieldChain(chain))
}

/// The children of `params` of the kind `kind`, each a `name` with a `type`.
fn named_params(params: Node<'_>, src: &[u8], kind: &str) -> Vec<ParamDef> {
    let text = |n: Node<'_>, field| n.child_by_field_name(field).map(|f| node_text(f, src));
    (params.named_children(&mut params.walk()))
        .filter(|p| p.kind() == kind)
        .map(|p| ParamDef {
            name: text(p, "name").unwrap_or_default().to_string(),
            type_ref: text(p, "type").map(TypeRef::from_raw),
            ..Default::default()
        })
        .collect()
}

/// Binds the typed parameters of the lambda `node` inside it.
fn bind_typed_params(node: Node<'_>, params: Vec<ParamDef>, locals: &mut Vec<LocalBinding>) {
    let typed = (params.into_iter()).filter_map(|p| Some((p.name, p.type_ref?)));
    locals.extend(
        typed
            .filter(|(name, t)| !name.is_empty() && t.raw.trim() != "var")
            .map(|(name, t)| LocalBinding {
                name,
                decl_byte: node.start_byte(),
                scope_span: node_span(node),
                source: TypeSource::Explicit(t),
            }),
    );
}

pub fn unwrap_parens<'a>(mut node: Node<'a>) -> Node<'a> {
    while matches!(
        node.kind(),
        "parenthesized_expression" | "parenthesized_type"
    ) {
        let mut cursor = node.walk();
        if let Some(inner) = node.named_children(&mut cursor).next() {
            node = inner;
        } else {
            break;
        }
    }
    node
}

/// The callee or receiver behind a prefix operator. The Kotlin and Swift grammars bind the prefix
/// tighter than the call after it (`!a.b()` reads as `(!a.b)()`), so one found there belongs to
/// the whole expression. Not Kotlin's `a!!`, where the operand comes first, nor Swift's `.b()`.
pub fn past_prefix(mut node: Node<'_>) -> Node<'_> {
    while matches!(node.kind(), "unary_expression" | "prefix_expression")
        && let (Some(op), Some(operand)) = (node.child(0), node.child(1))
        && matches!(op.kind(), "!" | "bang" | "-" | "+" | "++" | "--" | "~")
    {
        node = operand;
    }
    node
}

pub fn find_enclosing_scope(node: Node<'_>) -> Span {
    let mut cur = node.parent();
    while let Some(p) = cur {
        match p.kind() {
            "block"
            | "statement_block"
            | "compound_statement"
            | "body_statement"
            | "function_body"
            | "statements"
            | "do_block"
            | "method"
            | "method_declaration"
            | "constructor_declaration"
            | "function_declaration"
            | "generator_function_declaration"
            | "function_item"
            | "method_definition"
            | "arrow_function"
            | "for_statement"
            | "if_statement"
            // C# top-level statements.
            | "compilation_unit" => return node_span(p),
            _ => cur = p.parent(),
        }
    }
    node_span(node)
}

/// Scope of a module-level binding: its enclosing block, else the whole file (a script's
/// `o = Order()` is visible to every later statement).
pub fn top_level_scope(node: Node<'_>) -> Span {
    let mut root = node;
    while let Some(p) = root.parent() {
        root = p;
    }
    let scope = find_enclosing_scope(node);
    let own = node_span(node);
    if scope.start_byte == own.start_byte && scope.end_byte == own.end_byte {
        node_span(root)
    } else {
        scope
    }
}

/// Kinds that open a function or class of their own, across grammars: a function's `return`s
/// and an assignment's reach stop there.
const NESTED_FN_KINDS: &[&str] = &[
    "arrow_function",
    "function_expression",
    "function",
    "function_declaration",
    "generator_function",
    "generator_function_declaration",
    "method_definition",
    "class",
    "class_declaration",
    "class_body",
    "function_definition",
    "lambda",
    "lambda_expression",
    "lambda_literal",
    "anonymous_function",
    "anonymous_function_creation_expression",
    "closure_expression",
    "function_item",
    "method_declaration",
    "method",
    "singleton_method",
    "do_block",
];

/// Kinds that run their children in order, once, whenever they run themselves.
const STRAIGHT_KINDS: &[&str] = &[
    "expression_statement",
    "parenthesized_expression",
    "sequence_expression",
    "await_expression",
    "labeled_statement",
    "expression_list",
    "statement_block",
    "block",
    "compound_statement",
    "body_statement",
    "statements",
    // Python `with`, C# `using`: the body runs whenever the statement does.
    "with_statement",
    "using_statement",
];

/// Every `return_kind` statement of a function body, none of a nested function or class.
pub fn body_returns<'a>(body: Node<'a>, return_kind: &str) -> Vec<Node<'a>> {
    let mut out = Vec::new();
    let mut stack = vec![body];
    while let Some(n) = stack.pop() {
        if n.kind() == return_kind {
            out.push(n);
        } else if n == body || !NESTED_FN_KINDS.contains(&n.kind()) {
            let mut c = n.walk();
            let kids: Vec<Node<'a>> = n.named_children(&mut c).collect();
            stack.extend(kids.into_iter().rev());
        }
    }
    out
}

/// Whether an assignment surely ran once the code after it in the variable's scope runs:
/// `None` when nothing between it and that scope (starting at `scope_start`; with none, the
/// enclosing function) branches or loops, so it holds to the scope's end. Otherwise the block
/// inside the branch it surely holds in (`if (c) { x = b; .. }`), else the assignment itself.
pub fn branch_region(node: Node<'_>, scope_start: Option<usize>) -> Option<Span> {
    let mut region = None;
    let mut cur = node.parent();
    while let Some(p) = cur {
        let reached = match scope_start {
            Some(s) => p.start_byte() <= s,
            None => NESTED_FN_KINDS.contains(&p.kind()),
        };
        if reached {
            return None;
        }
        if region.is_none()
            && matches!(
                p.kind(),
                "statement_block"
                    | "block"
                    | "compound_statement"
                    | "body_statement"
                    | "statements"
                    | "then"
                    | "else"
                    | "do"
            )
        {
            region = Some(node_span(p));
        }
        if !STRAIGHT_KINDS.contains(&p.kind()) {
            return Some(region.unwrap_or_else(|| node_span(node)));
        }
        cur = p.parent();
    }
    None
}

/// Records `name = value` (the assignment `node`) in symbol `sym_idx`: from here on the variable
/// holds `source`, or, assigned in a branch, may hold it past the branch (`TypeSource::Branch`).
/// A variable declared with a type keeps that type.
pub fn reassign(
    facts: &mut FileFacts,
    sym_idx: usize,
    node: Node<'_>,
    name: &str,
    source: TypeSource,
) {
    let Some(sym) = facts.symbols.get(sym_idx) else {
        return;
    };
    let at = node.start_byte();
    if sym
        .params
        .iter()
        .any(|p| p.name == name && p.type_ref.is_some())
    {
        return;
    }
    let decl = sym
        .locals
        .iter()
        .filter(|b| {
            b.name == name
                && b.decl_byte < at
                && at <= b.scope_span.end_byte
                && !matches!(b.source, TypeSource::Branch(_))
        })
        .max_by_key(|b| b.decl_byte);
    if decl.is_some_and(|d| matches!(d.source, TypeSource::Explicit(_))) {
        return;
    }
    let scope = decl.map(|d| d.scope_span);
    let (scope_span, source) = match branch_region(node, scope.map(|s| s.start_byte)) {
        None => (scope.unwrap_or_else(|| find_enclosing_scope(node)), source),
        Some(region) => (region, TypeSource::Branch(Box::new(source))),
    };
    // At its end: the value is read before the variable holds it (`x = x.next`).
    facts.symbols[sym_idx].locals.push(LocalBinding::new(
        name,
        node.end_byte(),
        scope_span,
        source,
    ));
}

pub fn named_child_count(node: Option<Node<'_>>) -> usize {
    let Some(n) = node else { return 0 };
    let mut cursor = n.walk();
    n.named_children(&mut cursor).count()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn properties_files_parse_in_parallel() {
        let dir = std::env::temp_dir().join(format!("haluz_props_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let paths: Vec<PathBuf> = (0..64)
            .map(|i| dir.join(format!("messages_{i}.properties")))
            .collect();
        let text = "app.title=Title\napp.name = Name\n".repeat(300);
        for p in &paths {
            std::fs::write(p, &text).expect("write");
        }
        // Without the lock some file reads end-of-file tokens until memory runs out.
        let parsed = parse_files_parallel(&paths, None);
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(parsed.len(), paths.len());
    }

    #[test]
    fn csharp_namespaces_and_usings() {
        let read = |src: &str| {
            let mut parser = tree_sitter::Parser::new();
            let path = Path::new("a.cs");
            let read = parse_read(path, src.to_string(), &mut parser, &mut None, Some("Two"));
            read.unwrap().2
        };
        let nested = "global using X.Y;\nusing static X.Z;\nclass Top {}\nnamespace A.B {\n  namespace C { class In {} }\n  class Out {}\n}\nclass End {}\n";
        let facts = read(nested);
        let space = |word: &str| facts.generics.cs_space(nested.find(word).unwrap());
        assert_eq!(space("In {").as_deref(), Some("A.B.C"));
        assert_eq!(space("Out").as_deref(), Some("A.B"));
        assert_eq!((space("Top"), space("End")), (None, None));
        assert_eq!(facts.generics.cs_usings, ["X.Y"]);
        // It holds past the first class that closes.
        let whole = "namespace A.B;\nclass One {} // Two\nclass Two { int x = o.Two; }\n";
        let facts = read(whole);
        assert_eq!(
            facts.generics.cs_space(whole.len() - 1).as_deref(),
            Some("A.B")
        );
        let spots = facts.spots.unwrap().1;
        assert_eq!(
            spots.iter().map(|s| s.code).collect::<Vec<_>>(),
            [false, true, true]
        );
    }

    #[test]
    fn a_qt_translation_is_no_typescript() {
        let dir = std::env::temp_dir().join(format!("haluz_qt_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("app_da.ts");
        let xml = "<?xml version=\"1.0\"?>\n<!DOCTYPE TS><TS><context><name>Main</name>\n<message><source>open(file)</source></message></context></TS>\n";
        std::fs::write(&path, xml).unwrap();
        let parsed = parse_files_parallel(&[path], None);
        std::fs::remove_dir_all(&dir).unwrap();
        let facts = &parsed[0].2;
        assert!(facts.calls.is_empty() && facts.symbols.is_empty() && facts.types.is_empty());
    }

    #[test]
    fn oversized_xml_config_skips_parsing() {
        let dir = std::env::temp_dir().join(format!("haluz_big_xml_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let xml_path = dir.join("big.xml");
        let mut big = String::from("<root>");
        while big.len() <= config::MAX_CONFIG_BYTES + 1024 {
            big.push_str("<item>value</item>\n");
        }
        big.push_str("</root>");
        std::fs::write(&xml_path, &big).expect("write big xml");

        let parsed = parse_files_parallel(&[xml_path], None);
        assert_eq!(parsed.len(), 1);
        assert!(parsed[0].2.symbols.is_empty());
        assert!(parsed[0].2.calls.is_empty());

        let _ = std::fs::remove_dir_all(&dir);
    }
}
