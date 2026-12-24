use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use tree_sitter::{Language, Node, Parser, Range, Tree};

use crate::ir::{
    CallSite, Decl, FileFacts, Import, LangId, MOD_RETURNED, MOD_SELECTOR, ReceiverExpr, Span,
    SymbolDef, SymbolKind, TypeRef, TypeUse,
};
use crate::lang::ts_js::TypeScriptLayer;
use crate::lang::{LanguageLayer, compact_signature, node_span, node_text, top_level_vars};
use crate::search::MAX_FILE_BYTES;

pub struct HtmlLayer;
pub struct CssLayer;

impl LanguageLayer for HtmlLayer {
    fn id(&self) -> LangId {
        LangId::Html
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["html", "htm", "vue", "svelte"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_html::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::Html);
        let companion = derive_angular_component_type(path);
        let svelte = path
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("svelte"));
        let reparsed = svelte
            .then(|| mask_svelte_braces(source))
            .flatten()
            .and_then(|masked| {
                let mut parser = Parser::new();
                let lang: Language = tree_sitter_html::LANGUAGE.into();
                parser.set_language(&lang).ok()?;
                parser.parse(&masked, None)
            });
        let root = reparsed.as_ref().unwrap_or(tree).root_node();
        walk_template(path, source, root, companion.as_deref(), &mut facts);
        // A single-file component is defined by its file: `UserCard.vue` is `UserCard`, used as
        // `<UserCard>` or, in Vue, `<user-card>` (Svelte reads that as a custom element).
        if let Some(name) = sfc_component(path) {
            let line_end = source
                .iter()
                .position(|&b| b == b'\n')
                .unwrap_or(source.len());
            let file = path
                .file_name()
                .and_then(|f| f.to_str())
                .unwrap_or_default();
            let vue = path
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("vue"));
            let kebab = |n: &String| Some(kebab_case(n)).filter(|k| vue && k.contains('-'));
            let names = std::iter::once(name.clone()).chain(nuxt_component(path).filter(|_| vue));
            for (called, n) in names
                .flat_map(|n| [Some(n.clone()), kebab(&n)].map(|k| (n.clone(), k)))
                .filter_map(|(n, k)| Some((n, k.filter(|k| is_css_ident(k))?)))
            {
                facts.symbols.push(SymbolDef {
                    name: n,
                    owner_type: None,
                    trait_name: None,
                    kind: SymbolKind::Function,
                    params: Vec::new(),
                    return_type: Some(TypeRef::from_raw(&name)),
                    signature: format!("component {called} ({file})"),
                    span: Span {
                        start_line: 1,
                        end_line: 1,
                        start_byte: 0,
                        end_byte: line_end,
                    },
                    locals: Vec::new(),
                    decl: Default::default(),
                });
            }
        }
        facts
    }
}

/// The component a `.vue` / `.svelte` file defines, named after the file in PascalCase.
fn sfc_component(path: &Path) -> Option<String> {
    if !is_component(path) {
        return None;
    }
    Some(pascal_case(path.file_stem()?.to_str()?)).filter(|n| !n.is_empty())
}

/// The name Nuxt gives a component in a subdirectory of `components/`: the directories before it,
/// less those the file name repeats (`components/common/dropdown/DropdownItem.vue` is
/// `CommonDropdownItem`). `None` when that is the file's own name.
fn nuxt_component(path: &Path) -> Option<String> {
    let name = sfc_component(path)?;
    let mut dirs: Vec<String> = (path.parent()?.iter().rev())
        .map(|d| d.to_str().unwrap_or_default())
        .take_while(|d| *d != "components")
        .map(pascal_case)
        .collect();
    // No `components` above it: every directory was taken.
    if dirs.len() == path.parent()?.iter().count() {
        return None;
    }
    dirs.reverse();
    let lower = name.to_ascii_lowercase();
    let repeated = (0..dirs.len())
        .find(|i| lower.starts_with(&dirs[*i..].concat().to_ascii_lowercase()))
        .unwrap_or(dirs.len());
    dirs.truncate(repeated);
    (!dirs.is_empty()).then(|| dirs.concat() + &name)
}

/// Whether a template's `<name>` may be the component in the file.
pub(crate) fn defines_component(path: &Path, name: &str) -> bool {
    [sfc_component(path), nuxt_component(path)]
        .into_iter()
        .flatten()
        .any(|n| n == name)
}

/// A Vue or Svelte single-file component.
pub(crate) fn is_component(path: &Path) -> bool {
    path.extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("vue") || e.eq_ignore_ascii_case("svelte"))
}

/// A same-length copy of a component with all but its `<script>` bodies blanked (newlines
/// kept), so a script grammar parses it and offsets and lines stay the file's.
pub(crate) fn script_only(src: &[u8]) -> Vec<u8> {
    let mut out: Vec<u8> = src
        .iter()
        .map(|&b| if b == b'\n' { b } else { b' ' })
        .collect();
    let lower = src.to_ascii_lowercase();
    let mut from = 0;
    while let Some(open) = find(&lower, b"<script", from) {
        let Some(body) = lower[open..]
            .iter()
            .position(|&b| b == b'>')
            .map(|i| open + i + 1)
        else {
            break;
        };
        let end = find(&lower, b"</script", body).unwrap_or(src.len());
        out[body..end].copy_from_slice(&src[body..end]);
        from = end;
    }
    out
}

fn find(hay: &[u8], needle: &[u8], from: usize) -> Option<usize> {
    hay.get(from..)?
        .windows(needle.len())
        .position(|w| w == needle)
        .map(|i| from + i)
}

/// The other way a Vue template may write a component's tag: `user-card` for
/// `UserCard` and back; none for a name of one word.
pub(crate) fn other_tag_spelling(name: &str) -> Option<String> {
    let lower = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit();
    if name.contains('-') && name.starts_with(lower) && name.chars().all(|c| lower(c) || c == '-') {
        return Some(pascal_case(name));
    }
    let camel = name.starts_with(|c: char| c.is_ascii_uppercase())
        && name.chars().all(|c| c.is_ascii_alphanumeric())
        && name.chars().skip(1).any(|c| c.is_ascii_uppercase());
    camel.then(|| kebab_case(name))
}

/// `UserCard` -> `user-card`.
fn kebab_case(s: &str) -> String {
    let mut out = String::new();
    for (i, c) in s.char_indices() {
        if c.is_uppercase() && i > 0 {
            out.push('-');
        }
        out.extend(c.to_lowercase());
    }
    out
}

/// Svelte `{a > b}` / `on:click={() => f()}`: the HTML grammar ends a tag at the `>` and an
/// unquoted value at a space. A same-length copy (the walk reads the original) with `<`/`>`
/// inside braces blanked and `={...}` values quoted as `="..."` parses whole.
fn mask_svelte_braces(src: &[u8]) -> Option<Vec<u8>> {
    let mut out = src.to_vec();
    let (mut i, mut depth, mut changed, mut quoted) = (0usize, 0usize, false, false);
    // A string inside braces: `{'{'}`, `f("}")` do not change the depth.
    let mut string: Option<u8> = None;
    while let Some(&b) = src.get(i) {
        if depth == 0 && b == b'<' {
            // Script and style bodies are raw text with their own braces; so are comments.
            let rest = src.get(i + 1..).unwrap_or_default();
            if rest.starts_with(b"!--") {
                i += rest
                    .windows(3)
                    .position(|w| w == b"-->")
                    .map_or(rest.len(), |p| p + 4);
                continue;
            }
            let raw = [&b"script"[..], b"style"].into_iter().find(|t| {
                rest.get(..t.len())
                    .is_some_and(|h| h.eq_ignore_ascii_case(t))
            });
            if let Some(t) = raw {
                let close = [b"</", t].concat();
                i += rest
                    .windows(close.len())
                    .position(|w| w.eq_ignore_ascii_case(&close))
                    .map_or(rest.len(), |p| p + close.len());
                continue;
            }
        }
        let in_string = string.is_some();
        if let Some(q) = string {
            if b == b'\\' {
                i += 1;
            } else if b == q {
                string = None;
            }
        } else if depth > 0 && matches!(b, b'"' | b'\'' | b'`') {
            string = Some(b);
        }
        let swap = match b {
            b'{' if in_string => None,
            b'}' if in_string => None,
            b'{' if depth == 0 && i > 0 && src.get(i - 1) == Some(&b'=') => {
                quoted = true;
                Some(b'"')
            }
            b'}' if depth == 1 && quoted => {
                quoted = false;
                Some(b'"')
            }
            b'"' if quoted => Some(b'\''),
            b'<' | b'>' if depth > 0 => Some(b' '),
            _ => None,
        };
        match b {
            b'{' if !in_string => depth += 1,
            b'}' if !in_string => depth = depth.saturating_sub(1),
            _ => {}
        }
        if let (Some(c), Some(o)) = (swap, out.get_mut(i)) {
            *o = c;
            changed = true;
        }
        i += 1;
    }
    // Unbalanced braces would blank every later tag: keep the plain parse then.
    (changed && depth == 0).then_some(out)
}

fn walk_template(
    path: &Path,
    src: &[u8],
    root: Node<'_>,
    companion: Option<&str>,
    facts: &mut FileFacts,
) {
    let mut ts_parser = Parser::new();
    let ts_lang: Language = tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into();
    let has_ts = ts_parser.set_language(&ts_lang).is_ok();
    let mut ctx = HtmlCtx {
        path,
        src,
        src_text: std::str::from_utf8(src).unwrap_or_default(),
        companion,
        ts_parser: if has_ts { Some(&mut ts_parser) } else { None },
        locals: HashSet::new(),
        element: None,
    };
    walk_html(root, &mut ctx, facts);
}

/// Angular `@Component({ selector, template, styles })`, `@Directive({ selector })` and
/// `@Pipe({ name })` in a `.ts` file: the inline template and styles are indexed like a companion
/// `.html`/`.css` file (spans stay absolute via included ranges), and the selector or pipe name
/// becomes a def pointing at the class, so `app-article-list` / `markdown` find their class.
pub fn extract_angular_decorator(deco: Node<'_>, src: &[u8], class: &str, facts: &mut FileFacts) {
    let Some(call) = deco
        .named_child(0)
        .filter(|c| c.kind() == "call_expression")
    else {
        return;
    };
    let kind = call
        .child_by_field_name("function")
        .map(|f| node_text(f, src));
    if !matches!(kind, Some("Component" | "Directive" | "Pipe")) {
        return;
    }
    let Some(obj) = call
        .child_by_field_name("arguments")
        .and_then(|a| a.named_child(0))
        .filter(|o| o.kind() == "object")
    else {
        return;
    };
    let path = facts.path.clone();
    let mut cursor = obj.walk();
    for pair in obj.named_children(&mut cursor) {
        let (Some(key), Some(val)) = (
            pair.child_by_field_name("key"),
            pair.child_by_field_name("value"),
        ) else {
            continue;
        };
        match (kind, node_text(key, src).trim_matches(['\'', '"'])) {
            (Some("Component"), "template") => {
                let Some(range) = string_body(val) else {
                    continue;
                };
                let mut html = Parser::new();
                let lang: Language = tree_sitter_html::LANGUAGE.into();
                if html.set_language(&lang).is_ok()
                    && html.set_included_ranges(&[range]).is_ok()
                    && let Some(tree) = html.parse(src, None)
                {
                    walk_template(&path, src, tree.root_node(), Some(class), facts);
                }
            }
            (Some("Component"), "styles") => {
                let parts = if val.kind() == "array" {
                    let mut c = val.walk();
                    val.named_children(&mut c).collect()
                } else {
                    vec![val]
                };
                for r in parts.into_iter().filter_map(string_body) {
                    let css = src.get(r.start_byte..r.end_byte).unwrap_or_default();
                    let (row, byte) = (r.start_point.row, r.start_byte);
                    extract_style(css, Dialect::Css, None, row, byte, facts);
                }
            }
            (Some("Component" | "Directive"), "selector") | (Some("Pipe"), "name")
                if string_body(val).is_some() =>
            {
                let raw = node_text(val, src);
                for sel in raw[1..raw.len() - 1].split(',') {
                    let name = sel.trim().trim_start_matches('[').trim_end_matches(']');
                    if is_css_ident(name) {
                        facts.symbols.push(SymbolDef {
                            name: name.to_string(),
                            owner_type: None,
                            trait_name: None,
                            kind: SymbolKind::Function,
                            params: Vec::new(),
                            // `<app-x [item]>` binds members of the class the selector yields.
                            return_type: Some(TypeRef::from_raw(class)),
                            signature: format!("{} -> class {class}", node_text(pair, src)),
                            span: node_span(pair),
                            locals: Vec::new(),
                            decl: Decl {
                                modifiers: MOD_SELECTOR,
                                ..Decl::default()
                            },
                        });
                    }
                }
            }
            _ => {}
        }
    }
}

/// Classes Angular (and Nest) code names as values, which no field, parameter or call records:
/// `imports: [X]`, `component: X`, `inject(X)`; and the file of a lazy `import('./x.component')`,
/// whose default export the route loads without naming it.
pub fn extract_class_values(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let (reason, values) = match node.kind() {
        "pair" => {
            let (Some(key), Some(val)) = (
                node.child_by_field_name("key"),
                node.child_by_field_name("value"),
            ) else {
                return;
            };
            let Some(reason) = [
                "imports",
                "declarations",
                "exports",
                "providers",
                "bootstrap",
                "hostDirectives",
                "component",
                "provide",
                "useClass",
                "useExisting",
            ]
            .into_iter()
            .find(|k| *k == node_text(key, src)) else {
                return;
            };
            (reason, val)
        }
        "call_expression" => {
            let callee = node
                .child_by_field_name("function")
                .map(|f| node_text(f, src));
            let reason = match callee {
                Some("inject" | "TestBed.inject") => "inject",
                Some("import") => LAZY_IMPORT,
                _ => return,
            };
            let Some(first) = node
                .child_by_field_name("arguments")
                .and_then(|a| a.named_child(0))
            else {
                return;
            };
            (reason, first)
        }
        _ => return,
    };
    let mut cursor = values.walk();
    let listed: Vec<Node<'_>> = match values.kind() {
        "array" => values.named_children(&mut cursor).collect(),
        _ => vec![values],
    };
    let named = |n: &Node<'_>| match reason {
        LAZY_IMPORT => string_body(*n).is_some(),
        _ => n.kind() == "identifier" && node_text(*n, src).starts_with(char::is_uppercase),
    };
    for n in listed.into_iter().filter(named) {
        facts.type_uses.push(TypeUse {
            raw: node_text(n, src).trim_matches(['\'', '"', '`']).to_string(),
            line: n.start_position().row + 1,
            enclosing: (cur_sym.map(|s| facts.symbols[s].qualified_name()))
                .or(cur_type.map(str::to_string))
                .unwrap_or_else(|| "<top-level>".to_string()),
            reason,
        });
    }
}

/// `const total = ref(0)`, `const add = () => ..` of a composable or a Pinia setup store that ends
/// in `return { total, add }`: other files use them by name, so they are definitions.
pub fn extract_returned_locals(root: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let mut found: Vec<(&str, Node<'_>, Node<'_>)> = Vec::new();
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        let mut cursor = node.walk();
        let kids: Vec<Node<'_>> = node.named_children(&mut cursor).collect();
        let mut returned: HashSet<&str> = HashSet::new();
        for ret in (kids.iter())
            .filter(|n| n.kind() == "return_statement" && is_composable_body(node, src))
        {
            if let Some(object) = ret.named_child(0).filter(|o| o.kind() == "object") {
                let mut cursor = object.walk();
                returned.extend(
                    (object.named_children(&mut cursor))
                        .filter(|p| p.kind() == "shorthand_property_identifier")
                        .map(|p| node_text(p, src)),
                );
            }
        }
        for decl in (kids.iter()).filter(|n| !returned.is_empty() && is_js_variables(n)) {
            let mut cursor = decl.walk();
            for d in decl.named_children(&mut cursor) {
                let name = d.child_by_field_name("name").map(|n| node_text(n, src));
                if let Some(name) = name.filter(|n| returned.contains(n)) {
                    found.push((name, *decl, d));
                }
            }
        }
        stack.extend(kids);
    }
    // An arrow function of module-level code is a function already.
    let names: HashSet<&str> = found.iter().map(|f| f.0).collect();
    let mut known: HashMap<&str, Vec<Span>> = HashMap::new();
    for s in facts
        .symbols
        .iter()
        .filter(|s| names.contains(s.name.as_str()))
    {
        known.entry(&s.name).or_default().push(s.span);
    }
    found.retain(|(name, _, d)| {
        !(known.get(name).into_iter().flatten())
            .any(|s| s.start_byte <= d.start_byte() && d.end_byte() <= s.end_byte)
    });
    for (name, decl, d) in found {
        let body = (d.child_by_field_name("value"))
            .and_then(|v| v.child_by_field_name("body"))
            .map(|b| b.start_byte());
        facts.symbols.push(SymbolDef {
            name: name.to_string(),
            owner_type: None,
            trait_name: None,
            kind: SymbolKind::Variable,
            params: Vec::new(),
            return_type: None,
            signature: compact_signature(src, decl, body),
            span: node_span(d),
            locals: Vec::new(),
            decl: Decl {
                modifiers: MOD_RETURNED,
                ..Decl::default()
            },
        });
    }
}

/// The body of `function useCart()`, `const useCart = () => ..` or `defineStore('cart', () => ..)`:
/// by Vue's and React's convention, what they return is destructured by its name elsewhere. Any
/// other function's `return { width }` is mostly plain data.
fn is_composable_body(block: Node<'_>, src: &[u8]) -> bool {
    let Some(function) = block.parent().filter(|_| block.kind() == "statement_block") else {
        return false;
    };
    let holder = function.parent();
    let name = (function.child_by_field_name("name"))
        .or_else(|| {
            let declarator = holder.filter(|h| h.kind() == "variable_declarator")?;
            declarator.child_by_field_name("name")
        })
        .map(|n| node_text(n, src));
    let store = || {
        let call = holder.filter(|h| h.kind() == "arguments")?.parent()?;
        call.child_by_field_name("function")
    };
    name.and_then(|n| n.strip_prefix("use"))
        .is_some_and(|n| n.starts_with(char::is_uppercase))
        || store().is_some_and(|f| node_text(f, src) == "defineStore")
}

fn is_js_variables(n: &Node<'_>) -> bool {
    matches!(n.kind(), "lexical_declaration" | "variable_declaration")
}

/// The reason of a [`TypeUse`] whose `raw` is a module's path.
pub(crate) const LAZY_IMPORT: &str = "lazy import";

/// Inside of a string or template literal (quotes excluded).
fn string_body(node: Node<'_>) -> Option<Range> {
    if !matches!(node.kind(), "string" | "template_string")
        || node.end_byte() < node.start_byte() + 2
    {
        return None;
    }
    let (mut start_point, mut end_point) = (node.start_position(), node.end_position());
    start_point.column += 1;
    end_point.column = end_point.column.saturating_sub(1);
    Some(Range {
        start_byte: node.start_byte() + 1,
        end_byte: node.end_byte() - 1,
        start_point,
        end_point,
    })
}

impl LanguageLayer for CssLayer {
    fn id(&self) -> LangId {
        LangId::Css
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["css", "scss", "sass", "less"]
    }

    fn ts_language(&self, ext: &str) -> Option<Language> {
        if ext.eq_ignore_ascii_case("css") {
            Some(tree_sitter_css::LANGUAGE.into())
        } else {
            Some(tree_sitter_scss::language())
        }
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::Css);
        let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
        extract_style(
            source,
            Dialect::from_name(ext),
            Some(tree),
            0,
            0,
            &mut facts,
        );
        facts
    }
}

/// The class an external Angular template is guessed to belong to, from its file name:
/// `cit-header.component.html` -> `CitHeaderComponent`, `user-card.html` -> `UserCard`. A query
/// rebinds the template to the class whose `templateUrl` names it (resolve.rs).
pub(crate) fn template_class_guess(path: &Path) -> String {
    pascal_case(
        &path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or_default()
            .replace('.', "-"),
    )
}

/// Where the class of template `x.html` usually lives: `x.ts`, or `x.component.ts` for a
/// template named in the new style next to an old-style class file.
pub(crate) fn template_siblings(path: &Path) -> [PathBuf; 2] {
    [
        path.with_extension("ts"),
        path.with_extension("component.ts"),
    ]
}

/// The guessed class of a file that is an Angular template: one named like `x.component.html`,
/// or one a sibling `.ts` names (`user-card.html` of `user-card.ts`; a read each, no scan).
fn derive_angular_component_type(path: &Path) -> Option<String> {
    let stem = path.file_stem()?.to_str()?.to_ascii_lowercase();
    let suffixed = [
        ".component",
        ".page",
        ".dialog",
        ".modal",
        ".directive",
        ".layout",
        ".view",
    ]
    .iter()
    .any(|suf| stem.ends_with(suf));
    let named_by_sibling = || {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default();
        template_siblings(path).iter().any(|ts| {
            crate::vfs::read_file_capped(ts, MAX_FILE_BYTES).is_some_and(|ts| {
                find(&ts, b"templateUrl", 0).is_some() && find(&ts, name.as_bytes(), 0).is_some()
            })
        })
    };
    let template = suffixed || (!is_component(path) && named_by_sibling());
    Some(template_class_guess(path)).filter(|n| template && !n.is_empty())
}

// --- HTML / Angular / Vue / Svelte via tree-sitter-html ---

struct HtmlCtx<'a> {
    path: &'a Path,
    src: &'a [u8],
    src_text: &'a str,
    companion: Option<&'a str>,
    ts_parser: Option<&'a mut Parser>,
    /// Template-declared names (`@for (a of ..)`, `let a`, `as a`, `#ref`, `v-for="a in .."`),
    /// file-wide: a read of one is not a component member read.
    locals: HashSet<String>,
    /// Vue: the element whose tag is being read, where the names its attributes declare live.
    element: Option<Span>,
}

fn walk_html(node: Node<'_>, ctx: &mut HtmlCtx<'_>, facts: &mut FileFacts) {
    match node.kind() {
        "script_element" => {
            if let Some(raw) = find_child_kind(node, "raw_text") {
                extract_embedded_script(raw, ctx, facts);
            }
            return;
        }
        "style_element" => {
            let lang_attr = find_child_kind(node, "start_tag")
                .and_then(|st| find_attr_value(st, ctx.src, "lang"))
                .unwrap_or_default();
            if let Some(raw) = find_child_kind(node, "raw_text") {
                extract_embedded_style(raw, &lang_attr, ctx.src, facts);
            }
            return;
        }
        "start_tag" | "self_closing_tag" => {
            let vue = (ctx.path.extension()).is_some_and(|e| e.eq_ignore_ascii_case("vue"));
            ctx.element = node.parent().filter(|_| vue).map(node_span);
            extract_tag(node, ctx, facts);
            ctx.element = None;
            return;
        }
        "text" => {
            extract_text_bindings(node, ctx, facts);
            return;
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk_html(child, ctx, facts);
    }
}

fn extract_embedded_script(raw: Node<'_>, ctx: &mut HtmlCtx<'_>, facts: &mut FileFacts) {
    let Some(parser) = ctx.ts_parser.as_deref_mut() else {
        return;
    };
    let script_bytes = &ctx.src[raw.start_byte()..raw.end_byte()];
    let Some(tree) = parser.parse(script_bytes, None) else {
        return;
    };
    let base_line = raw.start_position().row;
    let base_byte = raw.start_byte();
    let mut sub = TypeScriptLayer.extract(ctx.path, script_bytes, &tree);
    sub.symbols.extend(top_level_vars(
        LangId::TypeScript,
        tree.root_node(),
        script_bytes,
    ));
    if let Some(comp) = sfc_component(ctx.path) {
        let mut members = Vec::new();
        component_members(
            tree.root_node(),
            tree.root_node(),
            script_bytes,
            &mut members,
        );
        for (node, name, event) in members {
            sub.symbols.push(SymbolDef {
                name,
                owner_type: Some(comp.clone()),
                trait_name: None,
                // A template reads its component's props by name, not its events.
                kind: match event {
                    true => SymbolKind::Method,
                    false => SymbolKind::Variable,
                },
                params: Vec::new(),
                return_type: None,
                signature: compact_ws(node_text(node, script_bytes)),
                span: node_span(node),
                locals: Vec::new(),
                decl: Default::default(),
            });
        }
    }
    let sym_offset = facts.symbols.len();

    facts.imports.extend(sub.imports);
    // Which imports are default or whole-module ones: `import UserCard from './UserCard.vue'`.
    (facts.generics.ts_whole).append(&mut sub.generics.ts_whole);
    for td in &mut sub.types {
        shift_span(&mut td.span, base_line, base_byte);
        for f in &mut td.fields {
            shift_span(&mut f.span, base_line, base_byte);
        }
    }
    facts.types.extend(sub.types);

    for sym in &mut sub.symbols {
        shift_span(&mut sym.span, base_line, base_byte);
        for loc in &mut sym.locals {
            loc.decl_byte += base_byte;
            shift_span(&mut loc.scope_span, base_line, base_byte);
        }
    }
    facts.symbols.extend(sub.symbols);
    // Vue `<script setup>` declares its state at the top: `const a = useApi(); a.increment()`.
    let program = node_span(tree.root_node());
    let whole = is_component(ctx.path).then(|| Span {
        start_line: 1,
        end_line: ctx.src_text.lines().count(),
        start_byte: 0,
        end_byte: ctx.src.len(),
    });
    for loc in &mut sub.top_locals {
        loc.decl_byte += base_byte;
        // What a component's script declares at its top is in sight in its template.
        match whole.filter(|_| loc.scope_span == program) {
            Some(file) => loc.scope_span = file,
            None => shift_span(&mut loc.scope_span, base_line, base_byte),
        }
    }
    facts.top_locals.extend(sub.top_locals);

    for call in &mut sub.calls {
        call.line += base_line;
        call.byte_offset += base_byte;
        if let Some(idx) = &mut call.enclosing_symbol {
            *idx += sym_offset;
        }
    }
    facts.calls.extend(sub.calls);
}

/// Props and events a component script declares: Vue `defineProps<{ title: string }>()`,
/// `defineProps({ title: String })` / `(['title'])`, `defineEmits<{ (e: 'save'): void }>()` /
/// `<{ save: [] }>` / `(['save'])`, either type also by the name of an `interface` or `type` of
/// the script, `defineModel('open')`, and Svelte 5 `let { title } = $props()`. The flag: an event.
/// shortcut: an imported type and the parts of `A & B` or `extends` are not followed.
fn component_members<'a>(
    node: Node<'a>,
    root: Node<'a>,
    src: &[u8],
    out: &mut Vec<(Node<'a>, String, bool)>,
) {
    let text = |n: Node<'_>| node_text(n, src).trim_matches(['\'', '"', '`']).to_string();
    let callee = |n: Node<'_>| n.child_by_field_name("function").map(|f| node_text(f, src));
    let mut cursor = node.walk();
    let kids = |n: Node<'a>| {
        let mut c = n.walk();
        n.named_children(&mut c).collect::<Vec<_>>()
    };
    match node.kind() {
        "call_expression" if matches!(callee(node), Some("defineProps" | "defineEmits")) => {
            let event = callee(node) == Some("defineEmits");
            let typed = node
                .child_by_field_name("type_arguments")
                .and_then(|t| t.named_child(0))
                .and_then(|t| match t.kind() {
                    "type_identifier" => (kids(root).into_iter())
                        .map(|d| d.child_by_field_name("declaration").unwrap_or(d))
                        .find(|d| {
                            matches!(d.kind(), "interface_declaration" | "type_alias_declaration")
                                && d.child_by_field_name("name")
                                    .is_some_and(|n| node_text(n, src) == node_text(t, src))
                        })
                        .and_then(|d| {
                            d.child_by_field_name("body")
                                .or_else(|| d.child_by_field_name("value"))
                        }),
                    _ => Some(t),
                })
                .filter(|t| matches!(t.kind(), "object_type" | "interface_body"));
            for m in typed.map(kids).unwrap_or_default() {
                let name = match m.kind() {
                    "property_signature" => m.child_by_field_name("name"),
                    // `(e: 'save', id: number): void`: the event is the first parameter's type.
                    "call_signature" => m
                        .child_by_field_name("parameters")
                        .and_then(|p| p.named_child(0))
                        .and_then(|p| p.child_by_field_name("type"))
                        .and_then(|t| t.named_child(0))
                        .and_then(|t| t.named_child(0))
                        .filter(|s| s.kind() == "string"),
                    _ => None,
                };
                out.extend(name.map(|n| (m, text(n), event)));
            }
            let arg = node
                .child_by_field_name("arguments")
                .and_then(|a| a.named_child(0));
            for m in arg.map(kids).unwrap_or_default() {
                let name = match (arg.map(|a| a.kind()), m.kind()) {
                    (Some("array"), "string")
                    | (Some("object"), "shorthand_property_identifier") => Some(m),
                    (Some("object"), "pair") => m.child_by_field_name("key"),
                    _ => None,
                };
                out.extend(name.map(|n| (m, text(n), event)));
            }
        }
        // `defineModel<boolean>('open')`; without a name the prop is `modelValue`.
        "call_expression" if callee(node) == Some("defineModel") => {
            let name = node
                .child_by_field_name("arguments")
                .and_then(|a| a.named_child(0))
                .filter(|a| a.kind() == "string");
            out.push((node, name.map_or("modelValue".into(), text), false));
        }
        "variable_declarator"
            if node
                .child_by_field_name("value")
                .is_some_and(|v| v.kind() == "call_expression" && callee(v) == Some("$props")) =>
        {
            let pattern = node
                .child_by_field_name("name")
                .filter(|p| p.kind() == "object_pattern");
            for m in pattern.map(kids).unwrap_or_default() {
                let name = match m.kind() {
                    "shorthand_property_identifier_pattern" => Some(m),
                    "pair_pattern" => m.child_by_field_name("key"),
                    "object_assignment_pattern" => m.child_by_field_name("left"),
                    _ => None,
                };
                out.extend(name.map(|n| (m, text(n), false)));
            }
        }
        _ => {}
    }
    for child in node.named_children(&mut cursor) {
        component_members(child, root, src, out);
    }
}

fn extract_embedded_style(raw: Node<'_>, lang_attr: &str, src: &[u8], facts: &mut FileFacts) {
    let style = src
        .get(raw.start_byte()..raw.end_byte())
        .unwrap_or_default();
    let (row, byte) = (raw.start_position().row, raw.start_byte());
    extract_style(style, Dialect::from_name(lang_attr), None, row, byte, facts);
}

fn extract_tag(tag_node: Node<'_>, ctx: &mut HtmlCtx<'_>, facts: &mut FileFacts) {
    let Some(tag_name_node) = find_child_kind(tag_node, "tag_name") else {
        return;
    };
    let tag_name = node_text(tag_name_node, ctx.src);
    let upper = tag_name.starts_with(char::is_uppercase);
    let sfc = ctx
        .path
        .extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("vue") || e.eq_ignore_ascii_case("svelte"));
    // The child an attribute binds into: an Angular selector, or the SFC a Vue `<user-card>`
    // names in PascalCase.
    let vue = (ctx.path.extension()).is_some_and(|e| e.eq_ignore_ascii_case("vue"));
    let component = (upper || tag_name.contains('-')).then(|| {
        if vue && !upper {
            pascal_case(tag_name)
        } else {
            tag_name.to_string()
        }
    });
    if let Some(comp) = &component {
        let (line, byte) = (
            tag_name_node.start_position().row + 1,
            tag_name_node.start_byte(),
        );
        facts
            .calls
            .push(bare_call(tag_name, ctx.companion, line, byte));
        if comp != tag_name {
            facts.calls.push(bare_call(comp, ctx.companion, line, byte));
        }
        // `<UserCard>` is `<user-card>` too: a use is found under either spelling.
        let kebab = kebab_case(tag_name);
        if vue && upper && kebab.contains('-') {
            facts
                .calls
                .push(bare_call(&kebab, ctx.companion, line, byte));
        }
    }

    let mut cursor = tag_node.walk();
    for attr in tag_node.named_children(&mut cursor) {
        if attr.kind() != "attribute" {
            continue;
        }
        let Some(name_node) = find_child_kind(attr, "attribute_name") else {
            continue;
        };
        let attr_name = node_text(name_node, ctx.src);
        let attr_line = name_node.start_position().row + 1;
        let attr_byte = name_node.start_byte();
        let val_node = extract_attr_value_node(attr, ctx.src);
        let braced = val_node.is_some_and(|v| node_text(v, ctx.src).starts_with('{'));
        let binding = component
            .as_ref()
            .and_then(|_| component_binding(attr_name, sfc || upper || braced));
        if let Some(name) = &binding {
            facts.calls.push(CallSite {
                receiver: Some(ReceiverExpr::Constructed(format!("<{tag_name}>"))),
                ..bare_call(name, ctx.companion, attr_line, attr_byte)
            });
        }
        // `*ifAdmin="x"`, `[ifAdmin]="x"` set the input a directive names like its selector.
        let directive = (attr_name.strip_prefix('*'))
            .or_else(|| attr_name.strip_prefix('[')?.strip_suffix(']'))
            .filter(|n| !n.contains('-') && is_css_ident(n));
        if let Some(name) = directive {
            facts.calls.push(CallSite {
                receiver: Some(ReceiverExpr::Constructed(format!("<{name}>"))),
                ..bare_call(name, ctx.companion, attr_line, attr_byte)
            });
        }

        // `#ref`, `let-item`, and slot props `#item="{ row }"` / `v-slot="{ row }"` are locals.
        if let Some(name) = attr_name
            .strip_prefix('#')
            .or(attr_name.strip_prefix("let-"))
        {
            ctx.locals.insert(name.to_string());
        }
        if (attr_name.starts_with('#') || attr_name.starts_with("v-slot"))
            && let Some(vn) = val_node
        {
            let props = node_text(vn, ctx.src);
            ctx.locals.extend(idents(props).map(str::to_string));
            if let Some(element) = ctx.element {
                let at = vn.start_byte();
                let scope = Span {
                    start_byte: at,
                    ..element
                };
                (facts.generics.ts_template)
                    .extend(slot_props(props).map(|n| (n.to_string(), at, scope)));
            }
        }

        // Class names toggled by bindings: `[class.active]`, Svelte `class:active`, object keys
        // of `[ngClass]="{ active: x }"` / Vue `:class`; structural directives `*ifAuthenticated`.
        let toggled = attr_name
            .strip_prefix("[class.")
            .and_then(|r| r.strip_suffix(']'))
            .or_else(|| attr_name.strip_prefix("class:"))
            .or_else(|| attr_name.strip_prefix('*'));
        if let Some(name) = toggled.filter(|n| is_css_ident(n)) {
            facts
                .calls
                .push(bare_call(name, ctx.companion, attr_line, attr_byte));
        } else if matches!(
            attr_name,
            "[ngClass]" | "[class]" | ":class" | "v-bind:class"
        ) && let Some(vn) = val_node
        {
            extract_class_object_keys(ctx, vn, facts);
        }

        if let Some(vn) = val_node {
            for id in id_references(attr_name, node_text(vn, ctx.src)) {
                facts.calls.push(CallSite {
                    receiver: Some(ReceiverExpr::Constructed(format!("<#{id}>"))),
                    ..bare_call(id, ctx.companion, attr_line, attr_byte)
                });
            }
        }

        if attr_name.eq_ignore_ascii_case("id")
            && let Some(vn) = val_node
        {
            let val = node_text(vn, ctx.src).trim();
            if !val.is_empty() {
                facts.symbols.push(SymbolDef {
                    name: val.to_string(),
                    owner_type: ctx.companion.map(str::to_string),
                    trait_name: None,
                    kind: SymbolKind::Function,
                    params: Vec::new(),
                    return_type: None,
                    signature: format!("<{tag_name} id=\"{val}\">"),
                    span: node_span(attr),
                    locals: Vec::new(),
                    decl: Default::default(),
                });
            }
        } else if is_test_hook_attr(attr_name) {
            facts.calls.push(CallSite {
                type_args: Vec::new(),
                ref_args: 0,
                callee_name: attr_name.to_string(),
                receiver: None,
                args: Vec::new(),
                enclosing_symbol: None,
                enclosing_type: ctx.companion.map(str::to_string),
                line: attr_line,
                byte_offset: attr_byte,
            });
            if let Some(vn) = val_node {
                let val = node_text(vn, ctx.src).trim();
                if !val.is_empty() && !val.contains("{{") {
                    facts.symbols.push(SymbolDef {
                        name: val.to_string(),
                        owner_type: ctx.companion.map(str::to_string),
                        trait_name: None,
                        kind: SymbolKind::Function,
                        params: Vec::new(),
                        return_type: None,
                        signature: format!("<{tag_name} {attr_name}=\"{val}\">"),
                        span: node_span(attr),
                        locals: Vec::new(),
                        decl: Default::default(),
                    });
                }
            }
        } else if attr_name.starts_with("aria-") {
            facts.calls.push(CallSite {
                type_args: Vec::new(),
                ref_args: 0,
                callee_name: attr_name.to_string(),
                receiver: None,
                args: Vec::new(),
                enclosing_symbol: None,
                enclosing_type: ctx.companion.map(str::to_string),
                line: attr_line,
                byte_offset: attr_byte,
            });
        } else if attr_name.eq_ignore_ascii_case("class")
            && let Some(vn) = val_node
        {
            let val = node_text(vn, ctx.src);
            for cls in val.split_whitespace() {
                if !cls.contains('{') && !cls.contains('}') && is_css_ident(cls) {
                    facts.calls.push(CallSite {
                        type_args: Vec::new(),
                        ref_args: 0,
                        callee_name: cls.to_string(),
                        receiver: None,
                        args: Vec::new(),
                        enclosing_symbol: None,
                        enclosing_type: ctx.companion.map(str::to_string),
                        line: vn.start_position().row + 1,
                        byte_offset: vn.start_byte(),
                    });
                }
            }
        } else if let Some(ev_name) = parse_event_binding_name(attr_name) {
            if ev_name.contains('-') && binding.is_none() {
                facts.calls.push(CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: ev_name.to_string(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: None,
                    enclosing_type: ctx.companion.map(str::to_string),
                    line: attr_line,
                    byte_offset: attr_byte,
                });
            }
            if let Some(vn) = val_node {
                let raw = node_text(vn, ctx.src);
                let (expr, off) = strip_svelte_braces(raw);
                extract_ts_expr_calls(
                    ctx,
                    expr,
                    vn.start_position().row,
                    vn.start_byte() + off,
                    true,
                    facts,
                );
            }
        } else if let Some(vn) = val_node
            && (is_template_expr_attr(attr_name) || node_text(vn, ctx.src).starts_with('{'))
        {
            let raw = node_text(vn, ctx.src);
            let (expr, off) = strip_svelte_braces(raw);
            // Svelte 5 handlers: `onclick={increment}`.
            let handler = off == 1 && attr_name.starts_with("on");
            extract_ts_expr_calls(
                ctx,
                expr,
                vn.start_position().row,
                vn.start_byte() + off,
                handler,
                facts,
            );
        }
    }
}

fn extract_text_bindings(text_node: Node<'_>, ctx: &mut HtmlCtx<'_>, facts: &mut FileFacts) {
    let text = node_text(text_node, ctx.src);
    let base_byte = text_node.start_byte();
    let base_line = text_node.start_position().row;

    if ctx.path.extension().is_some_and(|e| e == "svelte") {
        extract_svelte_blocks(text, base_line, base_byte, ctx, facts);
        return;
    }

    // The grammar ends a text node at `&`, `<` and `>`, so `@if (a && b)` / `{{ n > 0 }}` spill
    // into the nodes after it: an expression opened in this node is read on into the file.
    let tail = (ctx.src_text.get(base_byte..))
        .filter(|t| t.starts_with(text))
        .unwrap_or(text);
    let mut search_from = 0usize;
    while let Some(rel_open) = text.get(search_from..).and_then(|t| t.find("{{")) {
        let open = search_from + rel_open + 2;
        let Some(rel_close) = tail[open..].find("}}") else {
            break;
        };
        let expr = &tail[open..open + rel_close];
        let line_delta = tail[..open].bytes().filter(|&b| b == b'\n').count();
        extract_ts_expr_calls(
            ctx,
            expr,
            base_line + line_delta,
            base_byte + open,
            false,
            facts,
        );
        search_from = open + rel_close + 2;
    }

    // Angular control flow `@if (...)`, `@else if (...)`, `@for (...)`, `@switch (...)`
    let bytes = tail.as_bytes();
    let mut i = 0usize;
    while i < text.len() {
        if bytes[i] == b'@' {
            let rest = &tail[i + 1..];
            let kw_end = rest
                .find(|c: char| !c.is_ascii_alphabetic())
                .unwrap_or(rest.len());
            let kw = &rest[..kw_end];
            let mut after = rest[kw_end..].trim_start();
            if kw == "else" {
                after = after.strip_prefix("if").map_or(after, str::trim_start);
            }
            // `@let total = price * 2;` declares a template local, read like `let` in `*ngFor`.
            if kw == "let"
                && rest[kw_end..].starts_with(char::is_whitespace)
                && let Some(end) = rest.find(';')
            {
                let line_delta = tail[..i].bytes().filter(|&b| b == b'\n').count();
                let expr = &rest[..end];
                extract_ts_expr_calls(
                    ctx,
                    expr,
                    base_line + line_delta,
                    base_byte + i + 1,
                    false,
                    facts,
                );
                i += 1 + end;
                continue;
            }
            if matches!(kw, "if" | "for" | "switch" | "else") && after.starts_with('(') {
                let open = tail.len() - after.len();
                if let Some(close) = find_matching_paren(bytes, open) {
                    let expr = &tail[open + 1..close];
                    let line_delta = tail[..open + 1].bytes().filter(|&b| b == b'\n').count();
                    extract_ts_expr_calls(
                        ctx,
                        expr,
                        base_line + line_delta,
                        base_byte + open + 1,
                        false,
                        facts,
                    );
                    i = close + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
}

fn bare_call(name: &str, companion: Option<&str>, line: usize, byte_offset: usize) -> CallSite {
    CallSite {
        type_args: Vec::new(),
        ref_args: 0,
        callee_name: name.to_string(),
        receiver: None,
        args: Vec::new(),
        enclosing_symbol: None,
        enclosing_type: companion.map(str::to_string),
        line,
        byte_offset,
    }
}

/// Keys of a class-toggle object literal, `{ active: x, 'btn btn-lg': y }`, as class uses.
fn extract_class_object_keys(ctx: &mut HtmlCtx<'_>, vn: Node<'_>, facts: &mut FileFacts) {
    let Some(parser) = ctx.ts_parser.as_deref_mut() else {
        return;
    };
    // Parenthesized so `{ active: x }` parses as an object, not a block with a label.
    let wrapped = format!("({})", node_text(vn, ctx.src));
    let Some(tree) = parser.parse(wrapped.as_bytes(), None) else {
        return;
    };
    let mut stack = vec![tree.root_node()];
    while let Some(n) = stack.pop() {
        if n.kind() == "pair"
            && let Some(key) = n.child_by_field_name("key")
        {
            let line = vn.start_position().row + key.start_position().row + 1;
            let byte = vn.start_byte() + key.start_byte() - 1;
            for cls in node_text(key, wrapped.as_bytes())
                .trim_matches(['\'', '"'])
                .split_whitespace()
                .filter(|c| is_css_ident(c))
            {
                facts.calls.push(bare_call(cls, ctx.companion, line, byte));
            }
        }
        let mut cursor = n.walk();
        stack.extend(n.named_children(&mut cursor));
    }
}

/// Angular pipe names in `x | date: 'y'`: a single `|` outside quotes is a pipe, not bitwise or.
fn extract_pipes(
    ctx: &HtmlCtx<'_>,
    expr: &str,
    base_line: usize,
    base_byte: usize,
    facts: &mut FileFacts,
) {
    let b = expr.as_bytes();
    let mut quote: Option<u8> = None;
    let mut i = 0usize;
    while i < b.len() {
        let c = b[i];
        if let Some(q) = quote {
            if c == b'\\' {
                i += 1;
            } else if c == q {
                quote = None;
            }
        } else if matches!(c, b'\'' | b'"' | b'`') {
            quote = Some(c);
        } else if c == b'|' {
            if b.get(i + 1) == Some(&b'|') {
                i += 2;
                continue;
            }
            let start = i
                + 1
                + (b[i + 1..]
                    .iter()
                    .take_while(|x| x.is_ascii_whitespace())
                    .count());
            let len = b[start..]
                .iter()
                .take_while(|x| x.is_ascii_alphanumeric() || matches!(x, b'_' | b'$'))
                .count();
            if len > 0 && b[start].is_ascii_alphabetic() {
                let line = base_line + expr[..start].matches('\n').count() + 1;
                let (pipe, at) = (&expr[start..start + len], base_byte + start);
                (facts.calls).push(bare_call(pipe, ctx.companion, line, at));
                // `x | money` calls the pipe class's `transform`.
                facts.calls.push(CallSite {
                    receiver: Some(ReceiverExpr::Constructed(format!("<{pipe}>"))),
                    ..bare_call("transform", ctx.companion, line, at)
                });
            }
        }
        i += 1;
    }
}

/// Svelte text expressions: `{count}`, `{#if x > 3}`, `{:else if y}`, `{@html s}`,
/// `{#each items as item, i (item.id)}` (the names after `as` are locals).
fn extract_svelte_blocks(
    text: &str,
    base_line: usize,
    base_byte: usize,
    ctx: &mut HtmlCtx<'_>,
    facts: &mut FileFacts,
) {
    let mut from = 0usize;
    while let Some(rel) = text[from..].find('{') {
        let open = from + rel;
        let mut depth = 0i32;
        let Some(close) = text[open..].char_indices().find_map(|(i, c)| {
            depth += i32::from(c == '{') - i32::from(c == '}');
            (depth == 0).then_some(open + i)
        }) else {
            break;
        };
        from = close + 1;
        let mut start = open + 1;
        let inner = &text[start..close];
        if inner.starts_with(['#', ':', '@', '/']) {
            let kw_len = inner.find(char::is_whitespace).unwrap_or(inner.len());
            let kw = &inner[..kw_len];
            start += kw_len;
            if kw == ":else" && text[start..close].trim_start().starts_with("if ") {
                start += text[start..close].find("if ").map_or(0, |i| i + 3);
            }
        }
        let mut end = close;
        if let Some(as_at) = text[start..close].find(" as ") {
            let names = &text[start + as_at + 4..close];
            let names = names.split('(').next().unwrap_or(names);
            ctx.locals.extend(idents(names).map(str::to_string));
            end = start + as_at;
        }
        let line_delta = text[..start].matches('\n').count();
        extract_ts_expr_calls(
            ctx,
            &text[start..end],
            base_line + line_delta,
            base_byte + start,
            false,
            facts,
        );
    }
}

/// Parses template binding expression with `tree-sitter-typescript` (no hand-rolled JS lexer).
fn extract_ts_expr_calls(
    ctx: &mut HtmlCtx<'_>,
    expr: &str,
    base_line: usize,
    base_byte: usize,
    allow_bare_handler: bool,
    facts: &mut FileFacts,
) {
    let trimmed = expr.trim();
    if trimmed.is_empty() {
        return;
    }
    if !allow_bare_handler {
        extract_pipes(ctx, expr, base_line, base_byte, facts);
    }
    let declared = note_template_locals(&mut ctx.locals, expr);
    // `*ngIf="x$ | async as items"`, `let row of rows`: a variable the template declares.
    for name in &declared {
        let known = facts.symbols.iter().find(|s| {
            s.kind == SymbolKind::Variable && s.name == *name && s.span.start_line == base_line + 1
        });
        if let Some(element) = ctx.element {
            let at = known.map_or(base_byte, |s| s.span.start_byte);
            (facts.generics.ts_template).push((name.clone(), at, element));
        }
        if known.is_some() {
            continue;
        }
        facts.symbols.push(SymbolDef {
            name: name.clone(),
            owner_type: None,
            trait_name: None,
            kind: SymbolKind::Variable,
            params: Vec::new(),
            return_type: None,
            signature: format!(
                "template variable `{name}` ({})",
                trimmed.chars().take(80).collect::<String>()
            ),
            span: Span {
                start_line: base_line + 1,
                end_line: base_line + 1,
                start_byte: base_byte,
                end_byte: base_byte,
            },
            locals: Vec::new(),
            decl: Default::default(),
        });
    }
    let Some(parser) = ctx.ts_parser.as_deref_mut() else {
        return;
    };
    let Some(tree) = parser.parse(expr.as_bytes(), None) else {
        return;
    };
    let sub = TypeScriptLayer.extract(ctx.path, expr.as_bytes(), &tree);

    if !sub.calls.is_empty() {
        for mut call in sub.calls {
            call.line += base_line;
            call.byte_offset += base_byte;
            if call.receiver.is_none() {
                call.receiver = ctx.companion.map(|_| ReceiverExpr::This);
            }
            if call.enclosing_type.is_none() {
                call.enclosing_type = ctx.companion.map(str::to_string);
            }
            facts.calls.push(call);
        }
    } else if allow_bare_handler
        && let Some((name, recv)) =
            find_bare_handler_in_cst(tree.root_node(), expr.as_bytes(), ctx.companion)
    {
        facts.calls.push(CallSite {
            type_args: Vec::new(),
            ref_args: 0,
            callee_name: name,
            receiver: recv,
            args: Vec::new(),
            enclosing_symbol: None,
            enclosing_type: ctx.companion.map(str::to_string),
            line: base_line + 1,
            byte_offset: base_byte,
        });
        return;
    }

    // Plain reads of component members (`@if (isFollowingFeed)`, `[config]="listConfig"`) are
    // implicit `this.` accesses; template locals, pipe names and call targets are skipped.
    let mut stack = vec![tree.root_node()];
    while let Some(n) = stack.pop() {
        let mut cursor = n.walk();
        stack.extend(n.named_children(&mut cursor));
        if n.kind() != "identifier"
            || n.parent().is_some_and(|p| {
                p.kind() == "call_expression" && p.child_by_field_name("function") == Some(n)
            })
        {
            continue;
        }
        let name = node_text(n, expr.as_bytes());
        let before = expr[..n.start_byte()].trim_end();
        // A read of a template variable is a use of it, not of a component member.
        if ctx.locals.contains(name)
            && !declared.iter().any(|d| d == name)
            && !name.starts_with('$')
            && !(before.ends_with('|') && !before.ends_with("||"))
        {
            facts.calls.push(CallSite {
                type_args: Vec::new(),
                ref_args: 0,
                callee_name: name.to_string(),
                receiver: None,
                args: Vec::new(),
                enclosing_symbol: None,
                enclosing_type: None,
                line: base_line + n.start_position().row + 1,
                byte_offset: base_byte + n.start_byte(),
            });
            continue;
        }
        if name.starts_with('$')
            || ctx.locals.contains(name)
            || matches!(name, "track" | "of" | "as" | "let" | "in" | "undefined")
            || (before.ends_with('|') && !before.ends_with("||"))
        {
            continue;
        }
        facts.calls.push(CallSite {
            type_args: Vec::new(),
            ref_args: 0,
            callee_name: name.to_string(),
            receiver: ctx.companion.map(|_| ReceiverExpr::This),
            args: Vec::new(),
            enclosing_symbol: None,
            enclosing_type: ctx.companion.map(str::to_string),
            line: base_line + n.start_position().row + 1,
            byte_offset: base_byte + n.start_byte(),
        });
    }
}

fn idents(s: &str) -> impl Iterator<Item = &str> {
    s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '$'))
        .filter(|w| w.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_'))
}

/// The names slot props bind: `{ row, index: i, open = false }`, `props`.
fn slot_props(s: &str) -> impl Iterator<Item = &str> {
    // `{ row }: { row: Row }`, `props: Props`: the type binds nothing.
    let bound = match s.trim_start().starts_with(['{', '[']) {
        true => s.split("}:").next(),
        false => s.split(':').next(),
    };
    (bound.unwrap_or(s).split(','))
        .filter_map(|p| idents(p.split('=').next()?.rsplit(':').next()?).last())
}

/// Names a template expression declares: `let a`, `as a`, `@let a`, and loop variables before
/// ` of ` / ` in ` (`@for (a of xs; ..)`, `*ngFor="let a of xs"`, `v-for="(a, i) in xs"`).
fn note_template_locals(locals: &mut HashSet<String>, expr: &str) -> Vec<String> {
    let words: Vec<&str> = idents(expr).collect();
    let mut declared: Vec<String> = Vec::new();
    for w in words.windows(2) {
        if matches!(w[0], "let" | "as") {
            declared.push(w[1].to_string());
        }
    }
    if let Some(pos) = words.iter().position(|w| matches!(*w, "of" | "in"))
        && pos <= 3
    {
        declared.extend(
            words[..pos]
                .iter()
                .filter(|w| !matches!(**w, "let" | "const"))
                .map(|w| w.to_string()),
        );
    }
    declared.dedup();
    locals.extend(declared.iter().cloned());
    declared
}

fn find_bare_handler_in_cst(
    root: Node<'_>,
    src: &[u8],
    companion: Option<&str>,
) -> Option<(String, Option<ReceiverExpr>)> {
    let mut cur = root;
    while matches!(cur.kind(), "program" | "expression_statement") {
        cur = cur.named_child(0)?;
    }
    match cur.kind() {
        "identifier" => Some((
            node_text(cur, src).to_string(),
            companion.map(|_| ReceiverExpr::This),
        )),
        "member_expression" => {
            let prop = cur.child_by_field_name("property")?;
            let obj = cur.child_by_field_name("object")?;
            let obj_txt = node_text(obj, src);
            let recv = if obj_txt == "this" {
                Some(ReceiverExpr::This)
            } else {
                Some(ReceiverExpr::Ident(obj_txt.to_string()))
            };
            Some((node_text(prop, src).to_string(), recv))
        }
        _ => None,
    }
}

fn extract_attr_value_node<'a>(attr: Node<'a>, src: &[u8]) -> Option<Node<'a>> {
    if let Some(q) = find_child_kind(attr, "quoted_attribute_value") {
        // A Svelte `{...}` value quoted by `mask_svelte_braces` keeps its braces.
        if src.get(q.start_byte()) == Some(&b'{') {
            return Some(q);
        }
        return find_child_kind(q, "attribute_value");
    }
    find_child_kind(attr, "attribute_value")
}

fn find_attr_value(tag: Node<'_>, src: &[u8], name: &str) -> Option<String> {
    let mut cursor = tag.walk();
    for attr in tag.named_children(&mut cursor) {
        if attr.kind() == "attribute"
            && let Some(n) = find_child_kind(attr, "attribute_name")
            && node_text(n, src).eq_ignore_ascii_case(name)
            && let Some(v) = extract_attr_value_node(attr, src)
        {
            return Some(node_text(v, src).to_string());
        }
    }
    None
}

fn find_child_kind<'a>(node: Node<'a>, kind: &str) -> Option<Node<'a>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor).find(|c| c.kind() == kind)
}

fn strip_svelte_braces(s: &str) -> (&str, usize) {
    if let Some(inner) = s.strip_prefix('{').and_then(|r| r.strip_suffix('}')) {
        (inner, 1)
    } else {
        (s, 0)
    }
}

fn find_matching_paren(bytes: &[u8], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    let mut quote: Option<u8> = None;
    let mut i = open;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' | b'`' => quote = Some(b),
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The child prop or event an attribute of a component tag binds: Angular `[item]`, `(saved)`,
/// `[(value)]`; Vue `:title` / `v-bind:title` (kebab props as camelCase), `@save` / `v-on:save`;
/// Svelte `bind:value`, `on:save`; with `plain`, `title="x"` / Svelte `title={x}` too.
fn component_binding(attr: &str, plain: bool) -> Option<String> {
    let inner = |open: &str, close: &str| attr.strip_prefix(open)?.strip_suffix(close);
    let event = |n: &str| n.split(['.', '|']).next().map(str::to_string);
    let prop = if let Some(n) = inner("[(", ")]").or_else(|| inner("[", "]")) {
        n.to_string()
    } else if let Some(n) = inner("(", ")") {
        return event(n).filter(|n| is_css_ident(n));
    } else if let Some(n) = ["@", "v-on:", "on:"]
        .iter()
        .find_map(|p| attr.strip_prefix(p))
    {
        return event(n).filter(|n| is_css_ident(n));
    } else if let Some(n) = [":", "v-bind:", "v-model:", "bind:"]
        .iter()
        .find_map(|p| attr.strip_prefix(p))
    {
        camel_case(n.split('.').next().unwrap_or(n))
    } else if plain && !["v-", "data-", "aria-"].iter().any(|p| attr.starts_with(p)) {
        camel_case(attr)
    } else {
        return None;
    };
    let native = [
        "class", "style", "id", "key", "ref", "slot", "is", "ngClass", "ngStyle",
    ];
    (is_css_ident(&prop) && !native.contains(&prop.as_str())).then_some(prop)
}

/// `user-card` -> `userCard`.
fn camel_case(s: &str) -> String {
    let mut parts = s.split('-');
    let head = parts.next().unwrap_or_default().to_string();
    head + &parts.map(pascal_case).collect::<String>()
}

/// `user-card` -> `UserCard`.
pub(crate) fn pascal_case(s: &str) -> String {
    s.split(['-', '_'])
        .flat_map(|seg| {
            let mut c = seg.chars();
            c.next()
                .map(|f| f.to_uppercase().chain(c).collect::<String>())
        })
        .collect()
}

pub(crate) fn is_test_hook_attr(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "data-test" | "data-testid" | "data-test-id" | "data-cy" | "data-qa"
    )
}

fn parse_event_binding_name(attr: &str) -> Option<&str> {
    if let Some(inner) = attr.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        return Some(inner.split('.').next().unwrap_or(inner));
    }
    if let Some(rest) = attr.strip_prefix('@') {
        return Some(rest.split('.').next().unwrap_or(rest));
    }
    if let Some(rest) = attr.strip_prefix("on:") {
        return Some(rest.split('|').next().unwrap_or(rest));
    }
    // `onclick="boot()"`
    (attr.len() > 4 && attr.starts_with("on") && attr.bytes().all(|b| b.is_ascii_alphabetic()))
        .then_some(attr)
}

/// The ids an attribute refers to: `href="#menu"`, `data-target="#menu"`, `for="email"`,
/// `aria-describedby="hint error"`.
fn id_references<'v>(attr: &str, value: &'v str) -> impl Iterator<Item = &'v str> {
    let hash = matches!(attr, "href" | "xlink:href") || attr.starts_with("data-");
    let plain = matches!(
        attr,
        "for"
            | "form"
            | "list"
            | "headers"
            | "popovertarget"
            | "aria-activedescendant"
            | "aria-controls"
            | "aria-describedby"
            | "aria-details"
            | "aria-errormessage"
            | "aria-flowto"
            | "aria-labelledby"
            | "aria-owns"
    );
    (value.split_whitespace())
        .filter_map(move |v| match hash {
            true => v.strip_prefix('#'),
            false => plain.then_some(v),
        })
        .filter(|v| is_css_ident(v))
}

fn is_template_expr_attr(attr: &str) -> bool {
    attr.starts_with('[')
        || attr.starts_with('*')
        || attr.starts_with(':')
        || attr.starts_with("v-")
        || attr.starts_with("bind:")
}

fn shift_span(span: &mut Span, base_line: usize, base_byte: usize) {
    span.start_line += base_line;
    span.end_line += base_line;
    span.start_byte += base_byte;
    span.end_byte += base_byte;
}

// --- CSS / SCSS / Less via tree-sitter-css & tree-sitter-scss ---

#[derive(Clone, Copy, PartialEq, Eq)]
enum Dialect {
    Css,
    Scss,
    Sass,
    Less,
}

impl Dialect {
    /// By file extension or `<style lang>`.
    fn from_name(name: &str) -> Self {
        match name.to_ascii_lowercase().as_str() {
            "scss" => Self::Scss,
            "sass" => Self::Sass,
            "less" => Self::Less,
            _ => Self::Css,
        }
    }
}

/// Defs and uses of one stylesheet (a file, `<style>` block or Angular `styles:` string) whose
/// first byte is at `base_line`/`base_byte` of the file. `parsed` is reused when it still fits.
fn extract_style(
    src: &[u8],
    dialect: Dialect,
    parsed: Option<&Tree>,
    base_line: usize,
    base_byte: usize,
    facts: &mut FileFacts,
) {
    let converted = (dialect == Dialect::Sass).then(|| sass_to_scss(&String::from_utf8_lossy(src)));
    let text = converted.as_ref().map_or(src, |(c, _)| c.as_bytes());
    let lang: Language = if dialect == Dialect::Css {
        tree_sitter_css::LANGUAGE.into()
    } else {
        tree_sitter_scss::language()
    };
    let (masked, refs, namespaced) = scan_style(text, dialect);
    let tree = match parsed {
        Some(t) if converted.is_none() && masked == text => t.clone(),
        _ => {
            let mut parser = Parser::new();
            let Some(t) = parser
                .set_language(&lang)
                .ok()
                .and_then(|()| parser.parse(&masked, None))
            else {
                return;
            };
            t
        }
    };
    let tree = reparse_blank_nth_args(&tree, &masked, &lang).unwrap_or(tree);
    let (first_sym, first_call) = (facts.symbols.len(), facts.calls.len());
    walk_css(tree.root_node(), text, &[], base_line, facts);
    if dialect == Dialect::Css {
        // Plain CSS has no user functions: `rgba()` is no use of a same-named JS function.
        let mut k = 0;
        facts.calls.retain(|c| {
            k += 1;
            k <= first_call || c.callee_name.starts_with("--")
        });
    }
    for (at, row, name) in refs {
        facts
            .calls
            .push(bare_call(&name, None, base_line + row + 1, at));
    }
    // `ns.$x`, `@include ns.m`, `ns.f()` read the module `@use 'x' as ns` imported.
    for c in facts.calls.iter_mut().skip(first_call) {
        if let Some((_, ns)) = namespaced.iter().find(|(at, _)| *at == c.byte_offset) {
            c.receiver = Some(ReceiverExpr::Ident(ns.clone()));
        }
    }
    facts.imports.extend(style_imports(&masked));
    // Sass was rewritten on the same rows; map byte offsets back column by column.
    let (from, to) = (line_starts(text), line_starts(src));
    let fix = |b: usize| {
        base_byte
            + converted.as_ref().map_or(b, |(_, shifts)| {
                map_offset(b, &from, &to, src.len(), shifts)
            })
    };
    for s in facts.symbols.iter_mut().skip(first_sym) {
        s.span.start_byte = fix(s.span.start_byte);
        s.span.end_byte = fix(s.span.end_byte);
    }
    for c in facts.calls.iter_mut().skip(first_call) {
        c.byte_offset = fix(c.byte_offset);
    }
}

/// Sass `@use 'x' as ns;` / `@use 'x';` (namespace `x`) / `@forward` / `@import 'a', 'b';` as
/// whole-module imports (`original_name` `*`), the module path without its extension.
fn style_imports(masked: &[u8]) -> Vec<Import> {
    let text = String::from_utf8_lossy(masked);
    let mut out = Vec::new();
    for st in text.split([';', '{', '}']).map(str::trim) {
        let Some(rest) = ["@use", "@forward", "@import"]
            .iter()
            .find_map(|k| st.strip_prefix(k))
            .filter(|r| r.starts_with([' ', '\t', '\n', '\'', '"']))
        else {
            continue;
        };
        let alias = rest
            .split_once(" as ")
            .map(|(_, a)| a.split_whitespace().next().unwrap_or_default());
        for module in rest.split(['\'', '"']).skip(1).step_by(2) {
            let module = [".scss", ".sass", ".less", ".css"]
                .iter()
                .find_map(|e| module.strip_suffix(e))
                .unwrap_or(module);
            // `@use 'sass:math'` is `math`.
            let file = module.rsplit(['/', ':']).next().unwrap_or(module);
            let local = alias.unwrap_or_else(|| file.trim_start_matches('_'));
            if !module.is_empty() && local != "*" {
                out.push(Import {
                    local_name: local.to_string(),
                    original_name: "*".to_string(),
                    module_path: module.to_string(),
                });
            }
        }
    }
    out
}

fn line_starts(s: &[u8]) -> Vec<usize> {
    std::iter::once(0)
        .chain(
            s.iter()
                .enumerate()
                .filter(|&(_, &b)| b == b'\n')
                .map(|(i, _)| i + 1),
        )
        .collect()
}

/// The byte at the same row and column (clamped to the line) of another text; `shifts[row]` =
/// `(indent, delta)` undoes a prefix that grew by `delta` bytes at `indent` (`+m` -> `@include m`).
fn map_offset(
    b: usize,
    from: &[usize],
    to: &[usize],
    to_len: usize,
    shifts: &[(usize, usize)],
) -> usize {
    let row = from.partition_point(|&s| s <= b).saturating_sub(1);
    let col = b.saturating_sub(from.get(row).copied().unwrap_or(0));
    let (indent, delta) = shifts.get(row).copied().unwrap_or_default();
    let col = if col >= indent + delta {
        col - delta
    } else {
        col.min(indent)
    };
    let start = to.get(row).copied().unwrap_or(to_len);
    let end = to.get(row + 1).map_or(to_len, |e| e.saturating_sub(1));
    (start + col).min(end)
}

/// Indented Sass as SCSS, row for row: `{`, `;` and `}` are appended to statement ends, `=m`
/// and `+m` become `@mixin m` and `@include m`. A statement goes on over lines ending in `,` or
/// while a `(` / `[` is open (`$map: (` ... `)`, `+m(1,` ... `2)`).
fn sass_to_scss(src: &str) -> (String, Vec<(usize, usize)>) {
    let lines: Vec<&str> = src.split('\n').map(|l| l.trim_end_matches('\r')).collect();
    // Where a trailing `// note` starts; `url(http://x)` has no space before its `//`.
    let cuts: Vec<usize> = lines
        .iter()
        .map(|l| {
            l.match_indices("//")
                .find(|&(p, _)| p == 0 || l[..p].ends_with([' ', '\t']))
                .map_or(l.len(), |(p, _)| p)
        })
        .collect();
    // Lines that start inside an open bracket continue the statement before them.
    let mut depth = 0usize;
    // Indent of the statement that opened the bracket.
    let mut start = 0usize;
    let mut quote: Option<char> = None;
    let cont: Vec<bool> = lines
        .iter()
        .zip(&cuts)
        .map(|(l, &cut)| {
            let body = l.trim_start();
            let indent = l.len() - body.len();
            // A continuation is indented past its statement or closes the bracket, so a stray
            // `(` (in a comment) cannot swallow the rest of the file.
            let inside =
                depth > 0 && (body.is_empty() || indent > start || body.starts_with([')', ']']));
            if !inside {
                depth = 0;
                start = indent;
            }
            for c in l[..cut].chars() {
                match (quote, c) {
                    (Some(q), _) if c == q => quote = None,
                    (Some(_), _) => {}
                    (None, '"' | '\'') => quote = Some(c),
                    (None, '(' | '[') => depth += 1,
                    (None, ')' | ']') => depth = depth.saturating_sub(1),
                    _ => {}
                }
            }
            quote = None;
            inside
        })
        .collect();
    let mut comment_indent: Option<usize> = None;
    let indents: Vec<Option<usize>> = lines
        .iter()
        .zip(&cont)
        .map(|(l, &inside)| {
            let body = l.trim_start();
            let indent = l.len() - body.len();
            if body.is_empty() || inside {
                return None;
            }
            if comment_indent.is_some_and(|c| indent > c) {
                return None;
            }
            comment_indent = None;
            if body.starts_with("//") || body.starts_with("/*") {
                comment_indent = Some(indent);
                return None;
            }
            Some(indent)
        })
        .collect();
    let mut open: Vec<usize> = Vec::new();
    let mut out: Vec<String> = lines.iter().map(|l| (*l).to_string()).collect();
    let mut shifts = vec![(0, 0); lines.len()];
    for (i, line) in lines.iter().enumerate() {
        let Some(indent) = indents.get(i).copied().flatten() else {
            continue;
        };
        // The statement's last line, where its `{` / `;` / `}` go.
        let last = i + cont.iter().skip(i + 1).take_while(|&&c| c).count();
        let next = indents.iter().skip(last + 1).find_map(|n| *n).unwrap_or(0);
        let split = |j: usize| {
            let l = lines.get(j).copied().unwrap_or_default();
            let (code, note) = l.split_at(cuts.get(j).copied().unwrap_or(l.len()).min(l.len()));
            (code.trim_end().to_string(), note)
        };
        let (code, note) = split(i);
        let code = &code[indent.min(code.len())..];
        let mut s = line[..indent].to_string();
        let keyword = match code.as_bytes() {
            [b'=', c, ..] if c.is_ascii_alphabetic() => "@mixin ",
            [b'+', c, ..] if c.is_ascii_alphabetic() => "@include ",
            _ => "",
        };
        if keyword.is_empty() {
            s += code;
        } else {
            s += keyword;
            s += &code[1..];
            if let Some(sh) = shifts.get_mut(i) {
                *sh = (indent, keyword.len() - 1);
            }
        }
        let (mut end, end_note) = if last == i {
            (s, note)
        } else {
            if let Some(o) = out.get_mut(i) {
                *o = format!("{s}{}{note}", if note.is_empty() { "" } else { " " });
            }
            split(last)
        };
        if next > indent {
            end += " {";
            open.push(indent);
        } else if !end.ends_with(',') {
            end.push(';');
        }
        while open.last().is_some_and(|&o| o >= next) {
            open.pop();
            end += " }";
        }
        if !end_note.is_empty() {
            end.push(' ');
            end += end_note;
        }
        if let Some(o) = out.get_mut(last) {
            *o = end;
        }
    }
    (out.join("\n"), shifts)
}

/// The masked text, the uses `(byte, row, name)`, and the `ns.` module of a use at `byte`.
type ScannedStyle = (Vec<u8>, Vec<(usize, usize, String)>, Vec<(usize, String)>);

/// One pass over a stylesheet. Returns a same-length copy that the grammar parses cleanly
/// (comments, `@extend` and Less mixin-call statements blanked, `ns.` member prefixes blanked,
/// Less `@var` as `$var`) and the uses found as `(byte, row, name)`: `@include`/`@extend`
/// targets, Less mixin calls, `$var`/Less `@var` reads and `animation` keyframes names.
/// Selector-like names are sigil-less, like the defs (`%ph`, `@var` -> `ph`, `var`).
fn scan_style(text: &[u8], dialect: Dialect) -> ScannedStyle {
    let mut out = text.to_vec();
    let mut refs: Vec<(usize, usize, String)> = Vec::new();
    let mut namespaced: Vec<(usize, String)> = Vec::new();
    let lossy = |from: usize, to: usize| String::from_utf8_lossy(&text[from..to]).into_owned();
    let sassy = dialect != Dialect::Css;
    let less = dialect == Dialect::Less;
    let ident_end = |from: usize| {
        from + text
            .get(from..)
            .unwrap_or_default()
            .iter()
            .take_while(|&&b| is_css_ident_byte(b))
            .count()
    };
    let blank = |out: &mut Vec<u8>, from: usize, to: usize| {
        for b in out.iter_mut().take(to).skip(from) {
            if *b != b'\n' {
                *b = b' ';
            }
        }
    };
    let (mut i, mut row, mut stmt, mut at_start) = (0usize, 0usize, 0usize, true);
    let mut quote: Option<u8> = None;
    let mut paren = 0usize;
    while let Some(&b) = text.get(i) {
        if b == b'\n' {
            row += 1;
        }
        if let Some(q) = quote {
            if b == b'\\' {
                i += 1;
                row += usize::from(text.get(i) == Some(&b'\n'));
            } else if b == q || b == b'\n' {
                quote = None;
            }
            i += 1;
            continue;
        }
        let next = text.get(i + 1).copied();
        // Not `http://x` or `url(//cdn/x)`.
        let line_comment = sassy
            && b == b'/'
            && next == Some(b'/')
            && !text[..i]
                .iter()
                .rev()
                .find(|c| !c.is_ascii_whitespace())
                .is_some_and(|c| matches!(c, b':' | b'('));
        if line_comment || (b == b'/' && next == Some(b'*')) {
            let end = if line_comment {
                text[i..]
                    .iter()
                    .position(|&c| c == b'\n')
                    .map_or(text.len(), |p| i + p)
            } else {
                text[i + 2..]
                    .windows(2)
                    .position(|w| w == b"*/")
                    .map_or(text.len(), |p| i + 2 + p + 2)
            };
            row += text[i..end].iter().filter(|&&c| c == b'\n').count();
            blank(&mut out, i, end);
            i = end;
            continue;
        }
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'{' | b'}' => paren = 0,
            _ => {}
        }
        // Less separates arguments with `;` too: `.m(@a; @b: 2px)`.
        if matches!(b, b'{' | b'}') || (b == b';' && paren == 0) {
            let st = text.get(stmt..i).unwrap_or_default();
            let st_row = row.saturating_sub(st.iter().filter(|&&c| c == b'\n').count());
            let word = |w: &[u8]| {
                st.starts_with(w) && st.get(w.len()).is_some_and(|c| c.is_ascii_whitespace())
            };
            let less_extend = less && st.starts_with(b"&:extend(");
            if sassy && b != b'{' && (word(b"@extend") || less_extend) {
                for (p, _) in st.iter().enumerate().filter(|&(p, &c)| {
                    matches!(c, b'%' | b'.') && p > 0 && !is_css_ident_byte(st[p - 1])
                }) {
                    let end = ident_end(stmt + p + 1);
                    if end > stmt + p + 1 {
                        let name = String::from_utf8_lossy(&text[stmt + p + 1..end]).into_owned();
                        refs.push((stmt + p + 1, st_row, name));
                    }
                }
                blank(&mut out, stmt, i + usize::from(b == b';'));
            } else if sassy && word(b"@include") {
                let start = stmt
                    + 8
                    + st[8..]
                        .iter()
                        .take_while(|c| c.is_ascii_whitespace())
                        .count();
                let mut name_at = start;
                let mut end = ident_end(start);
                if text.get(end) == Some(&b'.') {
                    blank(&mut out, start, end + 1);
                    namespaced.push((end + 1, lossy(start, end)));
                    name_at = end + 1;
                    end = ident_end(name_at);
                }
                if end > name_at {
                    let name = String::from_utf8_lossy(&text[name_at..end]).into_owned();
                    refs.push((name_at, st_row, name));
                }
            } else if less
                && b != b'{'
                && matches!(st.first(), Some(b'.' | b'#'))
                && !st.starts_with(b"#{")
            {
                // `.bordered(4px);`, `.rounded;`, `#ns > .m();`: the last name before `(`.
                let head = st.iter().position(|&c| c == b'(').unwrap_or(st.len());
                if let Some(p) = st[..head].iter().rposition(|&c| matches!(c, b'.' | b'#')) {
                    let end = ident_end(stmt + p + 1);
                    if end > stmt + p + 1 {
                        let name = String::from_utf8_lossy(&text[stmt + p + 1..end]).into_owned();
                        refs.push((stmt + p + 1, st_row, name));
                    }
                }
                blank(&mut out, stmt, i + usize::from(b == b';'));
            } else if b != b'{'
                && (st.starts_with(b"animation:")
                    || st.starts_with(b"animation-name:")
                    || st.starts_with(b"animation "))
            {
                // Every plain word of the value but the animation keywords is a keyframes name.
                const KEYWORDS: &[&str] = &[
                    "ease",
                    "ease-in",
                    "ease-out",
                    "ease-in-out",
                    "linear",
                    "step-start",
                    "step-end",
                    "infinite",
                    "normal",
                    "reverse",
                    "alternate",
                    "alternate-reverse",
                    "none",
                    "forwards",
                    "backwards",
                    "both",
                    "running",
                    "paused",
                    "initial",
                    "inherit",
                    "unset",
                    "revert",
                    "revert-layer",
                ];
                let colon = st.iter().position(|&c| c == b':').unwrap_or(st.len());
                let mut p = colon;
                while p < st.len() {
                    let at = stmt + p;
                    let starts = st[p].is_ascii_alphabetic()
                        || (st[p] == b'-' && st.get(p + 1).is_some_and(u8::is_ascii_alphabetic));
                    if starts
                        && !is_css_ident_byte(st[p - 1])
                        && !matches!(st[p - 1], b'$' | b'@' | b'.')
                    {
                        let end = ident_end(at);
                        let name = lossy(at, end);
                        if text.get(end) != Some(&b'(')
                            && !KEYWORDS.iter().any(|k| k.eq_ignore_ascii_case(&name))
                        {
                            let r = st_row + st[..p].iter().filter(|&&c| c == b'\n').count();
                            refs.push((at, r, name));
                        }
                        p = end - stmt;
                    } else {
                        p += 1;
                    }
                }
            }
            stmt = i + 1;
            at_start = true;
            i += 1;
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        let first = std::mem::take(&mut at_start);
        if first {
            stmt = i;
        }
        if b == b'"' || b == b'\'' {
            quote = Some(b);
        } else if (sassy && b == b'$') || (less && b == b'@') {
            let end = ident_end(i + 1);
            if end > i + 1 {
                let after = text[end..].iter().find(|c| !c.is_ascii_whitespace());
                let is_def = after == Some(&b':');
                if b == b'@' {
                    // `@media`, `@import`: an at-rule starts a statement and is no assignment.
                    if first && !is_def {
                        i = end;
                        continue;
                    }
                    out[i] = b'$';
                }
                if !is_def {
                    let from = if b == b'@' { i + 1 } else { i };
                    let name = String::from_utf8_lossy(&text[from..end]).into_owned();
                    refs.push((from, row, name));
                }
                // `t.$primary`: the namespace is blanked so `$primary` parses as a variable.
                let ns_end = i.saturating_sub(1);
                if b == b'$' && text.get(ns_end) == Some(&b'.') {
                    let ns = text[..ns_end]
                        .iter()
                        .rev()
                        .take_while(|&&c| is_css_ident_byte(c))
                        .count();
                    namespaced.push((i, lossy(ns_end - ns, ns_end)));
                    blank(&mut out, ns_end - ns, i);
                }
                i = end;
                continue;
            }
        } else if sassy && !less && b == b'.' && i > 0 && is_css_ident_byte(text[i - 1]) {
            // `math.div(`, `t.rem(`: a module member call, not a `.class` selector.
            let end = ident_end(i + 1);
            let ns = text[..i]
                .iter()
                .rev()
                .take_while(|&&c| is_css_ident_byte(c))
                .count();
            let before = text.get((i - ns).wrapping_sub(1)).copied();
            if end > i + 1
                && text.get(end) == Some(&b'(')
                && !before.is_some_and(|c| matches!(c, b'.' | b'#' | b'%' | b'&' | b'$' | b'@'))
            {
                namespaced.push((i + 1, lossy(i - ns, i)));
                blank(&mut out, i - ns, i + 1);
            }
        }
        i += 1;
    }
    (out, refs, namespaced)
}

fn walk_css(
    node: Node<'_>,
    src: &[u8],
    parent_selectors: &[String],
    base_line: usize,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "rule_set" => {
            let mut span = node_span(node);
            shift_span(&mut span, base_line, 0);
            let mut next_parents = Vec::new();
            if let Some(selectors_node) = find_child_kind(node, "selectors") {
                let mut seen: HashSet<String> = HashSet::new();
                let mut cursor = selectors_node.walk();
                for sel_node in selectors_node.named_children(&mut cursor) {
                    if matches!(sel_node.kind(), "comment" | "single_line_comment") {
                        continue;
                    }
                    let raw_text = node_text(sel_node, src);
                    let trimmed_raw = raw_text.trim();
                    let cleaned = strip_css_comments(
                        raw_text,
                        starts_inside_line_comment(src, sel_node.start_byte()),
                    );
                    let cleaned_sel = cleaned.trim();
                    if cleaned_sel.is_empty() {
                        continue;
                    }
                    let resolved = resolve_nested_selector(cleaned_sel, parent_selectors);
                    if next_parents.is_empty() {
                        next_parents.push(resolved.clone());
                    }
                    let sig = compact_ws(&resolved);
                    let mut tokens = Vec::new();
                    if cleaned_sel != trimmed_raw
                        || (cleaned_sel.contains('&') && !parent_selectors.is_empty())
                    {
                        extract_selector_tokens(&resolved, &mut tokens);
                    } else {
                        collect_cst_selector_tokens(sel_node, src, &mut tokens);
                    }
                    for tok in tokens {
                        if seen.insert(tok.clone()) {
                            facts.symbols.push(SymbolDef {
                                name: tok,
                                owner_type: None,
                                trait_name: None,
                                kind: SymbolKind::Function,
                                params: Vec::new(),
                                return_type: None,
                                signature: sig.clone(),
                                span,
                                locals: Vec::new(),
                                decl: Default::default(),
                            });
                        }
                    }
                }
            }
            if let Some(block) = find_child_kind(node, "block") {
                let active_parents = if next_parents.is_empty() {
                    parent_selectors
                } else {
                    next_parents.as_slice()
                };
                let mut bcur = block.walk();
                for ch in block.named_children(&mut bcur) {
                    walk_css(ch, src, active_parents, base_line, facts);
                }
            }
            return;
        }
        "mixin_statement" | "function_statement" => {
            if let Some(name_node) = node.child_by_field_name("name") {
                let name = node_text(name_node, src).to_string();
                let mut span = node_span(node);
                shift_span(&mut span, base_line, 0);
                let block_start = find_child_kind(node, "block").map(|b| b.start_byte());
                facts.symbols.push(SymbolDef {
                    name,
                    owner_type: None,
                    trait_name: None,
                    kind: SymbolKind::Function,
                    params: Vec::new(),
                    return_type: None,
                    signature: compact_signature(src, node, block_start),
                    span,
                    locals: Vec::new(),
                    decl: Default::default(),
                });
            }
            if let Some(block) = find_child_kind(node, "block") {
                let mut bcur = block.walk();
                for ch in block.named_children(&mut bcur) {
                    walk_css(ch, src, parent_selectors, base_line, facts);
                }
            }
            return;
        }
        "keyframes_statement" => {
            if let Some(name_node) = find_child_kind(node, "keyframes_name") {
                let name = node_text(name_node, src).to_string();
                let mut span = node_span(node);
                shift_span(&mut span, base_line, 0);
                facts.symbols.push(SymbolDef {
                    name,
                    owner_type: None,
                    trait_name: None,
                    kind: SymbolKind::Function,
                    params: Vec::new(),
                    return_type: None,
                    signature: compact_signature(src, node, None),
                    span,
                    locals: Vec::new(),
                    decl: Default::default(),
                });
            }
            return;
        }
        "declaration" => {
            if let Some(prop_node) = find_child_kind(node, "property_name") {
                let prop = node_text(prop_node, src).trim();
                // Less `@var:` (parsed as `$var:` after masking) is named without its sigil.
                let name = prop.strip_prefix('@').unwrap_or(prop);
                if (prop.starts_with("--") || prop.starts_with(['$', '@'])) && is_css_ident(name) {
                    let mut span = node_span(node);
                    shift_span(&mut span, base_line, 0);
                    facts.symbols.push(SymbolDef {
                        name: name.to_string(),
                        owner_type: None,
                        trait_name: None,
                        kind: SymbolKind::Function,
                        params: Vec::new(),
                        return_type: None,
                        signature: compact_signature(src, node, None),
                        span,
                        locals: Vec::new(),
                        decl: Default::default(),
                    });
                }
            }
            collect_var_calls(node, src, base_line, facts);
            return;
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk_css(child, src, parent_selectors, base_line, facts);
    }
}

/// tree-sitter-scss cannot parse `an+b` arguments like `:nth-child(n + 3)` and its error recovery
/// can swallow the rest of the file. On a parse error, reparse with those arguments blanked; byte
/// offsets are unchanged, so the walk still reads names and signatures from the original source.
fn reparse_blank_nth_args(tree: &Tree, src: &[u8], lang: &Language) -> Option<Tree> {
    if !tree.root_node().has_error() {
        return None;
    }
    let mut blanked = src.to_vec();
    let mut changed = false;
    let mut from = 0;
    while let Some(rel) = src[from..].windows(5).position(|w| w == b":nth-") {
        let at = from + rel + 5;
        let open = at
            + src[at..]
                .iter()
                .take_while(|&&b| is_css_ident_byte(b))
                .count();
        from = open;
        if src.get(open) != Some(&b'(') {
            continue;
        }
        let Some(len) = src[open..].iter().position(|&b| b == b')' || b == b'\n') else {
            break;
        };
        if src[open + len] == b')' {
            blanked[open + 1..open + len].fill(b' ');
            changed = true;
        }
        from = open + len;
    }
    if !changed {
        return None;
    }
    let mut parser = Parser::new();
    parser.set_language(lang).ok()?;
    parser.parse(&blanked, None)
}

fn collect_cst_selector_tokens(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    match node.kind() {
        "class_selector" => {
            if let Some(cn) = find_child_kind(node, "class_name") {
                let name = node_text(cn, src).trim();
                if !name.is_empty() {
                    out.push(name.to_string());
                }
            }
        }
        "id_selector" => {
            if let Some(idn) = find_child_kind(node, "id_name") {
                let name = node_text(idn, src).trim();
                if !name.is_empty() {
                    out.push(name.to_string());
                }
            }
        }
        // SCSS `%name` placeholder, named without its sigil like `.class` and `#id`.
        "placeholder" => {
            if let Some(id) = find_child_kind(node, "identifier") {
                out.push(node_text(id, src).to_string());
            }
        }
        "tag_name" => {
            let tag = node_text(node, src).trim();
            if tag.contains('-') {
                out.push(tag.to_string());
            }
        }
        // `div.row[class^=col-]`: the selector before `[` still names classes, the attribute does not.
        "attribute_selector" => {
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if child.kind() == "tag_name" || child.kind().ends_with("_selector") {
                    collect_cst_selector_tokens(child, src, out);
                }
            }
            return;
        }
        _ => {}
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        collect_cst_selector_tokens(child, src, out);
    }
}

fn resolve_nested_selector(sel: &str, parent_selectors: &[String]) -> String {
    let Some(parent) = parent_selectors.first() else {
        return sel.to_string();
    };
    if sel.contains('&') {
        sel.replace('&', parent)
    } else {
        format!("{parent} {sel}")
    }
}

fn extract_selector_tokens(sel: &str, out: &mut Vec<String>) {
    let bytes = sel.as_bytes();
    let mut i = 0usize;
    let mut bracket_depth = 0i32;

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'[' {
            bracket_depth += 1;
            i += 1;
            continue;
        }
        if b == b']' {
            bracket_depth = (bracket_depth - 1).max(0);
            i += 1;
            continue;
        }
        if bracket_depth > 0 {
            i += 1;
            continue;
        }
        if b == b'.' || b == b'#' {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() && is_css_ident_byte(bytes[end]) {
                end += 1;
            }
            if end > start {
                out.push(sel[start..end].to_string());
            }
            i = end;
            continue;
        }
        if b == b':' {
            i += 1;
            while i < bytes.len() && is_css_ident_byte(bytes[i]) {
                i += 1;
            }
            continue;
        }
        if b.is_ascii_alphabetic() {
            let prev_ok = i == 0 || !is_css_ident_byte(bytes[i - 1]);
            let start = i;
            while i < bytes.len() && is_css_ident_byte(bytes[i]) {
                i += 1;
            }
            if prev_ok {
                let tok = &sel[start..i];
                if tok.contains('-') {
                    out.push(tok.to_string());
                }
            }
            continue;
        }
        i += 1;
    }
}

/// `var(--x)` reads a custom property; any other call (`rem(8px)`, `t.rem(8px)` with the
/// namespace masked) is a use of the SCSS `@function` of that name.
fn collect_var_calls(node: Node<'_>, src: &[u8], base_line: usize, facts: &mut FileFacts) {
    if node.kind() == "call_expression"
        && let Some(fn_node) = find_child_kind(node, "function_name")
    {
        let name = node_text(fn_node, src);
        let arg = find_child_kind(node, "arguments").and_then(|a| a.named_child(0));
        let target = if name.eq_ignore_ascii_case("var") {
            arg.filter(|a| {
                let t = node_text(*a, src).trim();
                t.starts_with("--") && is_css_ident(t)
            })
        } else {
            is_css_ident(name).then_some(fn_node)
        };
        if let Some(t) = target {
            let line = base_line + t.start_position().row + 1;
            let name = node_text(t, src).trim();
            facts
                .calls
                .push(bare_call(name, None, line, t.start_byte()));
        }
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        collect_var_calls(child, src, base_line, facts);
    }
}

fn is_css_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'-' || b == b'_'
}

fn is_css_ident(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'$'))
        && s.bytes().any(|b| b.is_ascii_alphabetic())
}

fn starts_inside_line_comment(src: &[u8], byte_offset: usize) -> bool {
    let end = byte_offset.min(src.len());
    let line_start = src[..end]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |p| p + 1);
    let line = &src[line_start..end];
    let mut quote: Option<u8> = None;
    let mut i = 0usize;
    while i < line.len() {
        let b = line[i];
        if let Some(q) = quote {
            if b == b'\\' && i + 1 < line.len() {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        if b == b'"' || b == b'\'' {
            quote = Some(b);
            i += 1;
            continue;
        }
        if line.get(i..i + 2) == Some(b"//") {
            return true;
        }
        i += 1;
    }
    false
}

fn strip_css_comments(raw: &str, starts_in_line_comment: bool) -> String {
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    if starts_in_line_comment {
        let Some(nl) = bytes.iter().position(|&b| b == b'\n') else {
            return String::new();
        };
        i = nl + 1;
    }

    let mut out = String::with_capacity(raw.len().saturating_sub(i));
    let mut seg_start = i;
    let mut quote: Option<u8> = None;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        if b == b'"' || b == b'\'' {
            quote = Some(b);
            i += 1;
            continue;
        }
        if bytes.get(i..i + 2) == Some(b"//") {
            out.push_str(&raw[seg_start..i]);
            out.push(' ');
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            seg_start = i;
            continue;
        }
        if bytes.get(i..i + 2) == Some(b"/*") {
            out.push_str(&raw[seg_start..i]);
            out.push(' ');
            i += 2;
            while i + 1 < bytes.len() && &bytes[i..i + 2] != b"*/" {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            seg_start = i;
            continue;
        }
        i += 1;
    }
    out.push_str(&raw[seg_start..]);
    out
}

fn compact_ws(raw: &str) -> String {
    let collapsed: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.len() > 140 {
        let mut s: String = collapsed.chars().take(137).collect();
        s.push_str("...");
        s
    } else {
        collapsed
    }
}
