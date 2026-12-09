pub mod c_cpp;
pub mod csharp;
pub mod extra;
pub mod go;
pub mod java;
pub mod kotlin;
pub mod pascal;
pub mod php;
pub mod python;
pub mod rust;
pub mod scala;
pub mod ts_js;
pub mod vb;

use std::fs;
use std::path::{Path, PathBuf};

use tree_sitter::{Language, Node, Tree};

use crate::ir::{FileFacts, LangId, Span};
use crate::search::MAX_FILE_BYTES;

pub trait LanguageLayer: Send + Sync {
    fn id(&self) -> LangId;
    fn extensions(&self) -> &'static [&'static str];
    fn ts_language(&self, ext: &str) -> Language;
    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts;
}

static JAVA_LAYER: java::JavaLayer = java::JavaLayer;
static TS_LAYER: ts_js::TypeScriptLayer = ts_js::TypeScriptLayer;
static JS_LAYER: ts_js::JavaScriptLayer = ts_js::JavaScriptLayer;
static CSHARP_LAYER: csharp::CSharpLayer = csharp::CSharpLayer;
static RUST_LAYER: rust::RustLayer = rust::RustLayer;
static GO_LAYER: go::GoLayer = go::GoLayer;
static C_LAYER: c_cpp::CLayer = c_cpp::CLayer;
static CPP_LAYER: c_cpp::CppLayer = c_cpp::CppLayer;
static PYTHON_LAYER: python::PythonLayer = python::PythonLayer;
static PHP_LAYER: php::PhpLayer = php::PhpLayer;
static KOTLIN_LAYER: kotlin::KotlinLayer = kotlin::KotlinLayer;
static SCALA_LAYER: scala::ScalaLayer = scala::ScalaLayer;
static PASCAL_LAYER: pascal::PascalLayer = pascal::PascalLayer;
static VB_LAYER: vb::VisualBasicLayer = vb::VisualBasicLayer;
static RUBY_LAYER: extra::RubyLayer = extra::RubyLayer;
static SWIFT_LAYER: extra::SwiftLayer = extra::SwiftLayer;
static DART_LAYER: extra::DartLayer = extra::DartLayer;
static LUA_LAYER: extra::LuaLayer = extra::LuaLayer;
static ELIXIR_LAYER: extra::ElixirLayer = extra::ElixirLayer;
static ZIG_LAYER: extra::ZigLayer = extra::ZigLayer;

static ALL_LANGUAGES: [&dyn LanguageLayer; 20] = [
    &JAVA_LAYER,
    &TS_LAYER,
    &JS_LAYER,
    &CSHARP_LAYER,
    &RUST_LAYER,
    &GO_LAYER,
    &C_LAYER,
    &CPP_LAYER,
    &PYTHON_LAYER,
    &PHP_LAYER,
    &KOTLIN_LAYER,
    &SCALA_LAYER,
    &PASCAL_LAYER,
    &VB_LAYER,
    &RUBY_LAYER,
    &SWIFT_LAYER,
    &DART_LAYER,
    &LUA_LAYER,
    &ELIXIR_LAYER,
    &ZIG_LAYER,
];

pub fn all_languages() -> &'static [&'static dyn LanguageLayer] {
    &ALL_LANGUAGES
}

pub fn for_path(path: &Path) -> Option<&'static dyn LanguageLayer> {
    let ext = path.extension()?.to_str()?;
    all_languages().iter().copied().find(|layer| {
        layer
            .extensions()
            .iter()
            .any(|e| e.eq_ignore_ascii_case(ext))
    })
}

pub fn all_extensions() -> Vec<&'static str> {
    all_languages()
        .iter()
        .flat_map(|layer| layer.extensions().iter().copied())
        .collect()
}

pub fn parse_file(path: &Path, source: &[u8]) -> Option<FileFacts> {
    let layer = for_path(path)?;
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    let mut parser = tree_sitter::Parser::new();
    parser.set_language(&layer.ts_language(ext)).ok()?;
    let tree = parser.parse(source, None)?;
    Some(layer.extract(path, source, &tree))
}

/// Reads and parses a batch of files in parallel using `std::thread::scope`,
/// reusing one `tree_sitter::Parser` per worker thread.
pub fn parse_files_parallel(paths: &[PathBuf]) -> Vec<(PathBuf, String, FileFacts)> {
    if paths.is_empty() {
        return Vec::new();
    }
    if paths.len() <= 2 {
        let mut parser = tree_sitter::Parser::new();
        let mut cur_lang: Option<(&'static str, LangId)> = None;
        return paths
            .iter()
            .filter_map(|p| parse_one_reusing(p, &mut parser, &mut cur_lang))
            .collect();
    }

    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(paths.len());
    let chunk_size = paths.len().div_ceil(n_threads);

    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n_threads);
        for chunk in paths.chunks(chunk_size) {
            handles.push(scope.spawn(move || {
                let mut parser = tree_sitter::Parser::new();
                let mut cur_lang: Option<(&'static str, LangId)> = None;
                let mut out = Vec::with_capacity(chunk.len());
                for path in chunk {
                    if let Some(item) = parse_one_reusing(path, &mut parser, &mut cur_lang) {
                        out.push(item);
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

fn parse_one_reusing(
    path: &Path,
    parser: &mut tree_sitter::Parser,
    cur_lang: &mut Option<(&'static str, LangId)>,
) -> Option<(PathBuf, String, FileFacts)> {
    let layer = for_path(path)?;
    let meta = fs::metadata(path).ok()?;
    if meta.len() > MAX_FILE_BYTES {
        return None;
    }
    let content = fs::read_to_string(path).ok()?;
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    let id = layer.id();
    let needs_set = !matches!(cur_lang, Some((prev_ext, prev_id)) if *prev_id == id && prev_ext.eq_ignore_ascii_case(ext));
    if needs_set {
        parser.set_language(&layer.ts_language(ext)).ok()?;
        let static_ext = layer
            .extensions()
            .iter()
            .copied()
            .find(|e| e.eq_ignore_ascii_case(ext))
            .unwrap_or("");
        *cur_lang = Some((static_ext, id));
    }
    let tree = parser.parse(content.as_bytes(), None)?;
    let facts = layer.extract(path, content.as_bytes(), &tree);
    Some((path.to_path_buf(), content, facts))
}

// --- Shared CST helpers ---

pub fn node_text<'a>(node: Node<'_>, src: &'a [u8]) -> &'a str {
    node.utf8_text(src).unwrap_or("")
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

pub fn line_snippet(src: &[u8], line_1based: usize) -> String {
    let text = std::str::from_utf8(src).unwrap_or("");
    text.lines()
        .nth(line_1based.saturating_sub(1))
        .unwrap_or("")
        .trim()
        .chars()
        .take(160)
        .collect()
}

pub fn compact_signature(src: &[u8], node: Node<'_>, body_start_byte: Option<usize>) -> String {
    let start = node.start_byte();
    let end = body_start_byte
        .filter(|&b| b > start && b <= node.end_byte())
        .unwrap_or_else(|| node.end_byte());
    let raw = std::str::from_utf8(src.get(start..end).unwrap_or(b"")).unwrap_or("");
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
            | "function_item"
            | "method_definition"
            | "arrow_function"
            | "for_statement"
            | "if_statement" => return node_span(p),
            _ => cur = p.parent(),
        }
    }
    node_span(node)
}

pub fn named_child_count(node: Option<Node<'_>>) -> usize {
    let Some(n) = node else { return 0 };
    let mut cursor = n.walk();
    n.named_children(&mut cursor).count()
}
