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
pub mod sql;
pub mod ts_js;
pub mod vb;
pub mod web;

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use tree_sitter::{Language, Node, Tree};

use crate::ir::{FileFacts, LangId, Span, TypeRef, normalize_type_name};
use crate::search::MAX_FILE_BYTES;

pub trait LanguageLayer: Send + Sync {
    fn id(&self) -> LangId;
    fn extensions(&self) -> &'static [&'static str];
    fn ts_language(&self, _ext: &str) -> Option<Language> {
        None
    }
    fn extract(&self, path: &Path, _source: &[u8], _tree: &Tree) -> FileFacts {
        FileFacts::empty(path, self.id())
    }
    fn extract_source(&self, path: &Path, _source: &[u8]) -> FileFacts {
        FileFacts::empty(path, self.id())
    }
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
static HTML_LAYER: web::HtmlLayer = web::HtmlLayer;
static CSS_LAYER: web::CssLayer = web::CssLayer;
static SQL_LAYER: sql::SqlLayer = sql::SqlLayer;

static ALL_LANGUAGES: [&dyn LanguageLayer; 23] = [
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
    &HTML_LAYER,
    &CSS_LAYER,
    &SQL_LAYER,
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
    if let Some(lang) = layer.ts_language(ext) {
        let mut parser = tree_sitter::Parser::new();
        parser.set_language(&lang).ok()?;
        let tree = parser.parse(source, None)?;
        Some(layer.extract(path, source, &tree))
    } else {
        Some(layer.extract_source(path, source))
    }
}

/// Reads and parses a batch of files in parallel using `std::thread::scope`,
/// reusing one `tree_sitter::Parser` per worker thread with lock-free work stealing.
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

    let n_threads = crate::search::worker_threads().min(paths.len());
    let next = AtomicUsize::new(0);

    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            handles.push(scope.spawn(|| {
                let mut parser = tree_sitter::Parser::new();
                let mut cur_lang: Option<(&'static str, LangId)> = None;
                let mut out = Vec::new();
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = paths.get(idx) else {
                        break;
                    };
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
    let meta = fs::metadata(path).ok()?;
    if meta.len() > MAX_FILE_BYTES {
        return None;
    }
    let mut bytes = fs::read(path).ok()?;
    if bytes.contains(&0) {
        return None;
    }
    if bytes.starts_with(b"\xEF\xBB\xBF") {
        bytes.drain(..3);
    }
    match String::from_utf8(bytes) {
        Ok(s) => Some(s),
        Err(err) => {
            let raw = err.into_bytes();
            let mut out = String::with_capacity(raw.len());
            for b in raw {
                if b < 0x80 {
                    out.push(b as char);
                } else {
                    out.push(CP1250_HIGH[(b - 0x80) as usize]);
                }
            }
            Some(out)
        }
    }
}

fn parse_one_reusing(
    path: &Path,
    parser: &mut tree_sitter::Parser,
    cur_lang: &mut Option<(&'static str, LangId)>,
) -> Option<(PathBuf, String, FileFacts)> {
    let layer = for_path(path)?;
    let content = read_source_utf8_or_cp1250(path)?;
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    let id = layer.id();
    let facts = if let Some(ts_lang) = layer.ts_language(ext) {
        let needs_set = !matches!(cur_lang, Some((prev_ext, prev_id)) if *prev_id == id && prev_ext.eq_ignore_ascii_case(ext));
        if needs_set {
            parser.set_language(&ts_lang).ok()?;
            let static_ext = layer
                .extensions()
                .iter()
                .copied()
                .find(|e| e.eq_ignore_ascii_case(ext))
                .unwrap_or("");
            *cur_lang = Some((static_ext, id));
        }
        let tree = parser.parse(content.as_bytes(), None)?;
        layer.extract(path, content.as_bytes(), &tree)
    } else {
        layer.extract_source(path, content.as_bytes())
    };
    Some((path.to_path_buf(), content, facts))
}

// --- Shared CST helpers ---

pub fn node_text<'a>(node: Node<'_>, src: &'a [u8]) -> &'a str {
    node.utf8_text(src).unwrap_or("")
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
