//! Configuration formats (YAML, JSON, XML, TOML, `.properties`): every key is a definition whose
//! owner is the path above it (`server.port` is `port` owned by `server`), and a reference to a
//! class, bean or another key is a use. Meant for `@Value("${server.port}")` and mapper XML, not
//! for resolving types.

use std::path::Path;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{CallSite, FileFacts, LangId, ReceiverExpr, Span, SymbolDef, SymbolKind};
use crate::lang::embedded_sql::mapper_sql;
use crate::lang::{LanguageLayer, node_text};

/// Lockfiles and generated dumps are not worth parsing: a key lookup never needs them.
pub const MAX_CONFIG_BYTES: usize = 400_000;

pub struct YamlLayer;
pub struct JsonLayer;
pub struct XmlLayer;
pub struct TomlLayer;
pub struct PropertiesLayer;

macro_rules! layer {
    ($ty:ident, $id:ident, $exts:expr, $lang:expr, $walk:ident) => {
        impl LanguageLayer for $ty {
            fn id(&self) -> LangId {
                LangId::$id
            }
            fn extensions(&self) -> &'static [&'static str] {
                $exts
            }
            fn ts_language(&self, _ext: &str) -> Option<Language> {
                Some($lang.into())
            }
            fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
                let mut facts = FileFacts::empty(path, LangId::$id);
                if source.len() <= MAX_CONFIG_BYTES {
                    $walk(tree.root_node(), source, &mut Vec::new(), &mut facts);
                    note_placeholders(source, &mut facts);
                }
                facts
            }
        }
    };
}

layer!(
    YamlLayer,
    Yaml,
    &["yaml", "yml"],
    tree_sitter_yaml::LANGUAGE,
    walk_yaml
);
layer!(
    JsonLayer,
    Json,
    &["json", "jsonc"],
    tree_sitter_json::LANGUAGE,
    walk_json
);
layer!(
    XmlLayer,
    Xml,
    &["xml"],
    tree_sitter_xml::LANGUAGE_XML,
    walk_xml
);
layer!(
    TomlLayer,
    Toml,
    &["toml"],
    tree_sitter_toml_ng::LANGUAGE,
    walk_toml
);
layer!(
    PropertiesLayer,
    Properties,
    &["properties"],
    tree_sitter_properties::LANGUAGE,
    walk_properties
);

/// `${server.port}` and `${server.port:8080}` inside any value read the key `server.port`.
fn note_placeholders(source: &[u8], facts: &mut FileFacts) {
    let mut line = 1;
    let mut i = 0;
    while i < source.len() {
        match source[i] {
            b'\n' => line += 1,
            b'$' if source.get(i + 1) == Some(&b'{') => {
                let rest = &source[i + 2..];
                if let Some(end) = rest.iter().position(|&b| matches!(b, b'}' | b'\n')) {
                    let inner = String::from_utf8_lossy(&rest[..end]);
                    // `${key:default}`; the default may itself be `${...}`.
                    let key = inner.split(':').next().unwrap_or("").trim();
                    if !key.is_empty()
                        && key
                            .chars()
                            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '-'))
                    {
                        facts.calls.push(CallSite {
                            type_args: Vec::new(),
                            ref_args: 0,
                            callee_name: key.to_string(),
                            receiver: None,
                            args: Vec::new(),
                            enclosing_symbol: None,
                            enclosing_type: None,
                            line,
                            byte_offset: i,
                        });
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
}

/// `port` under `["server"]`: a variable owned by the path above it.
fn add_key(facts: &mut FileFacts, path: &[String], key: &str, node: Node<'_>, src: &[u8]) {
    if key.is_empty() {
        return;
    }
    let text: String = node_text(node, src)
        .lines()
        .next()
        .unwrap_or("")
        .trim()
        .chars()
        .take(100)
        .collect();
    facts.symbols.push(SymbolDef {
        name: key.to_string(),
        owner_type: (!path.is_empty()).then(|| path.join(".")),
        trait_name: None,
        kind: SymbolKind::Variable,
        params: Vec::new(),
        return_type: None,
        signature: text,
        span: line_span(node),
        locals: Vec::new(),
        decl: Default::default(),
    });
}

/// A key is one line even when its value spans many (a nested mapping).
fn line_span(node: Node<'_>) -> Span {
    let row = node.start_position().row + 1;
    Span {
        start_line: row,
        end_line: row,
        start_byte: node.start_byte(),
        end_byte: node.end_byte(),
    }
}

fn add_use(facts: &mut FileFacts, name: &str, at: Node<'_>) {
    if name.is_empty() {
        return;
    }
    facts.calls.push(CallSite {
        type_args: Vec::new(),
        ref_args: 0,
        callee_name: name.to_string(),
        receiver: None,
        args: Vec::new(),
        enclosing_symbol: None,
        enclosing_type: None,
        line: at.start_position().row + 1,
        byte_offset: at.start_byte(),
    });
}

fn unquote(s: &str) -> &str {
    s.trim().trim_matches(['"', '\''])
}

// --- YAML -------------------------------------------------------------------------------

/// Keys whose values name other keys or jobs (`needs: [build]`, `extends: .base`, Compose
/// `depends_on`).
const YAML_REFERENCE_KEYS: &[&str] = &["needs", "extends", "dependencies", "depends_on"];

fn walk_yaml(node: Node<'_>, src: &[u8], path: &mut Vec<String>, facts: &mut FileFacts) {
    match node.kind() {
        // `{alpha: 1, beta: {gamma: 2}}` pairs are keys like the block ones.
        "block_mapping_pair" | "flow_pair" => {
            let key = node
                .child_by_field_name("key")
                .map(|k| unquote(node_text(k, src)).to_string())
                .unwrap_or_default();
            add_key(facts, path, &key, node, src);
            if let Some(value) = node.child_by_field_name("value") {
                if YAML_REFERENCE_KEYS.contains(&key.as_str()) {
                    yaml_reference_values(value, src, facts);
                }
                path.push(key);
                walk_yaml(value, src, path, facts);
                path.pop();
            }
            return;
        }
        // `&base` names the node it sits on; `*base` uses it.
        "anchor_name" => add_key(facts, &[], node_text(node, src).trim(), node, src),
        "alias_name" => add_use(facts, node_text(node, src).trim(), node),
        _ => {}
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk_yaml(child, src, path, facts);
    }
}

fn yaml_reference_values(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    if node.kind() == "string_scalar" || node.kind() == "double_quote_scalar" {
        add_use(facts, unquote(node_text(node, src)), node);
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        // `needs: [{ job: build }]`: the job is the value of `job`.
        yaml_reference_values(child, src, facts);
    }
}

// --- JSON -------------------------------------------------------------------------------

fn walk_json(node: Node<'_>, src: &[u8], path: &mut Vec<String>, facts: &mut FileFacts) {
    if node.kind() == "pair" {
        let key = node
            .child_by_field_name("key")
            .map(|k| unquote(node_text(k, src)).to_string())
            .unwrap_or_default();
        add_key(facts, path, &key, node, src);
        if let Some(value) = node.child_by_field_name("value") {
            path.push(key);
            walk_json(value, src, path, facts);
            path.pop();
        }
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk_json(child, src, path, facts);
    }
}

// --- TOML -------------------------------------------------------------------------------

fn walk_toml(node: Node<'_>, src: &[u8], _path: &mut Vec<String>, facts: &mut FileFacts) {
    let mut table: Vec<String> = Vec::new();
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        match child.kind() {
            "table" | "table_array_element" => {
                table = toml_key_parts(child.named_child(0), src);
                let mut inner = child.walk();
                for pair in child
                    .named_children(&mut inner)
                    .filter(|c| c.kind() == "pair")
                {
                    toml_pair(pair, src, &table, facts);
                }
            }
            "pair" => toml_pair(child, src, &table, facts),
            _ => {}
        }
    }
}

fn toml_key_parts(key: Option<Node<'_>>, src: &[u8]) -> Vec<String> {
    let Some(key) = key else {
        return Vec::new();
    };
    // `a."b.c".d` nests dotted keys; a quoted part keeps its own dots.
    if key.kind() == "dotted_key" {
        let mut cursor = key.walk();
        return key
            .named_children(&mut cursor)
            .flat_map(|k| toml_key_parts(Some(k), src))
            .collect();
    }
    let part = unquote(node_text(key, src)).to_string();
    if part.is_empty() {
        Vec::new()
    } else {
        vec![part]
    }
}

fn toml_pair(pair: Node<'_>, src: &[u8], table: &[String], facts: &mut FileFacts) {
    let mut parts = table.to_vec();
    parts.extend(toml_key_parts(pair.named_child(0), src));
    let Some(key) = parts.last().cloned() else {
        return;
    };
    add_key(facts, &parts[..parts.len() - 1], &key, pair, src);
    // `inline = { k = 1, n = { z = 2 } }`
    if let Some(inline) = pair.named_child(1).filter(|v| v.kind() == "inline_table") {
        let mut cursor = inline.walk();
        for inner in inline
            .named_children(&mut cursor)
            .filter(|c| c.kind() == "pair")
        {
            toml_pair(inner, src, &parts, facts);
        }
    }
}

// --- .properties ------------------------------------------------------------------------

fn walk_properties(node: Node<'_>, src: &[u8], _path: &mut Vec<String>, facts: &mut FileFacts) {
    let mut cursor = node.walk();
    for prop in node
        .named_children(&mut cursor)
        .filter(|c| c.kind() == "property")
    {
        let Some(key) = prop
            .named_child(0)
            .map(|k| node_text(k, src).trim().to_string())
        else {
            continue;
        };
        let mut parts: Vec<String> = key.split('.').map(str::to_string).collect();
        if let Some(last) = parts.pop() {
            add_key(facts, &parts, &last, prop, src);
        }
    }
}

// --- XML --------------------------------------------------------------------------------

/// Attributes that name a definition (`<select id="byId">`, `<bean name="x">`).
const XML_NAME_ATTRS: &[&str] = &["id", "name", "namespace"];
/// Attributes whose value is a class or another definition (`class="a.b.Foo"`, `ref="bean"`).
const XML_REFERENCE_ATTRS: &[&str] = &[
    "class",
    "ref",
    "parent",
    "type",
    "resultType",
    "parameterType",
    "resultMap",
    "ofType",
    "javaType",
    "factory-bean",
];
/// The MyBatis elements that hold SQL.
const MAPPER_SQL_TAGS: &[&str] = &["select", "insert", "update", "delete", "sql"];

fn walk_xml(node: Node<'_>, src: &[u8], path: &mut Vec<String>, facts: &mut FileFacts) {
    walk_xml_in(node, src, path, InMapper::default(), facts);
}

/// The properties an expression at `(byte, line)` reads (`tenantCode != null and row.id > 0`), as
/// uses of the members of `class`, in the element `id`; of an unknown one behind a `.` or where
/// the class is not written.
fn property_uses(
    text: &str,
    (from, line): (usize, usize),
    (class, id): (Option<&str>, Option<usize>),
    facts: &mut FileFacts,
) {
    let mut quote = None;
    let mut start = None;
    for (i, c) in text.char_indices().chain([(text.len(), ' ')]) {
        if quote.is_none() && (c.is_alphanumeric() || c == '_') {
            start = start.or(Some(i));
            continue;
        }
        if let Some(s) = start.take() {
            let after = text[..s].chars().next_back();
            let method = c == '(';
            if !method && !text[s..].starts_with(char::is_numeric) && after != Some('@') {
                let class = class.filter(|_| after != Some('.'));
                facts.method_refs.push(CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: text[s..i].to_string(),
                    receiver: class.map(|c| ReceiverExpr::Cast(c.to_string())),
                    args: Vec::new(),
                    enclosing_symbol: id,
                    enclosing_type: None,
                    line: line + text[..s].matches('\n').count(),
                    byte_offset: from + s,
                });
            }
        }
        match quote {
            Some(q) if q == c => quote = None,
            None if matches!(c, '\'' | '"') => quote = Some(c),
            _ => {}
        }
    }
}

/// What a MyBatis mapper file says around an element.
#[derive(Clone, Copy, Default)]
struct InMapper<'a> {
    /// The simple name of the enclosing `<mapper namespace="a.b.UserMapper">`, which owns the
    /// ids inside it (`UserMapper.selectById`).
    namespace: Option<&'a str>,
    /// Whose properties the element names: the class of the innermost `<resultMap type>`,
    /// `<association javaType>`, `<collection ofType>` or statement's `parameterType`.
    class: Option<&'a str>,
    /// The symbol of the innermost element with an `id`.
    id: Option<usize>,
}

fn walk_xml_in(
    node: Node<'_>,
    src: &[u8],
    path: &mut Vec<String>,
    mapper: InMapper<'_>,
    facts: &mut FileFacts,
) {
    if node.kind() != "element" {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            walk_xml_in(child, src, path, mapper, facts);
        }
        return;
    }
    let Some(start) = node
        .named_children(&mut node.walk())
        .find(|c| matches!(c.kind(), "STag" | "EmptyElemTag"))
    else {
        return;
    };
    let tag = start
        .named_child(0)
        .map(|n| node_text(n, src).to_string())
        .unwrap_or_default();
    let mut attrs: Vec<(String, String, Node<'_>)> = Vec::new();
    for a in start
        .named_children(&mut start.walk())
        .filter(|c| c.kind() == "Attribute")
    {
        let (Some(name), Some(value)) = (a.named_child(0), a.named_child(1)) else {
            continue;
        };
        attrs.push((
            node_text(name, src).to_string(),
            unquote(node_text(value, src)).to_string(),
            a,
        ));
    }
    // Leaf text (`<artifactId>foo</artifactId>`, `<port>8080</port>`) is a key with that tag.
    let leaf = node.named_children(&mut node.walk()).all(|c| {
        matches!(c.kind(), "STag" | "ETag" | "EmptyElemTag")
            || (c.kind() == "content"
                && c.named_children(&mut c.walk())
                    .all(|x| x.kind() == "CharData"))
    });
    if leaf && attrs.is_empty() {
        add_key(facts, path, &tag, node, src);
    } else if !leaf {
        // `<dependencies>`, `<properties>`: the structure an outline shows.
        add_key(facts, path, &tag, start, src);
    }
    let own_namespace = attrs
        .iter()
        .find(|(n, _, _)| n == "namespace")
        .map(|(_, v, _)| v.rsplit('.').next().unwrap_or(v).to_string());
    let namespace = own_namespace.as_deref().or(mapper.namespace);
    let (first_key, first_use) = (facts.symbols.len(), facts.calls.len());
    let mut class = mapper.class.map(str::to_string);
    let mut id = mapper.id;
    for (name, value, at) in &attrs {
        if XML_NAME_ATTRS.contains(&name.as_str()) {
            let owner = match (name.as_str(), namespace) {
                ("id", Some(ns)) => ns.to_string(),
                _ => tag.clone(),
            };
            // The whole start tag shows what the id is for (`<select id=".." resultType="..">`).
            add_key(facts, std::slice::from_ref(&owner), value, start, src);
        }
        if XML_REFERENCE_ATTRS.contains(&name.as_str()) {
            // `com.x.UserMapper` is used as `UserMapper`.
            add_use(facts, value.rsplit('.').next().unwrap_or(value), *at);
        }
    }
    if namespace.is_some() {
        if attrs.iter().any(|(n, _, _)| n == "id" || n == "namespace") {
            id = Some(first_key);
        }
        for u in &mut facts.calls[first_use..] {
            u.enclosing_symbol = id;
        }
        let typed = match tag.as_str() {
            "resultMap" => Some("type"),
            "association" => Some("javaType"),
            "collection" => Some("ofType"),
            "select" | "insert" | "update" | "delete" => Some("parameterType"),
            _ => None,
        };
        if let Some(typed) = typed {
            class = (attrs.iter().find(|(n, _, _)| n == typed))
                .map(|(_, v, _)| v.rsplit('.').next().unwrap_or(v).to_string());
        }
        for (name, value, at) in &attrs {
            // `<association property="x">` names a property of the class around it.
            let of = match name.as_str() {
                "property" => mapper.class,
                "keyProperty" | "test" | "collection" => class.as_deref(),
                _ => continue,
            };
            let v = at.named_child(1).unwrap_or(*at);
            let place = (v.start_byte() + 1, v.start_position().row + 1);
            property_uses(value, place, (of, id), facts);
        }
        if MAPPER_SQL_TAGS.contains(&tag.as_str()) {
            mapper_sql(src, node, id, facts);
            // `#{tenantCode,jdbcType=VARCHAR}`, `${row.id}`.
            let (mut from, mut line) = (node.start_byte(), node.start_position().row + 1);
            for part in node_text(node, src).split_inclusive(['#', '$']) {
                if let Some((inner, _)) = part
                    .strip_prefix('{')
                    .and_then(|p| p.split_once([',', '}']))
                {
                    property_uses(inner, (from + 1, line), (class.as_deref(), id), facts);
                }
                from += part.len();
                line += part.matches('\n').count();
            }
        }
    }
    let inside = InMapper {
        namespace,
        class: class.as_deref(),
        id,
    };
    path.push(tag);
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk_xml_in(child, src, path, inside, facts);
    }
    path.pop();
}
