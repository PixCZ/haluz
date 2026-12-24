use std::path::Path;

use tree_sitter::{Language, Node, Parser, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, LangId, ParamDef, ReceiverExpr, Span, SymbolDef,
    SymbolKind, TypeDef, TypeKind, TypeRef,
};
use crate::lang::sql_scan::Scan;
use crate::lang::{LanguageLayer, compact_signature, node_span, node_text};

pub struct SqlLayer;

impl LanguageLayer for SqlLayer {
    fn id(&self) -> LangId {
        LangId::Sql
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["sql", "tsql", "psql", "ddl", "dml"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_sequel_tsql::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::Sql);
        if tree.root_node().has_error()
            && let Ok(text) = std::str::from_utf8(source)
            && has_go_batch_separator(text)
        {
            extract_go_batches(path, text, &mut facts);
        } else {
            walk(tree.root_node(), source, None, None, &mut facts);
        }
        Scan::new(source).complete(&mut facts);
        facts
    }
}

/// Calls (tables, views, routines referenced) of SQL embedded in a host-language string, with
/// lines and bytes relative to `sql`. `None` for text that does not parse cleanly (prose such as
/// "Select a template (or create one) from Project", T-SQL the grammar lacks).
pub(super) fn embedded_calls(sql: &[u8]) -> Option<Vec<CallSite>> {
    let mut parser = Parser::new();
    let lang: Language = tree_sitter_sequel_tsql::LANGUAGE.into();
    parser.set_language(&lang).ok()?;
    let tree = parser.parse(sql, None)?;
    if tree.root_node().has_error() {
        return None;
    }
    let mut sub = FileFacts::empty(Path::new(""), LangId::Sql);
    walk(tree.root_node(), sql, None, None, &mut sub);
    Some(sub.calls)
}

fn has_go_batch_separator(text: &str) -> bool {
    text.lines().any(|l| is_go_line(l.as_bytes()))
}

/// T-SQL's batch separator: `GO`, `GO 5`, `GO -- done`. Not `GO;`, which its tools refuse.
pub(super) fn is_go_line(line: &[u8]) -> bool {
    let line = line.trim_ascii();
    let Some((word, rest)) = line.split_at_checked(2) else {
        return false;
    };
    let count = rest.trim_ascii_start();
    let digits = count.iter().take_while(|b| b.is_ascii_digit()).count();
    let tail = count[digits..].trim_ascii_start();
    word.eq_ignore_ascii_case(b"GO")
        && (digits == 0 || count.len() < rest.len())
        && (tail.is_empty()
            || tail.starts_with(b"--")
            || tail.starts_with(b"/*") && tail.ends_with(b"*/"))
}

fn extract_go_batches(path: &Path, text: &str, facts: &mut FileFacts) {
    let mut parser = Parser::new();
    let lang: Language = tree_sitter_sequel_tsql::LANGUAGE.into();
    if parser.set_language(&lang).is_err() {
        return;
    }

    let mut offset = 0usize;
    let mut batch_start = 0usize;
    let mut batch_start_line = 0usize;

    for (line_no, line) in text.split_inclusive('\n').enumerate() {
        if is_go_line(line.as_bytes()) {
            parse_sql_batch(
                path,
                &text[batch_start..offset],
                batch_start_line,
                batch_start,
                &mut parser,
                facts,
            );
            batch_start = offset + line.len();
            batch_start_line = line_no + 1;
        }
        offset += line.len();
    }

    if batch_start < text.len() {
        parse_sql_batch(
            path,
            &text[batch_start..],
            batch_start_line,
            batch_start,
            &mut parser,
            facts,
        );
    }
}

fn parse_sql_batch(
    path: &Path,
    batch: &str,
    base_line: usize,
    base_byte: usize,
    parser: &mut Parser,
    facts: &mut FileFacts,
) {
    if batch.trim().is_empty() {
        return;
    }
    let Some(tree) = parser.parse(batch.as_bytes(), None) else {
        return;
    };
    let mut sub = FileFacts::empty(path, LangId::Sql);
    walk(tree.root_node(), batch.as_bytes(), None, None, &mut sub);
    let sym_offset = facts.symbols.len();

    for td in &mut sub.types {
        shift_span(&mut td.span, base_line, base_byte);
        for f in &mut td.fields {
            shift_span(&mut f.span, base_line, base_byte);
        }
    }
    facts.types.extend(sub.types);

    for sym in &mut sub.symbols {
        shift_span(&mut sym.span, base_line, base_byte);
    }
    facts.symbols.extend(sub.symbols);

    for call in &mut sub.calls {
        call.line += base_line;
        call.byte_offset += base_byte;
        if let Some(idx) = &mut call.enclosing_symbol {
            *idx += sym_offset;
        }
    }
    facts.calls.extend(sub.calls);
}

fn shift_span(span: &mut Span, base_line: usize, base_byte: usize) {
    span.start_line += base_line;
    span.end_line += base_line;
    span.start_byte += base_byte;
    span.end_byte += base_byte;
}

pub(super) fn unquote_ident(raw: &str) -> String {
    let t = raw.trim();
    if t.len() >= 2
        && ((t.starts_with('[') && t.ends_with(']'))
            || (t.starts_with('"') && t.ends_with('"'))
            || (t.starts_with('`') && t.ends_with('`')))
    {
        t[1..t.len() - 1].trim().to_string()
    } else {
        t.to_string()
    }
}

/// Extracts `(schema_opt, object_name)` from a `object_reference` or identifier node.
fn sql_obj_parts(node: Node<'_>, src: &[u8]) -> (Option<String>, String) {
    if node.kind() == "object_reference" {
        let schema = node
            .child_by_field_name("schema")
            .map(|s| unquote_ident(node_text(s, src)))
            .filter(|s| !s.is_empty());
        if let Some(n) = node.child_by_field_name("name") {
            let name = unquote_ident(node_text(n, src));
            return (schema, name);
        }
    }
    let raw = node_text(node, src).trim();
    if let Some((left, right)) = raw.rsplit_once('.') {
        (Some(unquote_ident(left)), unquote_ident(right))
    } else {
        (None, unquote_ident(raw))
    }
}

fn walk(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "create_table" => {
            extract_create_table(node, src, facts);
            return;
        }
        "create_view" | "create_materialized_view" => {
            extract_create_view(node, src, facts);
            return;
        }
        "alter_table" => {
            extract_alter_table(node, src, facts);
            return;
        }
        "create_type" => {
            if let Some(obj) = find_first_kind(node, "object_reference") {
                let (schema, name) = sql_obj_parts(obj, src);
                if !name.is_empty() {
                    let mut fields = Vec::new();
                    if let Some(cols) = find_first_kind(node, "column_definitions") {
                        extract_columns(cols, src, &mut fields, facts);
                    }
                    facts.types.push(TypeDef {
                        name,
                        kind: TypeKind::TypeAlias,
                        supertypes: Vec::new(),
                        fields,
                        span: node_span(node),
                        schema,
                    });
                }
            }
            return;
        }
        "create_procedure" | "alter_procedure" | "create_function" | "alter_function" => {
            extract_routine(node, src, facts);
            return;
        }
        "create_trigger" => {
            extract_trigger(node, src, facts);
            return;
        }
        "create_index" => {
            extract_index(node, src, facts);
            return;
        }
        "execute_statement" => {
            if let Some(obj) = find_first_kind(node, "object_reference") {
                let (schema, name) = sql_obj_parts(obj, src);
                if !name.is_empty() {
                    let arg_count = count_exec_args(node);
                    facts.calls.push(CallSite {
                        type_args: Vec::new(),
                        ref_args: 0,
                        callee_name: name,
                        receiver: schema.map(ReceiverExpr::Ident),
                        args: vec![ArgExpr::Unknown; arg_count],
                        enclosing_symbol: cur_sym,
                        enclosing_type: cur_type.map(str::to_string),
                        line: obj.start_position().row + 1,
                        byte_offset: obj.start_byte(),
                    });
                }
            }
            return;
        }
        "relation" => {
            let mut cursor = node.walk();
            for ch in node.named_children(&mut cursor) {
                if ch.kind() == "object_reference" {
                    let (schema, name) = sql_obj_parts(ch, src);
                    if !name.is_empty() {
                        facts.calls.push(CallSite {
                            type_args: Vec::new(),
                            ref_args: 0,
                            callee_name: name,
                            receiver: schema.map(ReceiverExpr::Ident),
                            args: Vec::new(),
                            enclosing_symbol: cur_sym,
                            enclosing_type: cur_type.map(str::to_string),
                            line: ch.start_position().row + 1,
                            byte_offset: ch.start_byte(),
                        });
                    }
                } else {
                    walk(ch, src, cur_type, cur_sym, facts);
                }
            }
            return;
        }
        // `DELETE FROM t`: unlike `SELECT .. FROM t`, the table is not wrapped in a `relation`.
        "from" => {
            let mut cursor = node.walk();
            for ch in node.named_children(&mut cursor) {
                if ch.kind() == "object_reference" {
                    let (schema, name) = sql_obj_parts(ch, src);
                    if !name.is_empty() {
                        facts.calls.push(CallSite {
                            type_args: Vec::new(),
                            ref_args: 0,
                            callee_name: name,
                            receiver: schema.map(ReceiverExpr::Ident),
                            args: Vec::new(),
                            enclosing_symbol: cur_sym,
                            enclosing_type: cur_type.map(str::to_string),
                            line: ch.start_position().row + 1,
                            byte_offset: ch.start_byte(),
                        });
                    }
                }
            }
        }
        "insert" => {
            if let Some(target) = node
                .child_by_field_name("name")
                .or_else(|| find_first_kind(node, "object_reference"))
            {
                let (schema, name) = sql_obj_parts(target, src);
                if !name.is_empty() {
                    facts.calls.push(CallSite {
                        type_args: Vec::new(),
                        ref_args: 0,
                        callee_name: name,
                        receiver: schema.map(ReceiverExpr::Ident),
                        args: Vec::new(),
                        enclosing_symbol: cur_sym,
                        enclosing_type: cur_type.map(str::to_string),
                        line: target.start_position().row + 1,
                        byte_offset: target.start_byte(),
                    });
                }
            }
        }
        "invocation" => {
            if let Some(obj) = find_first_kind(node, "object_reference") {
                let (schema, name) = sql_obj_parts(obj, src);
                if !name.is_empty() && !is_builtin_sql_fn(&name) {
                    facts.calls.push(CallSite {
                        type_args: Vec::new(),
                        ref_args: 0,
                        callee_name: name,
                        receiver: schema.map(ReceiverExpr::Ident),
                        args: Vec::new(),
                        enclosing_symbol: cur_sym,
                        enclosing_type: cur_type.map(str::to_string),
                        line: obj.start_position().row + 1,
                        byte_offset: obj.start_byte(),
                    });
                }
            }
        }
        "ERROR" => {
            if let Some((is_view, after_kw)) =
                match_create_or_alter_header(src, node.start_byte(), node.end_byte())
                && let Some((schema, name)) = parse_sql_object_name_at(src, after_kw)
                && !name.is_empty()
            {
                if is_view {
                    facts.types.push(TypeDef {
                        name: name.clone(),
                        kind: TypeKind::Interface,
                        supertypes: Vec::new(),
                        fields: Vec::new(),
                        span: node_span(node),
                        schema: schema.clone(),
                    });
                    let mut cursor = node.walk();
                    for child in node.named_children(&mut cursor) {
                        walk(child, src, Some(&name), None, facts);
                    }
                } else {
                    let sym_idx = facts.symbols.len();
                    facts.symbols.push(SymbolDef {
                        name,
                        owner_type: schema,
                        trait_name: None,
                        kind: SymbolKind::Function,
                        params: Vec::new(),
                        return_type: None,
                        signature: compact_signature(src, node, None),
                        span: node_span(node),
                        locals: Vec::new(),
                        decl: Default::default(),
                    });
                    let mut cursor = node.walk();
                    for child in node.named_children(&mut cursor) {
                        walk(child, src, None, Some(sym_idx), facts);
                    }
                }
                return;
            }
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, facts);
    }
}

fn extract_create_table(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let Some(obj) = find_first_kind(node, "object_reference") else {
        return;
    };
    let (schema, table_name) = sql_obj_parts(obj, src);
    if table_name.is_empty() {
        return;
    }

    let mut fields = Vec::new();
    if let Some(cols) = find_first_kind(node, "column_definitions") {
        extract_columns(cols, src, &mut fields, facts);
    }
    facts.types.push(TypeDef {
        name: table_name.clone(),
        kind: TypeKind::Struct,
        // A foreign key inherits nothing: it is a use (`collect_fk_references`).
        supertypes: Vec::new(),
        fields,
        span: node_span(node),
        schema,
    });

    if let Some(q) = find_first_kind(node, "create_query") {
        walk(q, src, Some(&table_name), None, facts);
    }
}

fn extract_columns(
    cols_node: Node<'_>,
    src: &[u8],
    fields: &mut Vec<FieldDef>,
    facts: &mut FileFacts,
) {
    let mut cursor = cols_node.walk();
    for ch in cols_node.named_children(&mut cursor) {
        match ch.kind() {
            "column_definition" => {
                if let Some(name_node) = ch.child_by_field_name("name") {
                    let col_name = unquote_ident(node_text(name_node, src));
                    let type_ref = ch
                        .child_by_field_name("type")
                        .map(|t| TypeRef::from_raw(node_text(t, src)));
                    fields.push(FieldDef {
                        init: None,
                        name: col_name,
                        type_ref,
                        span: node_span(ch),
                    });
                }
                collect_fk_references(ch, src, facts);
            }
            "constraints" | "constraint" => {
                collect_fk_references(ch, src, facts);
            }
            _ => {}
        }
    }
}

/// `ALTER TABLE t ADD c int, ADD CONSTRAINT .. REFERENCES p(id)`: the statement, the columns it
/// adds (owned by the table) and the tables its constraints reference.
fn extract_alter_table(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let mut cursor = node.walk();
    let children: Vec<Node<'_>> = node.named_children(&mut cursor).collect();
    let Some(table) = children.iter().find(|c| c.kind() == "object_reference") else {
        return;
    };
    let (schema, name) = sql_obj_parts(*table, src);
    if name.is_empty() {
        return;
    }
    let first_line = |n: Node<'_>| {
        node_text(n, src)
            .lines()
            .next()
            .unwrap_or("")
            .trim()
            .chars()
            .take(100)
            .collect::<String>()
    };
    facts.symbols.push(SymbolDef {
        name: name.clone(),
        owner_type: None,
        trait_name: None,
        kind: SymbolKind::Variable,
        params: Vec::new(),
        return_type: None,
        signature: first_line(node),
        span: node_span(node),
        locals: Vec::new(),
        decl: Default::default(),
    });
    facts.calls.push(CallSite {
        type_args: Vec::new(),
        ref_args: 0,
        callee_name: name.clone(),
        receiver: schema.map(ReceiverExpr::Ident),
        args: Vec::new(),
        enclosing_symbol: None,
        enclosing_type: None,
        line: table.start_position().row + 1,
        byte_offset: table.start_byte(),
    });
    for child in &children {
        match child.kind() {
            "add_column" => {
                if let Some(def) = find_first_kind(*child, "column_definition")
                    && let Some(col) = def.child_by_field_name("name")
                {
                    facts.symbols.push(SymbolDef {
                        name: unquote_ident(node_text(col, src)),
                        owner_type: Some(name.clone()),
                        trait_name: None,
                        kind: SymbolKind::Variable,
                        params: Vec::new(),
                        return_type: None,
                        signature: format!("ADD {}", first_line(def)),
                        span: node_span(def),
                        locals: Vec::new(),
                        decl: Default::default(),
                    });
                }
            }
            "add_constraint" => collect_fk_references(*child, src, facts),
            _ => {}
        }
    }
}

fn collect_fk_references(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let mut cursor = node.walk();
    let children: Vec<Node<'_>> = node.named_children(&mut cursor).collect();
    for (idx, ch) in children.iter().enumerate() {
        if ch.kind() == "keyword_references"
            && let Some(target) = children
                .get(idx + 1)
                .filter(|n| n.kind() == "object_reference")
        {
            let (schema, target_name) = sql_obj_parts(*target, src);
            if !target_name.is_empty() {
                facts.calls.push(CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: target_name,
                    receiver: schema.map(ReceiverExpr::Ident),
                    args: Vec::new(),
                    enclosing_symbol: None,
                    enclosing_type: None,
                    line: target.start_position().row + 1,
                    byte_offset: target.start_byte(),
                });
            }
        } else {
            collect_fk_references(*ch, src, facts);
        }
    }
}

fn extract_create_view(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let Some(obj) = find_first_kind(node, "object_reference") else {
        return;
    };
    let (schema, view_name) = sql_obj_parts(obj, src);
    if view_name.is_empty() {
        return;
    }
    facts.types.push(TypeDef {
        name: view_name.clone(),
        kind: TypeKind::Interface,
        supertypes: Vec::new(),
        fields: Vec::new(),
        span: node_span(node),
        schema,
    });
    if let Some(q) = find_first_kind(node, "create_query") {
        walk(q, src, Some(&view_name), None, facts);
    }
}

fn extract_routine(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let mut kw_node = None;
    let mut kcur = node.walk();
    for ch in node.named_children(&mut kcur) {
        if matches!(ch.kind(), "keyword_procedure" | "keyword_function") {
            kw_node = Some(ch);
            break;
        }
    }

    let parsed = if !node.has_error() {
        find_first_kind(node, "object_reference").map(|obj| sql_obj_parts(obj, src))
    } else {
        kw_node
            .and_then(|k| parse_sql_object_name_at(src, k.end_byte()))
            .or_else(|| {
                find_first_kind(node, "object_reference")
                    .filter(|o| !o.has_error())
                    .map(|o| sql_obj_parts(o, src))
                    .filter(|(_, n)| !n.starts_with('@'))
            })
    };
    let Some((schema, name)) = parsed else {
        return;
    };
    if name.is_empty() {
        return;
    }
    let params = find_first_kind(node, "function_arguments")
        .map(|fa| extract_sql_params(fa, src))
        .unwrap_or_default();
    let return_type = extract_sql_return_type(node, src);
    let body = find_first_kind(node, "function_body");
    let sig = compact_signature(src, node, body.map(|b| b.start_byte()));
    let sym_idx = facts.symbols.len();
    facts.symbols.push(SymbolDef {
        name,
        owner_type: schema,
        trait_name: None,
        kind: SymbolKind::Function,
        params,
        return_type,
        signature: sig,
        span: node_span(node),
        locals: Vec::new(),
        decl: Default::default(),
    });
    if let Some(b) = body {
        walk(b, src, None, Some(sym_idx), facts);
    }
    if node.has_error() {
        let mut cursor = node.walk();
        for ch in node.named_children(&mut cursor) {
            let kind = ch.kind();
            if !matches!(
                kind,
                "object_reference" | "function_arguments" | "function_body"
            ) && !kind.starts_with("keyword_")
            {
                walk(ch, src, None, Some(sym_idx), facts);
            }
        }
    }
}

pub(super) fn skip_sql_ws_and_comments(src: &[u8], mut pos: usize, limit: usize) -> usize {
    while pos < limit {
        if src[pos].is_ascii_whitespace() {
            pos += 1;
            continue;
        }
        if src.get(pos..pos + 2) == Some(b"--") {
            pos += 2;
            while pos < limit && src[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }
        if src.get(pos..pos + 2) == Some(b"/*") {
            pos += 2;
            while pos + 1 < limit && &src[pos..pos + 2] != b"*/" {
                pos += 1;
            }
            pos = (pos + 2).min(limit);
            continue;
        }
        break;
    }
    pos
}

fn match_sql_kw(src: &[u8], pos: usize, limit: usize, kw: &[u8]) -> Option<usize> {
    let end = pos + kw.len();
    if end > limit || !src[pos..end].eq_ignore_ascii_case(kw) {
        return None;
    }
    if end < limit && (src[end].is_ascii_alphanumeric() || src[end] == b'_') {
        return None;
    }
    Some(end)
}

/// Detects a `CREATE OR ALTER <KIND>` header at `[start, end)` and returns `(is_view, after_kind_byte)`.
fn match_create_or_alter_header(src: &[u8], start: usize, end: usize) -> Option<(bool, usize)> {
    let limit = end.min(src.len());
    let p = skip_sql_ws_and_comments(src, start, limit);
    let p = match_sql_kw(src, p, limit, b"CREATE")?;
    let p = skip_sql_ws_and_comments(src, p, limit);
    let p = match_sql_kw(src, p, limit, b"OR")?;
    let p = skip_sql_ws_and_comments(src, p, limit);
    let p = match_sql_kw(src, p, limit, b"ALTER")?;
    let p = skip_sql_ws_and_comments(src, p, limit);
    for (kw, is_view) in [
        (b"PROCEDURE".as_slice(), false),
        (b"PROC".as_slice(), false),
        (b"FUNCTION".as_slice(), false),
        (b"TRIGGER".as_slice(), false),
        (b"VIEW".as_slice(), true),
    ] {
        if let Some(after) = match_sql_kw(src, p, limit, kw) {
            return Some((is_view, after));
        }
    }
    None
}

fn read_sql_ident_segment(src: &[u8], pos: usize) -> Option<(String, usize)> {
    let end = sql_ident_end(src, pos)?;
    let ident = unquote_ident(std::str::from_utf8(&src[pos..end]).ok()?);
    (!ident.is_empty()).then_some((ident, end))
}

/// Past the identifier at `pos`, written plain, `[x]`, `"x"` or `` `x` ``.
pub(super) fn sql_ident_end(src: &[u8], pos: usize) -> Option<usize> {
    let b = *src.get(pos)?;
    if b == b'[' || b == b'"' || b == b'`' {
        let close = if b == b'[' { b']' } else { b };
        let mut end = pos + 1;
        while end < src.len() && src[end] != close && src[end] != b'\n' {
            end += 1;
        }
        return (src.get(end) == Some(&close)).then_some(end + 1);
    }
    // Bytes past ASCII are letters of a UTF-8 name (`dbo.Uložit`).
    if !(b.is_ascii_alphabetic() || b == b'_' || b == b'#' || b >= 0x80) {
        return None;
    }
    let mut end = pos + 1;
    while end < src.len()
        && (src[end].is_ascii_alphanumeric()
            || src[end] == b'_'
            || src[end] == b'#'
            || src[end] >= 0x80)
    {
        end += 1;
    }
    Some(end)
}

/// Parses `[db.][schema.]name` directly from source starting at `start`,
/// skipping whitespace and SQL comments. Never accepts `@param` names.
fn parse_sql_object_name_at(src: &[u8], start: usize) -> Option<(Option<String>, String)> {
    let limit = src.len();
    let mut pos = skip_sql_ws_and_comments(src, start, limit);
    let mut parts: Vec<String> = Vec::new();
    for i in 0..3 {
        if i > 0 {
            let p = skip_sql_ws_and_comments(src, pos, limit);
            if src.get(p) != Some(&b'.') {
                break;
            }
            pos = skip_sql_ws_and_comments(src, p + 1, limit);
        }
        let Some((seg, next)) = read_sql_ident_segment(src, pos) else {
            break;
        };
        parts.push(seg);
        pos = next;
    }
    let name = parts.pop()?;
    let schema = parts.pop().filter(|s| !s.is_empty());
    Some((schema, name))
}

fn extract_sql_params(args_node: Node<'_>, src: &[u8]) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = args_node.walk();
    for ch in args_node.named_children(&mut cursor) {
        if ch.kind() == "function_argument" {
            let mut p_name = String::new();
            let mut p_type = None;
            let mut sub = ch.walk();
            for part in ch.named_children(&mut sub) {
                if part.kind() == "identifier" && p_name.is_empty() {
                    p_name = node_text(part, src).to_string();
                } else if !part.kind().starts_with("keyword_")
                    && part.kind() != "literal"
                    && p_type.is_none()
                {
                    p_type = Some(TypeRef::from_raw(node_text(part, src)));
                }
            }
            out.push(ParamDef {
                mode: "",
                name: p_name,
                type_ref: p_type,
                is_variadic: false,
                is_optional: false,
            });
        }
    }
    out
}

fn extract_sql_return_type(node: Node<'_>, src: &[u8]) -> Option<TypeRef> {
    let mut cursor = node.walk();
    let mut saw_returns = false;
    for ch in node.named_children(&mut cursor) {
        if ch.kind() == "keyword_returns" {
            saw_returns = true;
            continue;
        }
        if saw_returns {
            if matches!(ch.kind(), "keyword_setof" | "keyword_table") {
                continue;
            }
            return Some(TypeRef::from_raw(node_text(ch, src)));
        }
    }
    None
}

fn extract_trigger(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let mut cursor = node.walk();
    let mut objs = Vec::new();
    for ch in node.named_children(&mut cursor) {
        if ch.kind() == "object_reference" {
            objs.push(ch);
        }
    }
    let Some(&trig_obj) = objs.first() else {
        return;
    };
    let (schema, name) = sql_obj_parts(trig_obj, src);
    if name.is_empty() {
        return;
    }
    let sym_idx = facts.symbols.len();
    facts.symbols.push(SymbolDef {
        name,
        owner_type: schema,
        trait_name: None,
        kind: SymbolKind::Function,
        params: Vec::new(),
        return_type: None,
        signature: compact_signature(src, node, None),
        span: node_span(node),
        locals: Vec::new(),
        decl: Default::default(),
    });
    if let Some(&table_obj) = objs.get(1) {
        let (t_schema, t_name) = sql_obj_parts(table_obj, src);
        if !t_name.is_empty() {
            facts.calls.push(CallSite {
                type_args: Vec::new(),
                ref_args: 0,
                callee_name: t_name,
                receiver: t_schema.map(ReceiverExpr::Ident),
                args: Vec::new(),
                enclosing_symbol: Some(sym_idx),
                enclosing_type: None,
                line: table_obj.start_position().row + 1,
                byte_offset: table_obj.start_byte(),
            });
        }
    }
    if let Some(body) = find_first_kind(node, "function_body") {
        walk(body, src, None, Some(sym_idx), facts);
    }
}

fn extract_index(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    if let Some(idx_node) = node.child_by_field_name("column") {
        let idx_name = unquote_ident(node_text(idx_node, src));
        if !idx_name.is_empty() {
            facts.symbols.push(SymbolDef {
                name: idx_name,
                owner_type: None,
                trait_name: None,
                kind: SymbolKind::Function,
                params: Vec::new(),
                return_type: None,
                signature: compact_signature(src, node, None),
                span: node_span(node),
                locals: Vec::new(),
                decl: Default::default(),
            });
        }
    }
    if let Some(table_obj) = find_first_kind(node, "object_reference") {
        let (schema, t_name) = sql_obj_parts(table_obj, src);
        if !t_name.is_empty() {
            facts.calls.push(CallSite {
                type_args: Vec::new(),
                ref_args: 0,
                callee_name: t_name,
                receiver: schema.map(ReceiverExpr::Ident),
                args: Vec::new(),
                enclosing_symbol: None,
                enclosing_type: None,
                line: table_obj.start_position().row + 1,
                byte_offset: table_obj.start_byte(),
            });
        }
    }
}

fn find_first_kind<'a>(node: Node<'a>, kind: &str) -> Option<Node<'a>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor).find(|c| c.kind() == kind)
}

fn count_exec_args(exec_node: Node<'_>) -> usize {
    let mut count = 0usize;
    let mut cursor = exec_node.walk();
    for ch in exec_node.named_children(&mut cursor) {
        if !matches!(
            ch.kind(),
            "keyword_exec" | "keyword_execute" | "object_reference"
        ) {
            count += 1;
        }
    }
    count
}

pub(super) fn is_builtin_sql_fn(name: &str) -> bool {
    matches!(
        name.to_ascii_uppercase().as_str(),
        "COUNT"
            | "SUM"
            | "AVG"
            | "MIN"
            | "MAX"
            | "COALESCE"
            | "ISNULL"
            | "NULLIF"
            | "CAST"
            | "CONVERT"
            | "TRY_CAST"
            | "TRY_CONVERT"
            | "LEN"
            | "DATALENGTH"
            | "GETDATE"
            | "GETUTCDATE"
            | "SYSDATETIME"
            | "CURRENT_TIMESTAMP"
            | "LOWER"
            | "UPPER"
            | "TRIM"
            | "LTRIM"
            | "RTRIM"
            | "SUBSTRING"
            | "REPLACE"
            | "CONCAT"
            | "CHARINDEX"
            | "DATEADD"
            | "DATEDIFF"
            | "DATEPART"
            | "ROW_NUMBER"
            | "RANK"
            | "DENSE_RANK"
            | "IIF"
            | "EXISTS"
            | "ABS"
            | "ROUND"
            | "FLOOR"
            | "CEILING"
            | "NOW"
            | "SCOPE_IDENTITY"
            | "NEWID"
    )
}
