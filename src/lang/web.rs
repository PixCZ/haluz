use std::collections::HashSet;
use std::path::Path;

use tree_sitter::{Language, Node, Parser, Tree};

use crate::ir::{CallSite, FileFacts, LangId, ReceiverExpr, Span, SymbolDef, SymbolKind};
use crate::lang::ts_js::TypeScriptLayer;
use crate::lang::{LanguageLayer, compact_signature, node_span, node_text};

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
        let mut ts_parser = Parser::new();
        let ts_lang: Language = tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into();
        let has_ts = ts_parser.set_language(&ts_lang).is_ok();
        let mut ctx = HtmlCtx {
            path,
            src: source,
            companion: companion.as_deref(),
            ts_parser: if has_ts { Some(&mut ts_parser) } else { None },
        };
        walk_html(tree.root_node(), &mut ctx, &mut facts);
        facts
    }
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
        walk_css(tree.root_node(), source, &[], 0, 0, &mut facts);
        facts
    }
}

/// Derives companion Angular class name from template filenames like `cit-header.component.html`
/// -> `CitHeaderComponent` or `poplatky-obcan.page.html` -> `PoplatkyObcanPage`.
fn derive_angular_component_type(path: &Path) -> Option<String> {
    let stem = path.file_stem()?.to_str()?;
    let lower = stem.to_ascii_lowercase();
    let is_angular = [
        ".component",
        ".page",
        ".dialog",
        ".modal",
        ".directive",
        ".layout",
        ".view",
    ]
    .iter()
    .any(|suf| lower.ends_with(suf));
    if !is_angular {
        return None;
    }
    let mut out = String::new();
    for seg in stem.split(['-', '_', '.']) {
        let mut chars = seg.chars();
        if let Some(first) = chars.next() {
            for up in first.to_uppercase() {
                out.push(up);
            }
            out.push_str(chars.as_str());
        }
    }
    if out.is_empty() { None } else { Some(out) }
}

// --- HTML / Angular / Vue / Svelte via tree-sitter-html ---

struct HtmlCtx<'a> {
    path: &'a Path,
    src: &'a [u8],
    companion: Option<&'a str>,
    ts_parser: Option<&'a mut Parser>,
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
            extract_tag(node, ctx, facts);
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
    let sym_offset = facts.symbols.len();

    facts.imports.extend(sub.imports);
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

    for call in &mut sub.calls {
        call.line += base_line;
        call.byte_offset += base_byte;
        if let Some(idx) = &mut call.enclosing_symbol {
            *idx += sym_offset;
        }
    }
    facts.calls.extend(sub.calls);
}

fn extract_embedded_style(raw: Node<'_>, lang_attr: &str, src: &[u8], facts: &mut FileFacts) {
    let style_bytes = &src[raw.start_byte()..raw.end_byte()];
    let css_lang = if lang_attr.eq_ignore_ascii_case("scss")
        || lang_attr.eq_ignore_ascii_case("sass")
        || lang_attr.eq_ignore_ascii_case("less")
    {
        tree_sitter_scss::language()
    } else {
        tree_sitter_css::LANGUAGE.into()
    };
    let mut parser = Parser::new();
    if parser.set_language(&css_lang).is_err() {
        return;
    }
    let Some(tree) = parser.parse(style_bytes, None) else {
        return;
    };
    walk_css(
        tree.root_node(),
        style_bytes,
        &[],
        raw.start_position().row,
        raw.start_byte(),
        facts,
    );
}

fn extract_tag(tag_node: Node<'_>, ctx: &mut HtmlCtx<'_>, facts: &mut FileFacts) {
    let Some(tag_name_node) = find_child_kind(tag_node, "tag_name") else {
        return;
    };
    let tag_name = node_text(tag_name_node, ctx.src);
    if tag_name.contains('-') || tag_name.chars().next().is_some_and(char::is_uppercase) {
        facts.calls.push(CallSite {
            callee_name: tag_name.to_string(),
            receiver: None,
            args: Vec::new(),
            enclosing_symbol: None,
            enclosing_type: ctx.companion.map(str::to_string),
            line: tag_name_node.start_position().row + 1,
            byte_offset: tag_name_node.start_byte(),
        });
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
        let val_node = extract_attr_value_node(attr);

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
                });
            }
        } else if is_test_hook_attr(attr_name) {
            facts.calls.push(CallSite {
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
                    });
                }
            }
        } else if attr_name.starts_with("aria-") {
            facts.calls.push(CallSite {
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
            if ev_name.contains('-') {
                facts.calls.push(CallSite {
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
        } else if is_template_expr_attr(attr_name)
            && let Some(vn) = val_node
        {
            let raw = node_text(vn, ctx.src);
            let (expr, off) = strip_svelte_braces(raw);
            extract_ts_expr_calls(
                ctx,
                expr,
                vn.start_position().row,
                vn.start_byte() + off,
                false,
                facts,
            );
        }
    }
}

fn extract_text_bindings(text_node: Node<'_>, ctx: &mut HtmlCtx<'_>, facts: &mut FileFacts) {
    let text = node_text(text_node, ctx.src);
    let base_byte = text_node.start_byte();
    let base_line = text_node.start_position().row;

    let mut search_from = 0usize;
    while let Some(rel_open) = text[search_from..].find("{{") {
        let open = search_from + rel_open + 2;
        if let Some(rel_close) = text[open..].find("}}") {
            let expr = &text[open..open + rel_close];
            let line_delta = text[..open].bytes().filter(|&b| b == b'\n').count();
            extract_ts_expr_calls(
                ctx,
                expr,
                base_line + line_delta,
                base_byte + open,
                false,
                facts,
            );
            search_from = open + rel_close + 2;
        } else {
            break;
        }
    }

    // Angular control flow `@if (...)`, `@else if (...)`, `@for (...)`, `@switch (...)`
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            let rest = &text[i + 1..];
            let kw_end = rest
                .find(|c: char| !c.is_ascii_alphabetic())
                .unwrap_or(rest.len());
            let kw = &rest[..kw_end];
            if matches!(kw, "if" | "for" | "switch" | "else")
                && let Some(p_rel) = rest[kw_end..].find('(')
            {
                let open = i + 1 + kw_end + p_rel;
                if let Some(close) = find_matching_paren(bytes, open) {
                    let expr = &text[open + 1..close];
                    let line_delta = text[..open + 1].bytes().filter(|&b| b == b'\n').count();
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
        return;
    }

    if allow_bare_handler
        && let Some((name, recv)) =
            find_bare_handler_in_cst(tree.root_node(), expr.as_bytes(), ctx.companion)
    {
        facts.calls.push(CallSite {
            callee_name: name,
            receiver: recv,
            args: Vec::new(),
            enclosing_symbol: None,
            enclosing_type: ctx.companion.map(str::to_string),
            line: base_line + 1,
            byte_offset: base_byte,
        });
    }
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

fn extract_attr_value_node(attr: Node<'_>) -> Option<Node<'_>> {
    if let Some(q) = find_child_kind(attr, "quoted_attribute_value") {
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
            && let Some(v) = extract_attr_value_node(attr)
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

fn is_test_hook_attr(name: &str) -> bool {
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
    None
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

fn walk_css(
    node: Node<'_>,
    src: &[u8],
    parent_selectors: &[String],
    base_line: usize,
    base_byte: usize,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "rule_set" => {
            let mut span = node_span(node);
            shift_span(&mut span, base_line, base_byte);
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
                    walk_css(ch, src, active_parents, base_line, base_byte, facts);
                }
            }
            return;
        }
        "mixin_statement" | "function_statement" => {
            if let Some(name_node) = node.child_by_field_name("name") {
                let name = node_text(name_node, src).to_string();
                let mut span = node_span(node);
                shift_span(&mut span, base_line, base_byte);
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
                });
            }
            if let Some(block) = find_child_kind(node, "block") {
                let mut bcur = block.walk();
                for ch in block.named_children(&mut bcur) {
                    walk_css(ch, src, parent_selectors, base_line, base_byte, facts);
                }
            }
            return;
        }
        "keyframes_statement" => {
            if let Some(name_node) = find_child_kind(node, "keyframes_name") {
                let name = node_text(name_node, src).to_string();
                let mut span = node_span(node);
                shift_span(&mut span, base_line, base_byte);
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
                });
            }
            return;
        }
        "include_statement" => {
            if let Some(id_node) = find_child_kind(node, "identifier") {
                facts.calls.push(CallSite {
                    callee_name: node_text(id_node, src).to_string(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: None,
                    enclosing_type: None,
                    line: base_line + id_node.start_position().row + 1,
                    byte_offset: base_byte + id_node.start_byte(),
                });
            }
        }
        "declaration" => {
            if let Some(prop_node) = find_child_kind(node, "property_name") {
                let prop = node_text(prop_node, src).trim();
                if (prop.starts_with("--") || prop.starts_with('$')) && is_css_ident(prop) {
                    let mut span = node_span(node);
                    shift_span(&mut span, base_line, base_byte);
                    facts.symbols.push(SymbolDef {
                        name: prop.to_string(),
                        owner_type: None,
                        trait_name: None,
                        kind: SymbolKind::Function,
                        params: Vec::new(),
                        return_type: None,
                        signature: compact_signature(src, node, None),
                        span,
                        locals: Vec::new(),
                    });
                }
            }
            collect_var_calls(node, src, base_line, base_byte, facts);
            return;
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk_css(child, src, parent_selectors, base_line, base_byte, facts);
    }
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
        "tag_name" => {
            let tag = node_text(node, src).trim();
            if tag.contains('-') {
                out.push(tag.to_string());
            }
        }
        "attribute_selector" => return,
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

fn collect_var_calls(
    node: Node<'_>,
    src: &[u8],
    base_line: usize,
    base_byte: usize,
    facts: &mut FileFacts,
) {
    if node.kind() == "call_expression"
        && let Some(fn_node) = find_child_kind(node, "function_name")
        && node_text(fn_node, src).eq_ignore_ascii_case("var")
        && let Some(args_node) = find_child_kind(node, "arguments")
    {
        let mut acur = args_node.walk();
        if let Some(first_arg) = args_node.named_children(&mut acur).next() {
            let txt = node_text(first_arg, src).trim();
            if txt.starts_with("--") && is_css_ident(txt) {
                facts.calls.push(CallSite {
                    callee_name: txt.to_string(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: None,
                    enclosing_type: None,
                    line: base_line + first_arg.start_position().row + 1,
                    byte_offset: base_byte + first_arg.start_byte(),
                });
            }
        }
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        collect_var_calls(child, src, base_line, base_byte, facts);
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
