use std::cell::Cell;
use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, Decl, FieldDef, FileFacts, Import, LangId, LocalBinding, MOD_DEFAULT,
    MOD_NO_BODY, MOD_PRIVATE, MOD_PROTECTED, MOD_PUBLIC, MOD_STATIC, ParamDef, PrimitiveType,
    ReceiverExpr, Span, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource, TypeUse,
    normalize_type_name, split_top_level,
};
use crate::lang::{
    LanguageLayer, callback_param_locals, compact_signature, constructor_call, decl_type_params,
    element_lambda_locals, find_enclosing_scope, memo_receiver, method_ref, named,
    named_child_count, node_span, node_text, project_element, receiver_link,
    resolve_bounded_type_ref, unwrap_parens, written_params, written_type, written_type_args,
};

/// Binds `name` in each of `spans`; `decl_byte` sits one byte before a span because visibility
/// is `decl_byte < use <= end` and a call's offset is its start byte.
fn push_scoped(facts: &mut FileFacts, sym_idx: usize, name: &str, ty: TypeRef, spans: Vec<Span>) {
    for span in spans {
        facts.symbols[sym_idx].locals.push(LocalBinding {
            name: name.to_string(),
            decl_byte: span.start_byte.saturating_sub(1),
            scope_span: span,
            source: TypeSource::Explicit(ty.clone()),
        });
    }
}

/// JLS 6.3.2.1: the rest of the block after `stmt`.
fn rest_of_block(stmt: Node<'_>, src: &[u8]) -> Option<Span> {
    let parent = stmt.parent()?;
    if parent.kind() == "labeled_statement" {
        // JLS 6.3.2.7: a `break` out of the label ends the introduction.
        let label = node_text(parent.named_child(0)?, src);
        return rest_of_block(parent, src).filter(|_| !breaks_out(parent, Some(label), src));
    }
    matches!(
        parent.kind(),
        "block" | "constructor_body" | "switch_block_statement_group"
    )
    .then(|| Span {
        start_byte: stmt.end_byte(),
        start_line: stmt.end_position().row + 1,
        end_byte: parent.end_byte(),
        end_line: parent.end_position().row + 1,
    })
}

/// True when a `break` inside `target` leaves it: `break label`, or a plain `break` whose
/// nearest breakable ancestor is `target`. Reachability is ignored (that only narrows scope).
fn breaks_out(target: Node<'_>, label: Option<&str>, src: &[u8]) -> bool {
    let mut stack = vec![target];
    while let Some(n) = stack.pop() {
        let mut c = n.walk();
        for child in n.children(&mut c) {
            match child.kind() {
                "lambda_expression" | "class_body" | "enum_body" | "interface_body" => {}
                "break_statement" => {
                    let hit = match child.named_child(0) {
                        Some(id) => label == Some(node_text(id, src)),
                        None => {
                            let mut up = child.parent();
                            while let Some(u) = up {
                                if matches!(
                                    u.kind(),
                                    "while_statement"
                                        | "do_statement"
                                        | "for_statement"
                                        | "enhanced_for_statement"
                                        | "switch_expression"
                                ) {
                                    break;
                                }
                                up = u.parent();
                            }
                            up.is_some_and(|u| u.id() == target.id())
                        }
                    };
                    if hit {
                        return true;
                    }
                }
                _ => stack.push(child),
            }
        }
    }
    false
}

/// JLS 14.22, the forms that occur in guard clauses.
// shortcut: switch statements and `try` with resources count as completing normally;
// upgrade if a guard clause ends in one.
fn cannot_complete(stmt: Node<'_>, src: &[u8]) -> bool {
    let field = |f: &str| stmt.child_by_field_name(f);
    match stmt.kind() {
        "return_statement" | "throw_statement" | "break_statement" | "continue_statement"
        | "yield_statement" => true,
        "block" => {
            let mut c = stmt.walk();
            let last = stmt
                .named_children(&mut c)
                .filter(|n| !matches!(n.kind(), "line_comment" | "block_comment"))
                .last();
            last.is_some_and(|n| cannot_complete(n, src))
        }
        "if_statement" => match (field("consequence"), field("alternative")) {
            (Some(c), Some(a)) => cannot_complete(c, src) && cannot_complete(a, src),
            _ => false,
        },
        "try_statement" => {
            let mut c = stmt.walk();
            let children: Vec<_> = stmt.named_children(&mut c).collect();
            let fin = children.iter().find(|n| n.kind() == "finally_clause");
            if fin.is_some_and(|f| f.named_child(0).is_some_and(|b| cannot_complete(b, src))) {
                return true;
            }
            field("body").is_some_and(|b| cannot_complete(b, src))
                && children
                    .iter()
                    .filter(|n| n.kind() == "catch_clause")
                    .all(|cc| {
                        cc.child_by_field_name("body")
                            .is_some_and(|b| cannot_complete(b, src))
                    })
        }
        "synchronized_statement" => field("body").is_some_and(|b| cannot_complete(b, src)),
        "labeled_statement" => {
            let label = stmt.named_child(0).map(|n| node_text(n, src));
            stmt.named_child(1).is_some_and(|s| cannot_complete(s, src))
                && !breaks_out(stmt, label, src)
        }
        "while_statement" | "do_statement" => {
            let cond = field("condition").map(|c| node_text(c, src));
            cond.is_some_and(|c| c.split_whitespace().collect::<String>() == "(true)")
                && !breaks_out(stmt, None, src)
        }
        "for_statement" => field("condition").is_none() && !breaks_out(stmt, None, src),
        _ => false,
    }
}

/// JLS 6.3.1-6.3.2: a pattern variable is in scope where its test is known true (or known false
/// under `!`).
fn pattern_scopes(node: Node<'_>, src: &[u8]) -> Vec<Span> {
    let mut spans = Vec::new();
    let mut cur = node;
    let mut when_true = true;
    while let Some(p) = cur.parent() {
        let is = |field: &str| {
            p.child_by_field_name(field)
                .is_some_and(|n| n.id() == cur.id())
        };
        let field_span = |field: &str| p.child_by_field_name(field).map(node_span);
        match p.kind() {
            "parenthesized_expression" => {}
            "unary_expression" => {
                if p.child_by_field_name("operator").map(|o| o.kind()) != Some("!") {
                    break;
                }
                when_true = !when_true;
            }
            "binary_expression" => {
                let op = p.child_by_field_name("operator").map(|o| o.kind());
                // `a && b` extends a true test into `b`; `a || b` extends a false test.
                let extends = match op {
                    Some("&&") => when_true,
                    Some("||") => !when_true,
                    _ => break,
                };
                if is("left") {
                    if !extends {
                        break;
                    }
                    spans.extend(field_span("right"));
                } else if !extends {
                    break;
                }
            }
            // JLS 6.3.3: a variable a guard introduces reaches the rest of the rule.
            "guard" => {
                if when_true && let Some(rule) = p.parent().and_then(|l| l.parent()) {
                    spans.push(Span {
                        start_byte: p.end_byte(),
                        start_line: p.end_position().row + 1,
                        end_byte: rule.end_byte(),
                        end_line: rule.end_position().row + 1,
                    });
                }
                break;
            }
            "ternary_expression" if is("condition") => {
                spans.extend(field_span(if when_true {
                    "consequence"
                } else {
                    "alternative"
                }));
                break;
            }
            "if_statement" if is("condition") => {
                let (taken, other) = if when_true {
                    ("consequence", "alternative")
                } else {
                    ("alternative", "consequence")
                };
                spans.extend(field_span(taken));
                // The branch that cannot complete leaves the variable in the rest of the block.
                if p.child_by_field_name(other)
                    .is_some_and(|o| cannot_complete(o, src))
                {
                    spans.extend(rest_of_block(p, src));
                }
                break;
            }
            "while_statement" | "for_statement" | "do_statement" if is("condition") => {
                if when_true && p.kind() != "do_statement" {
                    if p.kind() == "while_statement" {
                        spans.extend(field_span("body"));
                    } else {
                        spans.push(Span {
                            start_byte: cur.end_byte(),
                            start_line: cur.end_position().row + 1,
                            end_byte: p.end_byte(),
                            end_line: p.end_position().row + 1,
                        });
                    }
                } else if !when_true && !breaks_out(p, None, src) {
                    spans.extend(rest_of_block(p, src));
                }
                break;
            }
            _ => break,
        }
        cur = p;
    }
    spans
}

pub struct JavaLayer;

impl LanguageLayer for JavaLayer {
    fn id(&self) -> LangId {
        LangId::Java
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["java"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_java::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::Java);
        let empty_bounds = HashMap::new();
        walk(
            tree.root_node(),
            source,
            None,
            None,
            &empty_bounds,
            &mut facts,
        );
        facts
    }
}

fn extract_java_type_bounds(
    node: Node<'_>,
    src: &[u8],
    parent: &HashMap<String, String>,
) -> HashMap<String, String> {
    let mut bounds = parent.clone();
    let mut tps_node = node.child_by_field_name("type_parameters");
    if tps_node.is_none() {
        let mut cursor = node.walk();
        for ch in node.named_children(&mut cursor) {
            if ch.kind() == "type_parameters" {
                tps_node = Some(ch);
                break;
            }
        }
    }
    let Some(tps) = tps_node else {
        return bounds;
    };
    let mut tcur = tps.walk();
    for tp in tps.named_children(&mut tcur) {
        if tp.kind() != "type_parameter" {
            continue;
        }
        let mut param_name = None;
        let mut bound_type = None;
        let mut pcur = tp.walk();
        for sub in tp.named_children(&mut pcur) {
            match sub.kind() {
                "type_identifier" | "identifier" if param_name.is_none() => {
                    param_name = Some(node_text(sub, src).trim().to_string());
                }
                "type_bound" => {
                    let mut bcur = sub.walk();
                    if let Some(first) = sub.named_children(&mut bcur).next() {
                        let norm = normalize_type_name(node_text(first, src));
                        if !norm.is_empty() {
                            bound_type = Some(norm);
                        }
                    }
                }
                _ => {}
            }
        }
        if let (Some(p), Some(b)) = (param_name, bound_type) {
            bounds.insert(p, b);
        }
    }
    bounds
}

/// JLS 8.1.8: the class a file without a package declares implicitly, by a `main` method outside
/// any class; `javac` names it after the file.
fn implicit_class(program: Node<'_>, src: &[u8], path: &Path) -> Option<String> {
    let top = named(program);
    let main = top.iter().any(|n| {
        n.kind() == "method_declaration"
            && (n.child_by_field_name("name")).is_some_and(|m| node_text(m, src) == "main")
    });
    (main && !top.iter().any(|n| n.kind() == "package_declaration"))
        .then(|| path.file_stem()?.to_str().map(str::to_string))
        .flatten()
}

fn walk(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    type_bounds: &HashMap<String, String>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "program" => {
            let implicit = implicit_class(node, src, &facts.path);
            for child in named(node) {
                walk(child, src, implicit.as_deref(), cur_sym, type_bounds, facts);
            }
            return;
        }
        "import_declaration" => {
            let mut cursor = node.walk();
            let is_static = node.children(&mut cursor).any(|k| k.kind() == "static");
            let text = node_text(node, src)
                .trim_start_matches("import")
                .trim()
                .trim_start_matches("static")
                .trim()
                .trim_end_matches(';')
                .trim();
            if let Some(owner_path) = is_static.then(|| text.strip_suffix(".*")).flatten() {
                if !owner_path.is_empty() {
                    let short = owner_path
                        .rsplit('.')
                        .next()
                        .unwrap_or(owner_path)
                        .to_string();
                    facts.imports.push(Import {
                        local_name: short.clone(),
                        original_name: short,
                        module_path: format!("{}{owner_path}", crate::lang::csharp::STATIC_USING),
                    });
                }
            } else if !text.is_empty() && !text.ends_with(".*") {
                let short = text.rsplit('.').next().unwrap_or(text).to_string();
                facts.imports.push(Import {
                    local_name: short.clone(),
                    original_name: short,
                    module_path: text.to_string(),
                });
            }
            return;
        }
        "class_declaration"
        | "interface_declaration"
        | "enum_declaration"
        | "record_declaration"
        | "annotation_type_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let kind = match node.kind() {
                // `@interface` is an interface in Java.
                "interface_declaration" | "annotation_type_declaration" => TypeKind::Interface,
                "enum_declaration" => TypeKind::Enum,
                _ => TypeKind::Class,
            };

            let mut supertypes = Vec::new();
            // Not `permits`: a sealed type lists its subtypes there, not its supertypes.
            for field in ["superclass", "interfaces", "super_interfaces"] {
                if let Some(sup_node) = node.child_by_field_name(field) {
                    collect_type_names(sup_node, src, &mut supertypes);
                }
            }
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if matches!(
                    child.kind(),
                    "superclass" | "super_interfaces" | "extends_interfaces"
                ) {
                    collect_type_names(child, src, &mut supertypes);
                }
            }
            if let Some(permits) = node.child_by_field_name("permits") {
                for list in named(permits) {
                    if list.kind() == "type_list" {
                        for t in named(list) {
                            push_type_use(facts, t, src, None, Some(&type_name), "permits");
                        }
                    }
                }
            }

            let class_bounds = extract_java_type_bounds(node, src, type_bounds);
            record_generics(node, src, &type_name, facts);

            let mut fields = Vec::new();
            if let Some(body) = node.child_by_field_name("body") {
                let mut bcursor = body.walk();
                for member in body.named_children(&mut bcursor) {
                    if matches!(member.kind(), "field_declaration" | "constant_declaration") {
                        extract_fields(member, src, &class_bounds, &mut fields);
                    }
                }
                // Enum constants are static fields of the enum's own type (`Color.RED.label()`).
                if kind == TypeKind::Enum {
                    for c in named(body)
                        .into_iter()
                        .filter(|c| c.kind() == "enum_constant")
                    {
                        if let Some(n) = c.child_by_field_name("name") {
                            fields.push(FieldDef {
                                init: None,
                                name: node_text(n, src).to_string(),
                                type_ref: Some(TypeRef::from_raw(&type_name)),
                                span: node_span(c),
                            });
                        }
                        // 8.9.1: a constant runs the enum's constructor.
                        facts.calls.push(CallSite {
                            type_args: Vec::new(),
                            ref_args: 0,
                            callee_name: type_name.clone(),
                            receiver: None,
                            args: c
                                .child_by_field_name("arguments")
                                .map(|a| parse_args(a, src))
                                .unwrap_or_default(),
                            enclosing_symbol: None,
                            enclosing_type: Some(type_name.clone()),
                            line: c.start_position().row + 1,
                            byte_offset: c.start_byte(),
                        });
                    }
                }
                // Record components act as fields too.
                if let Some(params) = node.child_by_field_name("parameters") {
                    for p in extract_params(params, src, &class_bounds) {
                        fields.push(FieldDef {
                            init: None,
                            name: p.name,
                            type_ref: p.type_ref,
                            span: node_span(params),
                        });
                    }
                }
            }

            facts.types.push(TypeDef {
                name: type_name.clone(),
                kind,
                supertypes,
                fields,
                span: node_span(node),
                schema: None,
            });
            // 8.10.3: each component without an explicit accessor gets one.
            if node.kind() == "record_declaration"
                && let Some(params) = node.child_by_field_name("parameters")
            {
                let explicit: Vec<&str> = node
                    .child_by_field_name("body")
                    .into_iter()
                    .flat_map(named)
                    .filter(|m| {
                        m.kind() == "method_declaration"
                            && named_child_count(m.child_by_field_name("parameters")) == 0
                    })
                    .filter_map(|m| m.child_by_field_name("name"))
                    .map(|n| node_text(n, src))
                    .collect();
                for fp in named(params)
                    .into_iter()
                    .filter(|c| c.kind() == "formal_parameter")
                {
                    let (Some(name_node), Some(type_node)) = (
                        fp.child_by_field_name("name"),
                        fp.child_by_field_name("type"),
                    ) else {
                        continue;
                    };
                    let name = node_text(name_node, src);
                    if explicit.contains(&name) {
                        continue;
                    }
                    let ty = node_text(type_node, src).trim();
                    facts.symbols.push(SymbolDef {
                        name: name.to_string(),
                        owner_type: Some(type_name.clone()),
                        trait_name: None,
                        kind: SymbolKind::Method,
                        params: Vec::new(),
                        return_type: Some(resolve_bounded_type_ref(ty, &class_bounds)),
                        signature: format!("{ty} {name}()"),
                        span: node_span(fp),
                        locals: Vec::new(),
                        decl: Decl {
                            modifiers: MOD_PUBLIC,
                            ..Default::default()
                        },
                    });
                }
            }

            // Annotations of the type itself (`@Marker(value = "x") class A`).
            let mut parts = |kinds: &[&str], ty: Option<&str>, sym| {
                walk_parts(node, kinds, src, (ty, sym), &class_bounds, facts);
            };
            parts(&["modifiers"], cur_type, cur_sym);
            parts(TYPE_HEADER, Some(&type_name), None);
            if let Some(body) = node.child_by_field_name("body") {
                let mut bcursor = body.walk();
                for child in body.named_children(&mut bcursor) {
                    walk(child, src, Some(&type_name), None, &class_bounds, facts);
                }
            }
            if matches!(node.kind(), "class_declaration" | "record_declaration") {
                lombok_members(node, src, &type_name, &class_bounds, facts);
            }
            return;
        }
        // Annotation elements (`String[] alternate() default {};`) are bodiless methods.
        "method_declaration"
        | "constructor_declaration"
        | "compact_constructor_declaration"
        | "annotation_type_element_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let sym_bounds = extract_java_type_bounds(node, src, type_bounds);
            let kind = if matches!(
                node.kind(),
                "constructor_declaration" | "compact_constructor_declaration"
            ) {
                SymbolKind::Constructor
            } else {
                SymbolKind::Method
            };
            let return_type = if kind == SymbolKind::Constructor {
                cur_type.map(TypeRef::from_raw)
            } else {
                node.child_by_field_name("type")
                    .map(|n| resolve_bounded_type_ref(node_text(n, src), &sym_bounds))
            };
            let params_node = node.child_by_field_name("parameters").or_else(|| {
                (node.kind() == "compact_constructor_declaration")
                    .then(|| node.parent()?.parent()?.child_by_field_name("parameters"))
                    .flatten()
            });
            let params = params_node
                .map(|p| extract_params(p, src, &sym_bounds))
                .unwrap_or_default();
            let body = node.child_by_field_name("body");
            let sig = compact_signature(src, node, body.map(|b| b.start_byte()));
            let sym_idx = facts.symbols.len();
            let mut modifiers = if body.is_none() { MOD_NO_BODY } else { 0 };
            for m in named(node).into_iter().filter(|c| c.kind() == "modifiers") {
                let mut c = m.walk();
                for k in m.children(&mut c) {
                    modifiers |= match k.kind() {
                        "public" => MOD_PUBLIC,
                        "protected" => MOD_PROTECTED,
                        "private" => MOD_PRIVATE,
                        "static" => MOD_STATIC,
                        "default" => MOD_DEFAULT,
                        _ => 0,
                    };
                }
            }
            let written = params_node
                .map(|p| extract_params(p, src, &HashMap::new()))
                .unwrap_or_default();
            if let Some(tps) = node.child_by_field_name("type_parameters") {
                for tp in named(tps)
                    .into_iter()
                    .filter(|t| t.kind() == "type_parameter")
                {
                    let Some(tp_name) = named(tp)
                        .into_iter()
                        .find(|c| matches!(c.kind(), "type_identifier" | "identifier"))
                        .map(|c| node_text(c, src).trim().to_string())
                    else {
                        continue;
                    };
                    let list: Vec<String> = named(tp)
                        .into_iter()
                        .filter(|c| c.kind() == "type_bound")
                        .flat_map(named)
                        .map(|b| normalize_type_name(node_text(b, src)))
                        .filter(|s| !s.is_empty())
                        .collect();
                    if list.len() >= 2 {
                        for (w, p) in written.iter().zip(&params) {
                            if w.type_ref.as_ref().is_some_and(|t| t.base == tp_name) {
                                facts.generics.cs_constraints.push((
                                    sym_idx,
                                    p.name.clone(),
                                    list.clone(),
                                ));
                            }
                        }
                        facts.generics.cs_constraints.push((sym_idx, tp_name, list));
                    }
                }
            }
            let decl = Decl {
                modifiers,
                type_params: decl_type_params(node.child_by_field_name("type_parameters"), src),
                written_params: written_params(&written),
                written_return: (node.child_by_field_name("type"))
                    .map(|t| node_text(t, src).to_string())
                    .filter(|t| return_type.as_ref().is_some_and(|r| r.raw != *t)),
                on_field: false,
            };
            facts.symbols.push(SymbolDef {
                name,
                owner_type: cur_type.map(str::to_string),
                trait_name: None,
                kind,
                params,
                return_type,
                signature: sig,
                span: node_span(node),
                locals: Vec::new(),
                decl,
            });
            // Annotations on the method and its parameters (`@GetMapping(value = "/x")`).
            let mut parts = |kinds: &[&str], sym| {
                walk_parts(node, kinds, src, (cur_type, sym), &sym_bounds, facts);
            };
            parts(&["modifiers"], cur_sym);
            parts(&["formal_parameters"], cur_sym);
            parts(&["type_parameters", "throws"], Some(sym_idx));
            if let Some(b) = body {
                walk(b, src, cur_type, Some(sym_idx), &sym_bounds, facts);
            }
            return;
        }
        "lambda_expression" => {
            if let Some(sym_idx) = cur_sym
                && let Some(params_node) = node.child_by_field_name("parameters")
            {
                let scope_span = node_span(node);
                let decl_byte = node.start_byte();
                for p in extract_params(params_node, src, type_bounds) {
                    if !p.name.is_empty()
                        && let Some(tr) = p.type_ref
                        && tr.raw.trim() != "var"
                    {
                        facts.symbols[sym_idx].locals.push(LocalBinding {
                            name: p.name,
                            decl_byte,
                            scope_span,
                            source: TypeSource::Explicit(tr),
                        });
                    }
                }
            }
        }
        // `for (Storage s : all)`, `try (Storage t = ...)`, `o instanceof Storage m`.
        "enhanced_for_statement" | "resource" | "instanceof_expression" => {
            if node.kind() == "instanceof_expression"
                && let Some(right) = node.child_by_field_name("right")
            {
                push_type_use(facts, right, src, cur_sym, cur_type, "instanceof");
            }
            // `try (Scope s = ...) { }` closes `s` at its end: an implicit `s.close()`.
            if node.kind() == "resource"
                && let Some(name) = node.child_by_field_name("name")
            {
                facts.calls.push(CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: "close".to_string(),
                    receiver: Some(ReceiverExpr::Ident(node_text(name, src).to_string())),
                    args: Vec::new(),
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line: name.start_position().row + 1,
                    byte_offset: name.end_byte(),
                });
            }
            let ty = node
                .child_by_field_name(if node.kind() == "instanceof_expression" {
                    "right"
                } else {
                    "type"
                })
                .map(|t| node_text(t, src).trim())
                .filter(|t| *t != "var");
            let resource_scope = || {
                // The loop / try statement, resources included.
                let mut scope = node;
                while let Some(p) = scope.parent() {
                    scope = p;
                    if matches!(
                        p.kind(),
                        "enhanced_for_statement" | "try_with_resources_statement"
                    ) {
                        break;
                    }
                }
                node_span(scope)
            };
            if let (Some(sym_idx), Some(ty), Some(name)) =
                (cur_sym, ty, node.child_by_field_name("name"))
            {
                if node.kind() == "instanceof_expression" {
                    push_scoped(
                        facts,
                        sym_idx,
                        node_text(name, src),
                        resolve_bounded_type_ref(ty, type_bounds),
                        pattern_scopes(node, src),
                    );
                } else {
                    facts.symbols[sym_idx].locals.push(LocalBinding {
                        name: node_text(name, src).to_string(),
                        decl_byte: node.start_byte(),
                        scope_span: resource_scope(),
                        source: TypeSource::Explicit(resolve_bounded_type_ref(ty, type_bounds)),
                    });
                }
            } else if node.kind() == "resource"
                && let (Some(sym_idx), Some(name), Some(value)) = (
                    cur_sym,
                    node.child_by_field_name("name"),
                    node.child_by_field_name("value"),
                )
                && let Some(source) = infer_expr_source(value, src)
            {
                // `try (var r = ...)`
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(name, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: resource_scope(),
                    source,
                });
            } else if node.kind() == "enhanced_for_statement"
                && let (Some(sym_idx), Some(name), Some(value)) = (
                    cur_sym,
                    node.child_by_field_name("name"),
                    node.child_by_field_name("value"),
                )
                && let Some(recv) = parse_receiver(value, src)
            {
                // `for (var s : all)`
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(name, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: node_span(node),
                    source: TypeSource::ElementOf(recv),
                });
            }
        }
        "local_variable_declaration" => {
            if let Some(sym_idx) = cur_sym {
                extract_local(node, src, Some(sym_idx), type_bounds, facts);
                // `Consumer<User> c = u -> u.greet()`: the interface's type arguments type the
                // lambda's parameters.
                let ty = node
                    .child_by_field_name("type")
                    .map(|t| node_text(t, src))
                    .unwrap_or_default();
                let lambda = node
                    .child_by_field_name("declarator")
                    .and_then(|d| d.child_by_field_name("value"))
                    .filter(|v| v.kind() == "lambda_expression");
                if let (Some(lambda), Some((base, args))) = (lambda, ty.split_once('<'))
                    && matches!(
                        base.trim(),
                        "Consumer"
                            | "Predicate"
                            | "Function"
                            | "UnaryOperator"
                            | "BiConsumer"
                            | "BiFunction"
                            | "BiPredicate"
                            | "BinaryOperator"
                    )
                {
                    let args = split_top_level(args.trim_end().trim_end_matches('>'), ',');
                    let unary = matches!(base.trim(), "UnaryOperator" | "BinaryOperator");
                    for (i, p) in lambda_param_names(lambda, src).into_iter().enumerate() {
                        let Some(arg) = args.get(if unary { 0 } else { i }) else {
                            continue;
                        };
                        facts.symbols[sym_idx].locals.push(LocalBinding {
                            name: p,
                            decl_byte: lambda.start_byte(),
                            scope_span: node_span(lambda),
                            source: TypeSource::Explicit(resolve_bounded_type_ref(
                                arg.trim(),
                                type_bounds,
                            )),
                        });
                    }
                } else if let Some(lambda) = lambda
                    && !ty.trim().is_empty()
                    && ty.trim() != "var"
                {
                    let fn_type = ty.trim().to_string();
                    for (i, p) in lambda_param_names(lambda, src).into_iter().enumerate() {
                        facts.symbols[sym_idx].locals.push(LocalBinding {
                            name: p,
                            decl_byte: lambda.start_byte(),
                            scope_span: node_span(lambda),
                            source: TypeSource::FnParam {
                                fn_type: fn_type.clone(),
                                index: i,
                            },
                        });
                    }
                }
            } else if let Some(prog) = node.parent().filter(|p| p.kind() == "program") {
                // JLS 7.3, 8.1.8: a top-level declaration of an implicitly declared class is its
                // field.
                let ty = node
                    .child_by_field_name("type")
                    .map(|t| node_text(t, src).trim())
                    .unwrap_or("");
                if !ty.is_empty() && ty != "var" {
                    let scope_span = node_span(prog);
                    let mut cursor = node.walk();
                    for child in node.named_children(&mut cursor) {
                        if child.kind() != "variable_declarator" {
                            continue;
                        }
                        if let Some(name_node) = child.child_by_field_name("name") {
                            facts.top_locals.push(LocalBinding {
                                name: node_text(name_node, src).to_string(),
                                decl_byte: 0,
                                scope_span,
                                source: TypeSource::Explicit(resolve_bounded_type_ref(
                                    ty,
                                    type_bounds,
                                )),
                            });
                        }
                    }
                }
            } else {
                // `static { Properties p = load(); p.getProperty(..) }`: an initializer block's
                // locals, scoped to their block.
                extract_local(node, src, None, type_bounds, facts);
            }
        }
        // `case Circle c -> c.area()`: the binding lives in its own arm, so arms binding the
        // same name to other types do not collide.
        "type_pattern" => {
            let parts = named(node);
            if let (Some(sym_idx), Some(&ty), Some(&name)) = (cur_sym, parts.first(), parts.last())
                && name.kind() == "identifier"
                && parts.len() == 2
            {
                let arm = std::iter::successors(node.parent(), |p| p.parent())
                    .take(4)
                    .find(|p| matches!(p.kind(), "switch_rule" | "switch_block_statement_group"));
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(name, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: arm.map_or_else(|| find_enclosing_scope(node), node_span),
                    source: TypeSource::Explicit(resolve_bounded_type_ref(
                        node_text(ty, src).trim(),
                        type_bounds,
                    )),
                });
            }
        }
        // `case Pt(C1 p, int k)`, `o instanceof Pt(C1 q, int k)`: a component binding.
        // shortcut: `var` components are skipped (their type is the record component's);
        // upgrade with the record accessor types.
        "record_pattern_component" => {
            let parts = named(node);
            if let (Some(sym_idx), Some(&ty), Some(&name)) = (cur_sym, parts.first(), parts.last())
                && name.kind() == "identifier"
                && parts.len() == 2
                && node_text(ty, src).trim() != "var"
            {
                let owner = std::iter::successors(node.parent(), |p| p.parent()).find(|p| {
                    !matches!(
                        p.kind(),
                        "record_pattern_body" | "record_pattern" | "pattern"
                    )
                });
                let ty_ref = resolve_bounded_type_ref(node_text(ty, src).trim(), type_bounds);
                let name = node_text(name, src);
                match owner {
                    Some(o) if o.kind() == "instanceof_expression" => {
                        push_scoped(facts, sym_idx, name, ty_ref, pattern_scopes(o, src));
                    }
                    Some(o) if o.kind() == "switch_label" => {
                        if let Some(arm) = o.parent() {
                            facts.symbols[sym_idx].locals.push(LocalBinding {
                                name: name.to_string(),
                                decl_byte: node.start_byte(),
                                scope_span: node_span(arm),
                                source: TypeSource::Explicit(ty_ref),
                            });
                        }
                    }
                    _ => {}
                }
            }
        }
        // `Storage::save`, `this::save`, `s::save`; `Storage::new` constructs.
        "method_reference" => {
            let parts = named(node);
            if let (Some(&first), Some(&last)) = (parts.first(), parts.last()) {
                if node_text(node, src).trim_end().ends_with("::new") {
                    facts.calls.extend(constructor_call(
                        node,
                        Some(first),
                        Vec::new(),
                        src,
                        cur_type,
                        cur_sym,
                    ));
                } else if parts.len() >= 2 && last.kind() == "identifier" {
                    // `Outer.Inner::get`: a capitalised last segment is a nested type, not a field.
                    // shortcut: naming convention only; a field named like a type misreads.
                    let receiver = method_ref_receiver(first, src);
                    facts
                        .method_refs
                        .push(method_ref(node, last, receiver, src, cur_type, cur_sym));
                }
            }
        }
        // `this(n)` / `super(n)`: a call of the own or base constructor.
        "explicit_constructor_invocation" => {
            let class = std::iter::successors(node.parent(), |n| n.parent()).find(|n| {
                matches!(
                    n.kind(),
                    "class_declaration" | "enum_declaration" | "record_declaration"
                )
            });
            let target = match node.child_by_field_name("constructor").map(|c| c.kind()) {
                Some("super") => class
                    .and_then(|c| c.child_by_field_name("superclass"))
                    .and_then(|s| s.named_child(0)),
                _ => class.and_then(|c| c.child_by_field_name("name")),
            };
            let args = node
                .child_by_field_name("arguments")
                .map(|a| parse_args(a, src))
                .unwrap_or_default();
            facts
                .calls
                .extend(constructor_call(node, target, args, src, cur_type, cur_sym));
        }
        // `catch (Err e)`; a multi-catch `catch (A | B e)` stays untyped: `e` is their common
        // supertype, which neither alternative names.
        "catch_formal_parameter" => {
            let ty = named(node)
                .into_iter()
                .find(|c| c.kind() == "catch_type")
                .filter(|t| t.named_child_count() == 1)
                .and_then(|t| t.named_child(0));
            if let (Some(sym_idx), Some(ty), Some(name)) =
                (cur_sym, ty, node.child_by_field_name("name"))
            {
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(name, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: node.parent().map_or_else(|| node_span(node), node_span),
                    source: TypeSource::Explicit(resolve_bounded_type_ref(
                        node_text(ty, src),
                        type_bounds,
                    )),
                });
            }
        }
        // `@Marker(value = "x")` sets the annotation element `Marker.value`.
        "annotation" | "marker_annotation" => {
            // `@PreAuthorize(..)`, `@TransactionalWrite`: the annotation is used, like `new X()`.
            if let Some(name) = node.child_by_field_name("name") {
                facts.calls.extend(constructor_call(
                    node,
                    Some(name),
                    Vec::new(),
                    src,
                    cur_type,
                    cur_sym,
                ));
            }
            if let (Some(owner), Some(args)) = (
                node.child_by_field_name("name"),
                node.child_by_field_name("arguments"),
            ) {
                let owner = ReceiverExpr::Cast(normalize_type_name(node_text(owner, src)));
                let items = named(args);
                // `@Marker(a = 1)` sets `a`; the shorthand `@Marker("x")` sets `value`.
                let keys: Vec<(String, Node<'_>)> =
                    if items.iter().any(|p| p.kind() == "element_value_pair") {
                        items
                            .iter()
                            .filter(|p| p.kind() == "element_value_pair")
                            .filter_map(|p| p.child_by_field_name("key"))
                            .map(|k| (node_text(k, src).to_string(), k))
                            .collect()
                    } else {
                        items
                            .first()
                            .map(|v| ("value".to_string(), *v))
                            .into_iter()
                            .collect()
                    };
                for (callee_name, at) in keys {
                    facts.calls.push(CallSite {
                        type_args: Vec::new(),
                        ref_args: 0,
                        callee_name,
                        receiver: Some(owner.clone()),
                        args: Vec::new(),
                        enclosing_symbol: cur_sym,
                        enclosing_type: cur_type.map(str::to_string),
                        line: at.start_position().row + 1,
                        byte_offset: at.start_byte(),
                    });
                }
            }
        }
        "object_creation_expression" => {
            let args = node
                .child_by_field_name("arguments")
                .map(|a| parse_args(a, src))
                .unwrap_or_default();
            let ty = node.child_by_field_name("type");
            facts
                .calls
                .extend(constructor_call(node, ty, args, src, cur_type, cur_sym));
            // `new SpanExporter() { ... }`: its methods belong to `Outer$1`, a subtype of
            // `SpanExporter`, and not to the enclosing class.
            if let Some(body) = named(node).into_iter().find(|c| c.kind() == "class_body") {
                let anon = next_anon_name(cur_type.unwrap_or_default(), facts);
                let base = ty.map(|t| normalize_type_name(node_text(t, src)));
                let mut fields = Vec::new();
                for member in named(body)
                    .into_iter()
                    .filter(|m| m.kind() == "field_declaration")
                {
                    extract_fields(member, src, type_bounds, &mut fields);
                }
                facts.types.push(TypeDef {
                    name: anon.clone(),
                    kind: TypeKind::Class,
                    supertypes: base.iter().cloned().collect(),
                    fields,
                    span: node_span(body),
                    schema: None,
                });
                if let Some(base) = base {
                    facts.generics.supers.push((anon.clone(), base, Vec::new()));
                }
                if let Some(a) = node.child_by_field_name("arguments") {
                    walk(a, src, cur_type, cur_sym, type_bounds, facts);
                }
                for member in named(body) {
                    walk(member, src, Some(&anon), None, type_bounds, facts);
                }
                return;
            }
        }
        "method_invocation" => {
            if let Some(name_node) = node.child_by_field_name("name") {
                let callee = node_text(name_node, src).to_string();
                let object = node.child_by_field_name("object");
                let receiver = object
                    .and_then(|o| {
                        let inner = unwrap_parens(o);
                        if inner.kind() == "object_creation_expression"
                            && named(inner).into_iter().any(|c| c.kind() == "class_body")
                        {
                            Some(ReceiverExpr::Constructed(next_anon_name(
                                cur_type.unwrap_or_default(),
                                facts,
                            )))
                        } else if o.kind() != "super"
                            && named(node).into_iter().any(|c| c.kind() == "super")
                        {
                            // `T.super.m()`: the grammar puts `super` beside `object`.
                            Some(ReceiverExpr::Ident(format!(
                                "{}.super",
                                normalize_type_name(node_text(o, src))
                            )))
                        } else {
                            parse_receiver(o, src)
                        }
                    })
                    .or_else(|| {
                        (!declared_around(node, &callee, src))
                            .then(|| static_import_owner(&callee, facts))
                            .flatten()
                            .map(ReceiverExpr::Ident)
                    })
                    .or_else(|| cur_type.map(|_| ReceiverExpr::This));
                if let (Some(sym_idx), Some(recv), Some(args)) =
                    (cur_sym, &receiver, node.child_by_field_name("arguments"))
                {
                    let args = named(args);
                    for (i, &lambda) in args
                        .iter()
                        .enumerate()
                        .filter(|(_, a)| a.kind() == "lambda_expression")
                    {
                        let params = lambda_param_names(lambda, src);
                        let mut locals = if object.is_some() {
                            element_lambda_locals(&callee, recv, lambda, &params)
                        } else {
                            Vec::new()
                        };
                        // `emit(k, builder -> ...)` of `emit(String, Consumer<Builder>)`.
                        if locals.is_empty() {
                            locals = callback_param_locals(
                                Some(recv),
                                &callee,
                                args.len(),
                                i,
                                lambda,
                                &params,
                            );
                        }
                        facts.symbols[sym_idx].locals.extend(locals);
                    }
                }
                let args = node
                    .child_by_field_name("arguments")
                    .map(|a| parse_args(a, src))
                    .unwrap_or_default();
                let line = name_node.start_position().row + 1;
                facts.calls.push(CallSite {
                    type_args: written_type_args(node.child_by_field_name("type_arguments"), src),
                    ref_args: 0,
                    callee_name: callee,
                    receiver,
                    args,
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line,
                    byte_offset: node.start_byte(),
                });
            }
        }
        "class_literal" => {
            if let Some(t) = node.named_child(0) {
                push_type_use(facts, t, src, cur_sym, cur_type, "class literal");
            }
        }
        "type_identifier" | "identifier" => {
            written_type_use(node, src, cur_sym, cur_type, facts);
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, type_bounds, facts);
    }
}

/// What a type declaration writes before its body.
const TYPE_HEADER: &[&str] = &[
    "type_parameters",
    "superclass",
    "super_interfaces",
    "extends_interfaces",
];

/// Walks the children of `node` of `kinds`. (Apart from `walk`, whose stack frame a deep tree
/// repeats.)
fn walk_parts(
    node: Node<'_>,
    kinds: &[&str],
    src: &[u8],
    (cur_type, cur_sym): (Option<&str>, Option<usize>),
    type_bounds: &HashMap<String, String>,
    facts: &mut FileFacts,
) {
    for child in named(node) {
        if kinds.contains(&child.kind()) {
            walk(child, src, cur_type, cur_sym, type_bounds, facts);
        }
    }
}

fn written_type_use(
    leaf: Node<'_>,
    src: &[u8],
    cur_sym: Option<usize>,
    cur_type: Option<&str>,
    facts: &mut FileFacts,
) {
    if let Some((name, reason)) = type_use(leaf, src) {
        push_type_use(facts, name, src, cur_sym, cur_type, reason);
    }
}

/// A type name (`type_identifier`, or the `identifier` qualifying a member) written where no
/// field, parameter, local, call or supertype records it: the node naming the type, its own
/// qualifiers included, and what the row calls the use.
fn type_use<'t>(leaf: Node<'t>, src: &[u8]) -> Option<(Node<'t>, &'static str)> {
    // JLS 6.5.2: a name before a `.` may be a variable; by convention that is not capitalised.
    if !node_text(leaf, src).starts_with(char::is_uppercase) {
        return None;
    }
    // `p.Order.MAX`, `Order.State::valueOf`: the name ends where the leaf does.
    let (mut node, mut parent) = (leaf, leaf.parent()?);
    while matches!(parent.kind(), "field_access" | "scoped_type_identifier")
        && parent.end_byte() == leaf.end_byte()
    {
        (node, parent) = (parent, parent.parent()?);
    }
    if leaf.kind() == "identifier" {
        let first = parent.named_child(0) == Some(node);
        return match parent.kind() {
            "field_access" | "method_invocation" if first => Some((node, "static")),
            "method_reference" if first => Some((node, "method ref")),
            _ => None,
        };
    }
    // What the recorded name would lose: the outer type of `new Order.Line()`, the argument of
    // `new Box<Order>()`.
    let mut inner = None;
    let mut at = parent;
    loop {
        match at.kind() {
            "scoped_type_identifier" => inner = inner.or(Some("qualifier")),
            "type_arguments" => inner = inner.or(Some("type argument")),
            "generic_type" | "array_type" | "annotated_type" | "wildcard" | "type_list" => {}
            _ => break,
        }
        at = at.parent()?;
    }
    let reason = match at.kind() {
        "cast_expression" => "cast",
        "array_creation_expression" => "new array",
        "type_bound" => "bound",
        "throws" => "throws",
        "method_reference" => "method ref",
        "object_creation_expression"
        | "method_invocation"
        | "explicit_constructor_invocation"
        | "superclass"
        | "super_interfaces"
        | "extends_interfaces" => inner?,
        _ => return None,
    };
    Some((node, reason))
}

pub(super) fn push_type_use(
    facts: &mut FileFacts,
    t: Node<'_>,
    src: &[u8],
    cur_sym: Option<usize>,
    cur_type: Option<&str>,
    reason: &'static str,
) {
    let raw = node_text(t, src).trim();
    if raw.is_empty() {
        return;
    }
    let enclosing = cur_sym
        .and_then(|idx| facts.symbols.get(idx))
        .map(|s| s.qualified_name())
        .or_else(|| cur_type.map(str::to_string))
        .unwrap_or_else(|| "<top-level>".to_string());
    facts.type_uses.push(TypeUse {
        raw: raw.to_string(),
        line: t.start_position().row + 1,
        enclosing,
        reason,
    });
}

fn collect_type_names(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    match node.kind() {
        "type_identifier" | "identifier" | "scoped_type_identifier" => {
            let norm = normalize_type_name(node_text(node, src));
            if !norm.is_empty() && !out.contains(&norm) {
                out.push(norm);
            }
        }
        "generic_type" => {
            if let Some(first) = node.named_child(0) {
                collect_type_names(first, src, out);
            }
        }
        _ => {
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                collect_type_names(child, src, out);
            }
        }
    }
}

/// Annotations of a declaration (class, field, parameter, method): short name, text, span.
fn annotations(n: Node<'_>, src: &[u8]) -> Vec<(String, String, Span)> {
    named(n)
        .into_iter()
        .filter(|c| c.kind() == "modifiers")
        .flat_map(named)
        .filter(|a| matches!(a.kind(), "annotation" | "marker_annotation"))
        .map(|a| {
            let name = a
                .child_by_field_name("name")
                .map_or("", |x| node_text(x, src));
            let short = name.rsplit('.').next().unwrap_or(name).to_string();
            (short, node_text(a, src).to_string(), node_span(a))
        })
        .collect()
}

/// `@Builder(builderMethodName = "make")` -> `make`; a quoted value or a bare token.
fn annotation_arg(text: &str, key: &str) -> Option<String> {
    let flat: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    let at = flat.find(&format!("{key}="))? + key.len() + 1;
    let rest = &flat[at..];
    let value = match rest.strip_prefix('"') {
        Some(r) => r.split('"').next()?,
        None => rest.split([',', ')']).next()?,
    };
    (!value.is_empty()).then(|| value.to_string())
}

fn capitalized(s: &str) -> String {
    let mut c = s.chars();
    c.next()
        .map(|f| f.to_uppercase().chain(c).collect())
        .unwrap_or_default()
}

/// A builder Lombok writes for `@Builder` / `@SuperBuilder` on a class, record, constructor or
/// static method.
struct LombokBuilder {
    /// The class declaring `builder()` (and `toBuilder()`).
    owner: String,
    /// What `build()` returns.
    built: String,
    /// `@SuperBuilder`: the superclass, whose builder the new one extends (`None` without one).
    superbuilder: Option<Option<String>>,
    /// Builder fields: name, type, definition span.
    fields: Vec<(String, TypeRef, Span)>,
    /// The `@Builder` annotation and its text.
    span: Span,
    text: String,
}

fn lombok_symbol(
    name: String,
    owner: &str,
    params: Vec<ParamDef>,
    ret: &str,
    sig: String,
    span: Span,
) -> SymbolDef {
    SymbolDef {
        name,
        owner_type: Some(owner.to_string()),
        trait_name: None,
        kind: SymbolKind::Method,
        params,
        return_type: Some(TypeRef::from_raw(ret)),
        signature: format!("{sig} // lombok"),
        span,
        locals: Vec::new(),
        decl: Default::default(),
    }
}

fn one_param(name: &str, ty: &TypeRef) -> Vec<ParamDef> {
    vec![ParamDef {
        name: name.to_string(),
        type_ref: Some(ty.clone()),
        is_variadic: false,
        is_optional: false,
        mode: "",
    }]
}

/// A field (or record component) Lombok generates members for.
struct LombokField {
    name: String,
    ty: TypeRef,
    /// The declarator (`name = ..`), where a class-wide getter sits.
    span: Span,
    /// The whole declaration, where a field-level annotation's member sits.
    decl_span: Span,
    ann: Vec<(String, String, Span)>,
    is_final: bool,
    init: bool,
}

/// The builder type, its `builder()` / `toBuilder()` / `build()` and one setter per field.
/// `@SuperBuilder` builders are generic (`XBuilder<C, B>`, setters return `B`), with
/// `XBuilderImpl extends XBuilder<X, XBuilderImpl>` behind `builder()`, so an inherited
/// setter returns the subclass's builder and the chain goes on with its own setters.
fn push_builder(b: LombokBuilder, declared: &[String], facts: &mut FileFacts) {
    let arg = |k: &str| annotation_arg(&b.text, k);
    let builder = arg("builderClassName")
        .unwrap_or_else(|| format!("{}Builder", normalize_type_name(&b.built)));
    let method = arg("builderMethodName").unwrap_or_else(|| "builder".into());
    let build = arg("buildMethodName").unwrap_or_else(|| "build".into());
    let prefix = arg("setterPrefix").unwrap_or_default();
    let type_def = |name: &str, supertypes: Vec<String>| TypeDef {
        name: name.to_string(),
        kind: TypeKind::Class,
        supertypes,
        fields: Vec::new(),
        span: b.span,
        schema: None,
    };
    let (made, setter_ret, built) = match &b.superbuilder {
        Some(parent) => {
            let made = format!("{builder}Impl");
            let parent = parent.as_ref().map(|p| format!("{p}Builder"));
            facts
                .types
                .push(type_def(&builder, parent.iter().cloned().collect()));
            facts.types.push(type_def(&made, vec![builder.clone()]));
            let cb = vec!["C".to_string(), "B".to_string()];
            facts.generics.params.push((builder.clone(), cb.clone()));
            if let Some(p) = parent {
                facts.generics.supers.push((builder.clone(), p, cb));
            }
            facts.generics.supers.push((
                made.clone(),
                builder.clone(),
                vec![b.built.clone(), made.clone()],
            ));
            (made, "B".to_string(), "C".to_string())
        }
        None => {
            if !declared.contains(&builder) {
                facts.types.push(type_def(&builder, Vec::new()));
            }
            (builder.clone(), builder.clone(), b.built.clone())
        }
    };
    let sig = format!("static {made} {method}()");
    facts.symbols.push(lombok_symbol(
        method,
        &b.owner,
        Vec::new(),
        &made,
        sig,
        b.span,
    ));
    if arg("toBuilder").as_deref() == Some("true") {
        let sig = format!("{made} toBuilder()");
        facts.symbols.push(lombok_symbol(
            "toBuilder".into(),
            &b.owner,
            Vec::new(),
            &made,
            sig,
            b.span,
        ));
    }
    for (name, ty, span) in b.fields {
        let setter = if prefix.is_empty() {
            name.clone()
        } else {
            format!("{prefix}{}", capitalized(&name))
        };
        let sig = format!("{setter_ret} {setter}({} {name})", ty.raw);
        facts.symbols.push(lombok_symbol(
            setter,
            &builder,
            one_param(&name, &ty),
            &setter_ret,
            sig,
            span,
        ));
    }
    let sig = format!("{built} {build}()");
    facts.symbols.push(lombok_symbol(
        build,
        &builder,
        Vec::new(),
        &built,
        sig,
        b.span,
    ));
}

/// Lombok writes accessors and builders at compile time, so without these symbols a call chain
/// like `acc.getOwner().getName()` loses its type at `getOwner()` and `User::getName` finds
/// nothing. Covers `@Data/@Value/@Getter/@Setter/@With` (class or field), `@Accessors(chain,
/// fluent)`, `@Builder` (class, record, constructor, static method; `builderMethodName`,
/// `toBuilder`, `setterPrefix`) and `@SuperBuilder`. Definitions sit where javac puts them: a
/// getter or builder setter on its field, a class-wide setter or `@With` on the class's
/// annotation, `builder()` / `build()` on `@Builder`.
// shortcut: no `@Singular`, `@Accessors(prefix)` or `lombok.config` renames; `canEqual`,
// `equals`, `hashCode` and `toString` are left out (never resolved through).
fn lombok_members(
    node: Node<'_>,
    src: &[u8],
    type_name: &str,
    bounds: &HashMap<String, String>,
    facts: &mut FileFacts,
) {
    // `import lombok.*;` is not kept in `facts.imports`, so look at the text, once per source:
    // per class it made a file of n classes cost n^2.
    thread_local! {
        static MENTIONS_LOMBOK: Cell<(usize, usize, bool)> = const { Cell::new((0, 0, false)) };
    }
    let here = (src.as_ptr() as usize, src.len());
    let mentions = MENTIONS_LOMBOK.with(|c| {
        let (ptr, len, hit) = c.get();
        if (ptr, len) == here {
            return hit;
        }
        let hit = src.windows(6).any(|w| w == b"lombok");
        c.set((here.0, here.1, hit));
        hit
    });
    if !mentions {
        return;
    }
    let Some(body) = node.child_by_field_name("body") else {
        return;
    };
    let class_ann = annotations(node, src);
    let ann = |anns: &[(String, String, Span)], n: &str| {
        anns.iter()
            .find(|(a, _, _)| a == n)
            .map(|(_, t, s)| (t.clone(), *s))
    };
    // `@Slf4j` and friends add `private static final Logger log`.
    if let Some((log_ty, span)) = class_ann.iter().find_map(|(a, _, span)| {
        let ty = match a.as_str() {
            "Slf4j" | "XSlf4j" | "Log4j" | "Log4j2" | "Log" | "JBossLog" => "Logger",
            "CommonsLog" => "Log",
            "Flogger" => "FluentLogger",
            _ => return None,
        };
        Some((ty, *span))
    }) {
        let ty = TypeRef::from_raw(log_ty);
        if let Some(td) = facts.types.iter_mut().rev().find(|t| t.name == type_name)
            && !td.fields.iter().any(|f| f.name == "log")
        {
            td.fields.push(FieldDef {
                init: None,
                name: "log".to_string(),
                type_ref: Some(ty.clone()),
                span,
            });
            facts.symbols.push(SymbolDef {
                name: "log".to_string(),
                owner_type: Some(type_name.to_string()),
                trait_name: None,
                kind: SymbolKind::Variable,
                params: Vec::new(),
                return_type: Some(ty),
                signature: format!("private static final {log_ty} log // lombok"),
                span,
                locals: Vec::new(),
                decl: Default::default(),
            });
        }
    }
    // `@Getter(AccessLevel.NONE)` on a field switches the class-wide accessor off; a field's
    // own annotation is where its accessor is defined.
    let wanted = |class_wide: Option<Span>, field_ann: &[(String, String, Span)], n: &str| match ann(
        field_ann, n,
    ) {
        Some((t, _)) if t.contains("NONE") => None,
        Some(_) => Some(None),
        None => class_wide.map(Some),
    };
    let accessors = ann(&class_ann, "Accessors").map(|(t, _)| t.replace(' ', ""));
    // `@Accessors(fluent = true)` names accessors `x()` / `x(v)` and chains its setters.
    let fluent = accessors
        .as_ref()
        .is_some_and(|t| t.contains("fluent=true"));
    // `@Accessors(chain = true)`: setters return the object so `a.setX(1).setY(2)` keeps its type.
    let chain = fluent || accessors.as_ref().is_some_and(|t| t.contains("chain=true"));
    let class_span = |names: &[&str]| names.iter().find_map(|n| ann(&class_ann, n).map(|a| a.1));
    let class_get = class_span(&["Getter", "Data", "Value"]);
    let class_set = class_span(&["Setter", "Data"]);
    let class_with = class_span(&["With"]);
    let members = named(body);
    // Lombok skips a member the class already has: same name (any case) and parameter count.
    let declared = |kind: &str, name: &str, params: usize| {
        members.iter().any(|m| {
            m.kind() == kind
                && m.child_by_field_name("name")
                    .is_some_and(|n| node_text(n, src).eq_ignore_ascii_case(name))
                && (kind != "method_declaration"
                    || m.child_by_field_name("parameters")
                        .is_some_and(|p| named(p).len() == params))
        })
    };
    let declared_classes: Vec<String> = members
        .iter()
        .filter(|m| m.kind() == "class_declaration")
        .filter_map(|m| m.child_by_field_name("name"))
        .map(|n| node_text(n, src).to_string())
        .collect();
    let is_record = node.kind() == "record_declaration";
    let mut fields: Vec<LombokField> = Vec::new();
    if is_record && let Some(params) = node.child_by_field_name("parameters") {
        for p in named(params)
            .into_iter()
            .filter(|p| p.kind() == "formal_parameter")
        {
            let (Some(n), Some(t)) = (p.child_by_field_name("name"), p.child_by_field_name("type"))
            else {
                continue;
            };
            let span = node_span(p);
            fields.push(LombokField {
                name: node_text(n, src).to_string(),
                ty: resolve_bounded_type_ref(node_text(t, src), bounds),
                span,
                decl_span: span,
                ann: annotations(p, src),
                is_final: true,
                init: false,
            });
        }
    }
    for member in members.iter().filter(|m| m.kind() == "field_declaration") {
        let mods = named(*member)
            .into_iter()
            .find(|c| c.kind() == "modifiers")
            .map_or("", |m| node_text(m, src));
        if mods.split_whitespace().any(|w| w == "static") {
            continue;
        }
        let is_final =
            mods.split_whitespace().any(|w| w == "final") || ann(&class_ann, "Value").is_some();
        let field_ann = annotations(*member, src);
        let Some(t) = member.child_by_field_name("type") else {
            continue;
        };
        let ty = resolve_bounded_type_ref(node_text(t, src), bounds);
        for d in named(*member)
            .into_iter()
            .filter(|d| d.kind() == "variable_declarator")
        {
            if let Some(n) = d.child_by_field_name("name") {
                fields.push(LombokField {
                    name: node_text(n, src).to_string(),
                    ty: ty.clone(),
                    span: node_span(d),
                    decl_span: node_span(*member),
                    ann: field_ann.clone(),
                    is_final,
                    init: d.child_by_field_name("value").is_some(),
                });
            }
        }
    }
    let mut builder_fields = Vec::new();
    for LombokField {
        name,
        ty,
        span,
        decl_span,
        ann: field_ann,
        is_final,
        init,
    } in &fields
    {
        let is_bool = ty.raw == "boolean";
        let bean = match name.strip_prefix("is") {
            Some(r) if is_bool && r.starts_with(char::is_uppercase) => r.to_string(),
            _ => name.clone(),
        };
        // Fluent getters, and `boolean isActive`'s `isActive()`, keep the field name.
        let getter = if fluent || (is_bool && bean != *name) {
            name.clone()
        } else if is_bool {
            format!("is{}", capitalized(name))
        } else {
            format!("get{}", capitalized(name))
        };
        if !is_record
            && let Some(at) = wanted(class_get, field_ann, "Getter")
            && !declared("method_declaration", &getter, 0)
        {
            let sig = format!("{} {getter}()", ty.raw);
            let at = if at.is_some() { *span } else { *decl_span };
            facts.symbols.push(lombok_symbol(
                getter,
                type_name,
                Vec::new(),
                &ty.raw,
                sig,
                at,
            ));
        }
        let setter = if fluent {
            name.clone()
        } else {
            format!("set{}", capitalized(&bean))
        };
        if !is_record
            && !is_final
            && let Some(at) = wanted(class_set, field_ann, "Setter")
            && !declared("method_declaration", &setter, 1)
        {
            let ret = if chain { type_name } else { "void" };
            let sig = format!("{ret} {setter}({} {name})", ty.raw);
            facts.symbols.push(lombok_symbol(
                setter,
                type_name,
                one_param(name, ty),
                ret,
                sig,
                at.unwrap_or(*decl_span),
            ));
        }
        let with = format!("with{}", capitalized(&bean));
        if let Some(at) = wanted(class_with, field_ann, "With")
            && !declared("method_declaration", &with, 1)
        {
            let sig = format!("{type_name} {with}({} {name})", ty.raw);
            facts.symbols.push(lombok_symbol(
                with,
                type_name,
                one_param(name, ty),
                type_name,
                sig,
                at.unwrap_or(*decl_span),
            ));
        }
        // An initialized final field is not set by the builder.
        if !(*is_final && *init) {
            builder_fields.push((name.clone(), ty.clone(), *span));
        }
    }
    let superclass = node
        .child_by_field_name("superclass")
        .and_then(|s| s.named_child(0))
        .map(|t| normalize_type_name(node_text(t, src)));
    for (kind, sup) in [("Builder", false), ("SuperBuilder", true)] {
        if let Some((text, span)) = ann(&class_ann, kind)
            && !declared("method_declaration", "builder", 0)
        {
            let b = LombokBuilder {
                owner: type_name.to_string(),
                built: type_name.to_string(),
                superbuilder: sup.then(|| superclass.clone()),
                fields: std::mem::take(&mut builder_fields),
                span,
                text,
            };
            push_builder(b, &declared_classes, facts);
        }
    }
    // `@Builder` on a constructor builds the class, on a static method its return type; the
    // parameters are the builder's fields.
    for m in &members {
        let Some((text, span)) = ann(&annotations(*m, src), "Builder") else {
            continue;
        };
        let built = match m.kind() {
            "constructor_declaration" => type_name.to_string(),
            "method_declaration" => match m.child_by_field_name("type") {
                Some(t) => node_text(t, src).to_string(),
                None => continue,
            },
            _ => continue,
        };
        let fields = m
            .child_by_field_name("parameters")
            .map(|ps| {
                named(ps)
                    .into_iter()
                    .filter(|p| p.kind() == "formal_parameter")
                    .filter_map(|p| {
                        let n = p.child_by_field_name("name")?;
                        let t = p.child_by_field_name("type")?;
                        Some((
                            node_text(n, src).to_string(),
                            resolve_bounded_type_ref(node_text(t, src), bounds),
                            node_span(p),
                        ))
                    })
                    .collect()
            })
            .unwrap_or_default();
        let b = LombokBuilder {
            owner: type_name.to_string(),
            built,
            superbuilder: None,
            fields,
            span,
            text,
        };
        push_builder(b, &declared_classes, facts);
    }
}

/// `class BaseService<T, ID>` and `extends BaseService<User, Long>`, so an inherited method's
/// `T` can be read as `User` (see `FileFacts::generics`).
fn record_generics(node: Node<'_>, src: &[u8], type_name: &str, facts: &mut FileFacts) {
    if let Some(tp) = node.child_by_field_name("type_parameters") {
        let names: Vec<String> = named(tp)
            .into_iter()
            .filter(|c| c.kind() == "type_parameter")
            .filter_map(|c| named(c).into_iter().next())
            .map(|n| node_text(n, src).to_string())
            .collect();
        if !names.is_empty() {
            facts.generics.params.push((type_name.to_string(), names));
        }
    }
    fn supers(n: Node<'_>, src: &[u8], out: &mut Vec<(String, Vec<String>)>) {
        match n.kind() {
            "generic_type" => {
                let base = named(n)
                    .into_iter()
                    .find(|c| matches!(c.kind(), "type_identifier" | "scoped_type_identifier"));
                let args = named(n)
                    .into_iter()
                    .find(|c| c.kind() == "type_arguments")
                    .map(|a| {
                        named(a)
                            .into_iter()
                            .map(|t| node_text(t, src).to_string())
                            .collect()
                    })
                    .unwrap_or_default();
                if let Some(b) = base {
                    out.push((normalize_type_name(node_text(b, src)), args));
                }
            }
            "type_identifier" | "scoped_type_identifier" => {
                out.push((normalize_type_name(node_text(n, src)), Vec::new()));
            }
            _ => named(n).into_iter().for_each(|c| supers(c, src, out)),
        }
    }
    let mut found = Vec::new();
    for c in named(node) {
        if matches!(
            c.kind(),
            "superclass" | "super_interfaces" | "extends_interfaces"
        ) {
            supers(c, src, &mut found);
        }
    }
    for (sup, args) in found {
        let entry = (type_name.to_string(), sup, args);
        if !facts.generics.supers.contains(&entry) {
            facts.generics.supers.push(entry);
        }
    }
}

fn extract_fields(
    node: Node<'_>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
    fields: &mut Vec<FieldDef>,
) {
    let type_ref = node
        .child_by_field_name("type")
        .map(|t| resolve_bounded_type_ref(node_text(t, src), type_bounds));
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "variable_declarator"
            && let Some(name_node) = child.child_by_field_name("name")
        {
            fields.push(FieldDef {
                init: None,
                name: node_text(name_node, src).to_string(),
                type_ref: type_ref.clone(),
                span: node_span(child),
            });
        }
    }
}

fn extract_params(
    params_node: Node<'_>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = params_node.walk();
    for child in params_node.named_children(&mut cursor) {
        match child.kind() {
            "formal_parameter" => {
                let name = child
                    .child_by_field_name("name")
                    .map(|n| node_text(n, src).to_string())
                    .unwrap_or_default();
                let type_ref = child
                    .child_by_field_name("type")
                    .map(|t| resolve_bounded_type_ref(node_text(t, src), type_bounds));
                out.push(ParamDef {
                    mode: "",
                    name,
                    type_ref,
                    is_variadic: false,
                    is_optional: false,
                });
            }
            "spread_parameter" => {
                let mut type_ref = None;
                let mut name = String::new();
                let mut pcur = child.walk();
                for sub in child.named_children(&mut pcur) {
                    if sub.kind() == "variable_declarator" {
                        if let Some(n) = sub.child_by_field_name("name") {
                            name = node_text(n, src).to_string();
                        }
                    } else if type_ref.is_none() {
                        type_ref = Some(resolve_bounded_type_ref(node_text(sub, src), type_bounds));
                    }
                }
                out.push(ParamDef {
                    mode: "",
                    name,
                    type_ref,
                    is_variadic: true,
                    is_optional: false,
                });
            }
            _ => {}
        }
    }
    out
}

/// The locals a declaration makes, for the symbol around it; `None` is an initializer block
/// (`static { .. }`), which belongs to no symbol.
fn extract_local(
    node: Node<'_>,
    src: &[u8],
    sym_idx: Option<usize>,
    type_bounds: &HashMap<String, String>,
    facts: &mut FileFacts,
) {
    let type_str = node
        .child_by_field_name("type")
        .map(|t| node_text(t, src).trim())
        .unwrap_or("");
    let scope_span = find_enclosing_scope(node);
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "variable_declarator" {
            continue;
        }
        let Some(name_node) = child.child_by_field_name("name") else {
            continue;
        };
        let name = node_text(name_node, src).to_string();
        let source = if !type_str.is_empty() && type_str != "var" {
            TypeSource::Explicit(resolve_bounded_type_ref(type_str, type_bounds))
        } else if let Some(val) = child.child_by_field_name("value") {
            match infer_expr_source(val, src) {
                Some(s) => s,
                None => continue,
            }
        } else {
            continue;
        };
        let binding = LocalBinding {
            name,
            decl_byte: child.start_byte(),
            scope_span,
            source,
        };
        match sym_idx {
            Some(i) => facts.symbols[i].locals.push(binding),
            None => facts.top_locals.push(binding),
        }
    }
}

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_parens(node);
    match node.kind() {
        "object_creation_expression" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Constructed(node_text(t, src).trim().to_string())),
        "method_invocation" => {
            match typed_factory(node, src) {
                Some(Factory::Class(t)) => {
                    return Some(TypeSource::Explicit(TypeRef::from_raw(&t)));
                }
                Some(Factory::Wrap(inner)) => return infer_expr_source(inner, src),
                None => {}
            }
            if let Some(r) = mapped_by_reference(node, src).or_else(|| {
                parse_receiver(node, src).filter(|r| matches!(r, ReceiverExpr::Lookup { .. }))
            }) {
                return Some(TypeSource::Receiver(r));
            }
            let method = node_text(node.child_by_field_name("name")?, src).to_string();
            let receiver = node
                .child_by_field_name("object")
                .and_then(|o| parse_receiver(o, src));
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            Some(TypeSource::CallReturn {
                receiver,
                method,
                arg_count,
            })
        }
        "field_access" => {
            let obj = node.child_by_field_name("object")?;
            let field = node.child_by_field_name("field")?;
            Some(TypeSource::FieldAccess {
                receiver: parse_receiver(obj, src)?,
                field: node_text(field, src).to_string(),
            })
        }
        "identifier" => Some(TypeSource::Alias(node_text(node, src).to_string())),
        // `c ? new Foo() : foo`: `var` takes the type both branches share; one only when they
        // agree.
        "ternary_expression" => {
            let branch = |f: &str| {
                node.child_by_field_name(f)
                    .and_then(|n| infer_expr_source(n, src))
                    .unwrap_or(TypeSource::Opaque)
            };
            Some(TypeSource::either(
                branch("consequence"),
                branch("alternative"),
            ))
        }
        // 15.28.1: a switch expression's type is the type its results share.
        "switch_expression" => {
            let mut results = Vec::new();
            switch_results(node.child_by_field_name("body")?, &mut results);
            results
                .into_iter()
                .map(|r| infer_expr_source(r, src).unwrap_or(TypeSource::Opaque))
                .reduce(TypeSource::either)
        }
        "cast_expression" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Explicit(TypeRef::from_raw(node_text(t, src)))),
        _ => parse_literal(node).map(TypeSource::Literal),
    }
}

fn switch_results<'t>(n: Node<'t>, out: &mut Vec<Node<'t>>) {
    let mut cursor = n.walk();
    for child in n.named_children(&mut cursor) {
        match child.kind() {
            "switch_rule" => {
                let mut rc = child.walk();
                for part in child.named_children(&mut rc) {
                    if part.kind() == "expression_statement" {
                        if let Some(expr) = part.named_child(0) {
                            out.push(expr);
                        }
                    } else if part.kind() == "block" {
                        switch_results(part, out);
                    }
                }
            }
            "yield_statement" => {
                if let Some(expr) = child.named_child(0) {
                    out.push(expr);
                }
            }
            "switch_expression" | "lambda_expression" | "class_body" => {}
            _ => switch_results(child, out),
        }
    }
}

fn parse_receiver(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    memo_receiver(node, src, 0, || parse_receiver_uncached(node, src))
}

fn parse_receiver_uncached(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let Some(_link) = receiver_link() else {
        return Some(ReceiverExpr::Unknown);
    };
    let node = unwrap_parens(node);
    match node.kind() {
        "this" => Some(ReceiverExpr::This),
        "cast_expression" => node
            .child_by_field_name("type")
            .map(|t| ReceiverExpr::Cast(normalize_type_name(node_text(t, src)))),
        // `arr[0].save()`: arrays unwrap to their element type.
        // 15.10.3: one index into a one-dimension `new T[] {..}` yields `T`; reject multi-dim.
        "array_access" => {
            let arr = unwrap_parens(node.child_by_field_name("array")?);
            if arr.kind() == "array_creation_expression" {
                let mut cursor = arr.walk();
                let dims: usize = arr
                    .children_by_field_name("dimensions", &mut cursor)
                    .map(|d| {
                        if d.kind() == "dimensions" {
                            node_text(d, src).matches('[').count()
                        } else {
                            1
                        }
                    })
                    .sum();
                if dims != 1 {
                    return None;
                }
                return arr
                    .child_by_field_name("type")
                    .map(|t| ReceiverExpr::Constructed(written_type(t, src)));
            }
            parse_receiver(arr, src)
        }
        // 15.25: a reference conditional has the type its operands share.
        "ternary_expression" => Some(ReceiverExpr::Either(
            Arc::new(parse_receiver(
                node.child_by_field_name("consequence")?,
                src,
            )?),
            Arc::new(parse_receiver(
                node.child_by_field_name("alternative")?,
                src,
            )?),
        )),
        // 15.26: `(y = e).m()` has the variable's type.
        "assignment_expression" => parse_receiver(node.child_by_field_name("left")?, src),
        "identifier" => Some(ReceiverExpr::Ident(node_text(node, src).to_string())),
        "super" => Some(ReceiverExpr::Ident("super".to_string())),
        // `"[0]".repeat(n)`, `Foo.class.getName()`: library types, never the enclosing class.
        "string_literal" | "text_block" => Some(ReceiverExpr::Cast("String".to_string())),
        "class_literal" => Some(ReceiverExpr::Cast("Class".to_string())),
        "object_creation_expression" => node
            .child_by_field_name("type")
            .map(|t| ReceiverExpr::Constructed(written_type(t, src))),
        // `Outer.this.m()` is the enclosing instance; `Iface.super.m()` the interface's default.
        "field_access"
            if node
                .child_by_field_name("field")
                .is_some_and(|f| matches!(f.kind(), "this" | "super")) =>
        {
            let outer = node.child_by_field_name("object")?;
            Some(ReceiverExpr::Cast(normalize_type_name(node_text(
                outer, src,
            ))))
        }
        "field_access" => {
            let mut root = node;
            while root.kind() == "field_access"
                && root
                    .child_by_field_name("field")
                    .is_some_and(|f| !matches!(f.kind(), "this" | "super"))
                && let Some(obj) = root.child_by_field_name("object")
            {
                root = unwrap_parens(obj);
            }
            // `Outer.this.repo.save()`, `make().repo.save()`: a field of a computed value.
            if !matches!(root.kind(), "identifier" | "this") {
                let obj = node.child_by_field_name("object")?;
                let field = node_text(node.child_by_field_name("field")?, src);
                return Some(ReceiverExpr::Field(
                    Arc::new(parse_receiver(obj, src)?),
                    field.to_string(),
                ));
            }
            let mut chain = Vec::new();
            collect_field_chain(node, src, &mut chain);
            if chain.is_empty() {
                None
            } else {
                Some(ReceiverExpr::FieldChain(chain))
            }
        }
        "method_invocation" => {
            if let Some(mapped) = mapped_by_reference(node, src) {
                return Some(mapped);
            }
            match typed_factory(node, src) {
                Some(Factory::Class(t)) => return Some(ReceiverExpr::Cast(t)),
                Some(Factory::Wrap(inner)) => return parse_receiver(inner, src),
                None => {}
            }
            let method = node_text(node.child_by_field_name("name")?, src).to_string();
            let receiver = node
                .child_by_field_name("object")
                .and_then(|o| parse_receiver(o, src))
                .map(Arc::new);
            let args = node.child_by_field_name("arguments");
            let arg_count = named_child_count(args);
            // `Main.<C2>id(x)`: written type arguments, kept with their brackets.
            if let Some(ta) = node.child_by_field_name("type_arguments") {
                return Some(ReceiverExpr::Lookup {
                    receiver,
                    method,
                    arg_count,
                    class: node_text(ta, src).to_string(),
                });
            }
            // `fetch(key, Foo.class)`: a repo method `<T> T fetch(String, Class<T>)` returns a Foo;
            // the resolver checks the declaration.
            let mut literals = args
                .map(named)
                .unwrap_or_default()
                .into_iter()
                .filter(|a| a.kind() == "class_literal");
            Some(match (literals.next(), literals.next()) {
                (Some(lit), None) => ReceiverExpr::Lookup {
                    receiver,
                    method,
                    arg_count,
                    class: normalize_type_name(node_text(lit.named_child(0)?, src)),
                },
                _ => ReceiverExpr::CallChain {
                    receiver,
                    method,
                    arg_count,
                },
            })
        }
        _ => None,
    }
}

/// The object of `obj::m` / `Outer.Inner::m` as a receiver.
fn method_ref_receiver(first: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let qualified_type = (first.kind() == "field_access")
        .then(|| first.child_by_field_name("field"))
        .flatten()
        .map(|f| node_text(f, src))
        .filter(|f| f.starts_with(|c: char| c.is_uppercase()));
    match first.kind() {
        "this" => Some(ReceiverExpr::This),
        // The qualifier stays: `shop.shipping.Invoice::total` tells same-named types apart.
        _ if qualified_type.is_some() => {
            Some(ReceiverExpr::Ident(node_text(first, src).to_string()))
        }
        "identifier"
        | "field_access"
        | "method_invocation"
        | "object_creation_expression"
        | "parenthesized_expression"
        | "cast_expression" => parse_receiver(first, src),
        _ => Some(ReceiverExpr::Ident(normalize_type_name(node_text(
            first, src,
        )))),
    }
}

/// `s.map(svc::load)`, `s.flatMap(Foo::getBar)`, `s.map(Foo::new)`: what the reference returns,
/// which the mapped stream or `Optional` holds.
fn mapped_by_reference(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let method = node_text(node.child_by_field_name("name")?, src);
    if !matches!(
        method,
        "map" | "flatMap" | "flatMapMany" | "concatMap" | "flatMapSequential" | "mapNotNull"
    ) {
        return None;
    }
    let [arg] = named(node.child_by_field_name("arguments")?)[..] else {
        return None;
    };
    if arg.kind() == "lambda_expression" {
        return mapped_by_lambda(node, arg, method, src);
    }
    if arg.kind() != "method_reference" {
        return None;
    }
    let parts = named(arg);
    let (first, last) = (*parts.first()?, *parts.last()?);
    if node_text(arg, src).trim_end().ends_with("::new") {
        return Some(ReceiverExpr::Constructed(written_type(first, src)));
    }
    if parts.len() < 2 || last.kind() != "identifier" {
        return None;
    }
    let receiver = method_ref_receiver(first, src);
    // shortcut: `Type::m` is read as an unbound getter (no argument), `obj::m` as taking the
    // element; a static `Type::parse(x)` misses its overload.
    let arg_count = usize::from(
        !matches!(&receiver, Some(ReceiverExpr::Ident(n)) if n.starts_with(char::is_uppercase)),
    );
    Some(ReceiverExpr::CallChain {
        receiver: receiver.map(Arc::new),
        method: node_text(last, src).to_string(),
        arg_count,
    })
}

/// `opt.map(u -> u.getAddress())`: see [`project_element`]. Once the shape matches, the object is
/// parsed here and only here: a caller parsing it again would double the cost per link.
fn mapped_by_lambda(
    node: Node<'_>,
    lambda: Node<'_>,
    method: &str,
    src: &[u8],
) -> Option<ReceiverExpr> {
    let params = lambda.child_by_field_name("parameters")?;
    let param = match params.kind() {
        "identifier" => params,
        _ => match named(params)[..] {
            [p] if p.kind() == "identifier" => p,
            [p] => p.child_by_field_name("name")?,
            _ => return None,
        },
    };
    let body = lambda
        .child_by_field_name("body")
        .filter(|b| b.kind() != "block")?;
    let object = node.child_by_field_name("object")?;
    let base = parse_receiver(object, src);
    let projected = base
        .as_ref()
        .and_then(|b| project_element(b, node_text(param, src), parse_receiver(body, src)?));
    Some(projected.unwrap_or(ReceiverExpr::CallChain {
        receiver: base.map(Arc::new),
        method: method.to_string(),
        arg_count: 1,
    }))
}

enum Factory<'a> {
    /// `mock(Storage.class)`, `ctx.getBean(Storage.class)`: an instance of the class literal.
    Class(String),
    /// `Optional.ofNullable(s)`, `List.of(s)`: a container of `s`, which this resolver treats
    /// as `s` itself (containers unwrap to their element).
    Wrap(Node<'a>),
}

fn typed_factory<'a>(node: Node<'a>, src: &[u8]) -> Option<Factory<'a>> {
    let method = node_text(node.child_by_field_name("name")?, src);
    let first = named(node.child_by_field_name("arguments")?)
        .into_iter()
        .next()?;
    // `Class<T>` argument that fixes the result type: `mapper.readValue(json, User.class)`,
    // `rest.getForObject(url, User.class)`; `client.fetch(User.class, name)` is a `Lookup`.
    let args = named(node.child_by_field_name("arguments")?);
    let literal = if matches!(
        method,
        "readValue"
            | "convertValue"
            | "treeToValue"
            | "getForObject"
            | "postForObject"
            | "patchForObject"
            | "jsonToObject"
    ) {
        args.iter().find(|a| a.kind() == "class_literal")
    } else if matches!(
        method,
        "mock" | "spy" | "getBean" | "getInstance" | "cast" | "getRequiredBean" | "getBeansOfType"
    ) {
        args.first().filter(|a| a.kind() == "class_literal")
    } else {
        None
    };
    if let Some(lit) = literal {
        let ty = lit.named_child(0)?;
        return Some(Factory::Class(normalize_type_name(node_text(ty, src))));
    }
    let object_node = node.child_by_field_name("object");
    // Mockito: `verify(m).run()`, `verify(m, times(2)).run()`, `spy(real).run()`; a user-defined
    // `Jwt.verify(token)` is not one, hence the qualifier check.
    let mockito = match object_node {
        // The kind first: the text of a long chain's object costs its whole length per link.
        Some(o) => {
            o.kind() == "identifier" && matches!(node_text(o, src), "Mockito" | "BDDMockito")
        }
        // A bare `verify(x)` is Mockito's only when the file mentions it.
        None => src.windows(7).any(|w| w == b"mockito"),
    };
    if mockito && matches!(method, "verify" | "spy") && first.kind() != "class_literal" {
        return Some(Factory::Wrap(first));
    }
    // `doReturn(v).when(m).run()`, `doNothing().when(m).run()`: the stubbing call hands back `m`.
    if method == "when"
        && object_node.is_some_and(|o| {
            o.kind() == "method_invocation"
                && o.child_by_field_name("name")
                    .is_some_and(|n| node_text(n, src).starts_with("do"))
        })
    {
        return Some(Factory::Wrap(first));
    }
    let object = object_node.filter(|o| o.kind() == "identifier")?;
    let object = node_text(object, src);
    let wraps = matches!(
        object,
        "Optional"
            | "Stream"
            | "List"
            | "Set"
            | "Arrays"
            | "Collections"
            | "Mono"
            | "Flux"
            | "CompletableFuture"
    ) && matches!(
        method,
        "of" | "ofNullable"
            | "asList"
            | "singletonList"
            | "singleton"
            | "just"
            | "justOrEmpty"
            | "completedFuture"
    );
    wraps.then_some(Factory::Wrap(first))
}

/// The name `walk` gives the next anonymous class body in `outer`: `Outer$1`, `Outer$2`, ..
fn next_anon_name(outer: &str, facts: &FileFacts) -> String {
    let prefix = format!("{outer}$");
    format!(
        "{prefix}{}",
        facts
            .types
            .iter()
            .filter(|t| t.name.starts_with(&prefix))
            .count()
            + 1
    )
}

/// JLS 15.12.1: a method `name` declared by a class around `node` shadows a static import.
// shortcut: inherited members are not seen here (the resolver's `This` lookup has them only
// when no static import named the call); upgrade if `import static` of an inherited name shows up.
fn declared_around(node: Node<'_>, name: &str, src: &[u8]) -> bool {
    std::iter::successors(node.parent(), |p| p.parent())
        .filter(|p| {
            matches!(
                p.kind(),
                "class_body" | "interface_body" | "enum_body_declarations"
            )
        })
        .flat_map(named)
        .any(|m| {
            m.kind() == "method_declaration"
                && m.child_by_field_name("name")
                    .is_some_and(|n| node_text(n, src) == name)
        })
}

/// `helper(1)` brought in by `import static app.Util.helper;` is a static call on `Util`.
fn static_import_owner(callee: &str, facts: &FileFacts) -> Option<String> {
    let import = facts.imports.iter().find(|i| i.local_name == callee)?;
    let mut segs = import.module_path.rsplit('.');
    segs.next();
    segs.next()
        .filter(|owner| owner.starts_with(|c: char| c.is_uppercase()))
        .map(str::to_string)
}

/// Untyped or `var` lambda parameters: `s -> ...`, `(a, b) -> ...`, `(var a) -> ...`.
fn lambda_param_names(lambda: Node<'_>, src: &[u8]) -> Vec<String> {
    match lambda.child_by_field_name("parameters") {
        Some(p) if p.kind() == "identifier" => vec![node_text(p, src).to_string()],
        Some(p) if p.kind() == "inferred_parameters" => named(p)
            .into_iter()
            .map(|n| node_text(n, src).to_string())
            .collect(),
        Some(p) if p.kind() == "formal_parameters" => named(p)
            .into_iter()
            .filter(|c| {
                c.kind() == "formal_parameter"
                    && c.child_by_field_name("type")
                        .is_none_or(|t| node_text(t, src).trim() == "var")
            })
            .filter_map(|c| c.child_by_field_name("name"))
            .map(|n| node_text(n, src).to_string())
            .collect(),
        _ => Vec::new(),
    }
}

fn collect_field_chain(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let node = unwrap_parens(node);
    match node.kind() {
        "this" => out.push("this".to_string()),
        "identifier" => out.push(node_text(node, src).to_string()),
        "field_access" => {
            if let Some(obj) = node.child_by_field_name("object") {
                collect_field_chain(obj, src, out);
            }
            if let Some(field) = node.child_by_field_name("field") {
                out.push(node_text(field, src).to_string());
            }
        }
        _ => {}
    }
}

fn parse_args(args_node: Node<'_>, src: &[u8]) -> Vec<ArgExpr> {
    let mut out = Vec::new();
    let mut cursor = args_node.walk();
    for child in args_node.named_children(&mut cursor) {
        let arg = unwrap_parens(child);
        let parsed = match arg.kind() {
            "identifier" => ArgExpr::Ident(node_text(arg, src).to_string()),
            "class_literal" => ArgExpr::Constructed("Class".to_string()),
            "object_creation_expression" => arg
                .child_by_field_name("type")
                .map(|t| ArgExpr::Constructed(written_type(t, src)))
                .unwrap_or(ArgExpr::Unknown),
            "method_invocation" => {
                if let Some(name_node) = arg.child_by_field_name("name") {
                    ArgExpr::Call {
                        receiver: arg
                            .child_by_field_name("object")
                            .and_then(|o| parse_receiver(o, src))
                            .map(Arc::new),
                        method: node_text(name_node, src).to_string(),
                        arg_count: named_child_count(arg.child_by_field_name("arguments")),
                    }
                } else {
                    ArgExpr::Unknown
                }
            }
            _ => parse_literal(arg).map_or(ArgExpr::Unknown, ArgExpr::Literal),
        };
        out.push(parsed);
    }
    out
}

fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    match node.kind() {
        "decimal_integer_literal"
        | "hex_integer_literal"
        | "octal_integer_literal"
        | "binary_integer_literal" => Some(PrimitiveType::Int),
        "decimal_floating_point_literal" | "hex_floating_point_literal" => {
            Some(PrimitiveType::Float)
        }
        "string_literal" | "text_block" => Some(PrimitiveType::String),
        "true" | "false" => Some(PrimitiveType::Bool),
        "character_literal" => Some(PrimitiveType::Char),
        "null_literal" => Some(PrimitiveType::Null),
        _ => None,
    }
}
