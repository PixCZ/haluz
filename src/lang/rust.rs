use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, Decl, FieldDef, FileFacts, Import, LangId, LocalBinding, MOD_BLANKET,
    MOD_CFG, MOD_NO_BODY, MOD_SELF, MOD_SELF_MUT, MOD_SELF_REF, ParamDef, PrimitiveType,
    ReceiverExpr, RustImplied, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    TypeUse, normalize_type_name, split_top_level,
};
use crate::lang::{
    COMPARATOR_METHODS, ELEMENT_LAMBDA_METHODS, LanguageLayer, callback_param_locals,
    compact_signature, decl_type_params, element_lambda_locals_in, find_enclosing_scope,
    memo_receiver, named, named_child_count, node_span, node_text, path_receiver, reassign,
    receiver_link, type_alias_import, unwrap_parens, written_type, written_type_args,
};
use crate::text::is_ident;

pub struct RustLayer;

impl LanguageLayer for RustLayer {
    fn id(&self) -> LangId {
        LangId::Rust
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["rs"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_rust::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::Rust);
        walk(
            tree.root_node(),
            source,
            None,
            None,
            None,
            &mut facts,
            &mut Vec::new(),
        );
        drop_identity_tries(&mut facts);
        expected_pass(tree.root_node(), source, &mut facts);
        expand_macros(tree.root_node(), source, &mut facts);
        fn_values(tree.root_node(), source, &mut facts, &mut Vec::new());
        facts
    }
}

/// `text` with `Self::N` and `<Self as Tr>::N` (whole words) replaced by the impl's `type N = T`.
fn subst_assoc(text: &str, tr: &str, assoc: &[(String, String)]) -> String {
    let is_id = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
    let mut out = text.to_string();
    for (n, t) in assoc {
        for pat in [format!("<Self as {tr}>::{n}"), format!("Self::{n}")] {
            let mut res = String::new();
            let mut last = 0;
            for (i, _) in out.match_indices(&pat) {
                let before = out[..i].chars().next_back();
                let after = out[i + pat.len()..].chars().next();
                if i < last || is_id(after) || before == Some(':') || is_id(before) {
                    continue;
                }
                res.push_str(&out[last..i]);
                res.push_str(t);
                last = i + pat.len();
            }
            res.push_str(&out[last..]);
            out = res;
        }
    }
    out
}

/// Aliases in an `impl`/trait body or a function body are scoped; only file or `mod` level counts.
fn rust_item_is_module_level(node: Node<'_>) -> bool {
    match node.parent() {
        None => true,
        Some(p) if p.kind() == "source_file" => true,
        Some(p) if p.kind() == "declaration_list" => {
            p.parent().is_some_and(|m| m.kind() == "mod_item")
        }
        Some(_) => false,
    }
}

/// `up`: the nodes the walk came through, nearest last (`Node::parent()` walks down from the root).
fn walk<'t>(
    node: Node<'t>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_trait: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
    up: &mut Vec<Node<'t>>,
) {
    match node.kind() {
        "use_declaration" => {
            if let Some(arg) = node.child_by_field_name("argument") {
                let from = facts.imports.len();
                extract_use(arg, src, "", &mut facts.imports);
                // Imports are the file's: `super::` inside an inline `mod tests { .. }` names
                // the file's own module, not its parent.
                let inline = std::iter::successors(node.parent(), |n| n.parent())
                    .filter(|n| n.kind() == "mod_item")
                    .count();
                for im in facts.imports.get_mut(from..).into_iter().flatten() {
                    im.module_path = file_relative(&im.module_path, inline);
                }
                let at = node.start_byte();
                let block = (up.last().filter(|p| p.kind() == "block"))
                    .map_or((0, usize::MAX), |p| (p.start_byte(), p.end_byte()));
                (facts.generics.rust_use_at)
                    .extend((from..facts.imports.len()).map(|i| (i, at, block)));
            }
            return;
        }
        // Associated types in an `impl`/trait body (`type Item = Order;`) are not file-wide aliases.
        "type_item" if rust_item_is_module_level(node) => {
            if let (Some(n), Some(t)) = (
                node.child_by_field_name("name"),
                node.child_by_field_name("type"),
            ) {
                type_alias_import(facts, node_text(n, src), node_text(t, src));
            }
        }
        "struct_item" | "union_item" | "enum_item" | "trait_item" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let kind = match node.kind() {
                "enum_item" => TypeKind::Enum,
                "trait_item" => TypeKind::Trait,
                _ => TypeKind::Struct,
            };
            // shortcut: a `where Self: Tr` clause is not read; add it when a set shows one.
            let supertypes: Vec<String> = match (kind, node.child_by_field_name("bounds")) {
                (TypeKind::Trait, Some(b)) => (named(b).into_iter())
                    .filter(|c| {
                        !matches!(
                            c.kind(),
                            "lifetime" | "removed_trait_bound" | "higher_ranked_trait_bound"
                        ) && !node_text(*c, src).starts_with('?')
                    })
                    .map(|c| normalize_type_name(node_text(c, src)))
                    .collect(),
                _ => Vec::new(),
            };
            let mut fields = Vec::new();
            let bounds = type_param_bounds(node, src, false);
            // `struct Ledger<S: Store>`: `S` of a `Ledger<MemoryStore>` is `MemoryStore`.
            if let Some(tp) = node.child_by_field_name("type_parameters") {
                let names: Vec<String> = (named(tp).into_iter())
                    .filter(|c| c.kind() == "type_parameter")
                    .filter_map(|c| c.child_by_field_name("name"))
                    .map(|n| node_text(n, src).to_string())
                    .collect();
                if !names.is_empty() {
                    facts.generics.params.push((name.clone(), names));
                }
            }
            if let Some(body) = node.child_by_field_name("body") {
                if body.kind() == "field_declaration_list" {
                    let mut bcur = body.walk();
                    for f in body.named_children(&mut bcur) {
                        if f.kind() == "field_declaration"
                            && let Some(fn_node) = f.child_by_field_name("name")
                        {
                            let type_ref = f
                                .child_by_field_name("type")
                                .map(|t| bounded_type(node_text(t, src), &bounds));
                            fields.push(FieldDef {
                                init: None,
                                name: node_text(fn_node, src).to_string(),
                                type_ref,
                                span: node_span(f),
                            });
                        }
                    }
                } else if body.kind() == "ordered_field_declaration_list" {
                    push_variant_fields(
                        body,
                        src,
                        &name,
                        None,
                        &bounds,
                        &mut facts.generics.variant_fields,
                    );
                } else if kind == TypeKind::Enum {
                    let mut bcur = body.walk();
                    for v in body.named_children(&mut bcur) {
                        if v.kind() == "enum_variant"
                            && let Some(vn) = v.child_by_field_name("name")
                        {
                            let vname = node_text(vn, src);
                            fields.push(FieldDef {
                                init: None,
                                name: vname.to_string(),
                                type_ref: None,
                                span: node_span(v),
                            });
                            if let Some(vbody) = v.child_by_field_name("body") {
                                push_variant_fields(
                                    vbody,
                                    src,
                                    &name,
                                    Some(vname),
                                    &bounds,
                                    &mut facts.generics.variant_fields,
                                );
                            }
                        }
                    }
                } else if kind == TypeKind::Trait {
                    let mut bcur = body.walk();
                    for member in body.named_children(&mut bcur) {
                        // `type Item;` and `const N: usize;` are members of the trait too.
                        if matches!(member.kind(), "associated_type" | "const_item")
                            && let Some(mn) = member.child_by_field_name("name")
                        {
                            fields.push(FieldDef {
                                init: None,
                                name: node_text(mn, src).to_string(),
                                type_ref: member
                                    .child_by_field_name("type")
                                    .map(|t| TypeRef::from_raw(node_text(t, src))),
                                span: node_span(member),
                            });
                        }
                        walk(member, src, Some(&name), Some(&name), None, facts, up);
                    }
                }
            }
            facts.types.push(TypeDef {
                name,
                kind,
                supertypes,
                fields,
                span: node_span(node),
                schema: None,
            });
            return;
        }
        "impl_item" => {
            let Some(type_node) = node.child_by_field_name("type") else {
                return;
            };
            let target_type = normalize_type_name(node_text(type_node, src));
            let trait_name = node
                .child_by_field_name("trait")
                .map(|t| normalize_type_name(node_text(t, src)));

            if let Some(tr) = &trait_name {
                if let Some(td) = facts.types.iter_mut().find(|t| t.name == target_type) {
                    if !td.supertypes.contains(tr) {
                        td.supertypes.push(tr.clone());
                    }
                } else {
                    facts.types.push(TypeDef {
                        name: target_type.clone(),
                        kind: TypeKind::Struct,
                        supertypes: vec![tr.clone()],
                        fields: Vec::new(),
                        span: node_span(node),
                        schema: None,
                    });
                }
            }

            if let Some(body) = node.child_by_field_name("body") {
                let from = facts.symbols.len();
                let mut assoc: Vec<(String, String)> = Vec::new();
                let mut bcur = body.walk();
                for member in body.named_children(&mut bcur) {
                    if let (Some(tr), "type_item") = (&trait_name, member.kind())
                        && let (Some(n), Some(t)) = (
                            member.child_by_field_name("name"),
                            member.child_by_field_name("type"),
                        )
                    {
                        let (n, t) = (node_text(n, src).to_string(), written_type(t, src));
                        (facts.generics.rust_assoc).push((
                            target_type.clone(),
                            tr.clone(),
                            n.clone(),
                            t.clone(),
                        ));
                        assoc.push((n, t));
                    }
                    walk(
                        member,
                        src,
                        Some(&target_type),
                        trait_name.as_deref(),
                        None,
                        facts,
                        up,
                    );
                }
                // `Option<Self::Item>` in this impl's signatures is `Option<Order>`.
                if let (Some(tr), false) = (&trait_name, assoc.is_empty()) {
                    for s in &mut facts.symbols[from..] {
                        let fix = |t: &mut TypeRef| {
                            let new = subst_assoc(&t.raw, tr, &assoc);
                            if new != t.raw {
                                *t = TypeRef::from_raw(&new);
                            }
                        };
                        s.return_type.iter_mut().for_each(fix);
                        s.params
                            .iter_mut()
                            .filter_map(|p| p.type_ref.as_mut())
                            .for_each(fix);
                    }
                }
            }
            return;
        }
        "function_item" | "function_signature_item" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let kind = if in_test_code(node, src) {
                SymbolKind::Test
            } else if cur_type.is_some() {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            };
            let bounds = type_param_bounds(node, src, false);
            let mut params = node
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src))
                .unwrap_or_default();
            // Read before `bounded_type` rewrites `i: I` to its bound.
            let tps: Vec<String> =
                decl_type_params(node.child_by_field_name("type_parameters"), src)
                    .into_iter()
                    .map(|(n, _)| n)
                    .collect();
            let ret = node.child_by_field_name("return_type");
            if let Some((p, n)) = ret.and_then(|r| proj_ret(node_text(r, src), &tps)) {
                let at = params.iter().position(|a| {
                    a.type_ref.as_ref().is_some_and(|t| {
                        let t = t.raw.trim().trim_start_matches('&').trim_start();
                        t.strip_prefix("mut ").unwrap_or(t).trim() == p
                    })
                });
                (facts.generics.rust_proj).push((facts.symbols.len(), at, n.to_string()));
            }
            // `f: F` with `F: Fn(&Order)`: the parameter's type is the callable bound.
            for p in &mut params {
                if let Some(t) = &p.type_ref {
                    p.type_ref = Some(bounded_type(&t.raw, &bounds));
                }
            }
            // A returned `S` stays a parameter: the caller's `Ledger<MemoryStore>` decides it.
            let return_type = node
                .child_by_field_name("return_type")
                .map(|t| TypeRef::from_raw(node_text(t, src)));
            let body = node.child_by_field_name("body");
            let sig = compact_signature(src, node, body.map(|b| b.start_byte()));
            let sym_idx = facts.symbols.len();
            if specialised_impl(node, src) {
                facts.generics.rust_spec.push(sym_idx);
            }
            if let Some(unbounded) = for_all(node, src) {
                facts.generics.rust_for_all.push((sym_idx, unbounded));
            }
            for (p, b) in bounds.iter().filter(|(_, b)| !b.starts_with("Fn")) {
                (facts.generics.sym_bounds).push((sym_idx, p.clone(), b.clone()));
            }
            facts.symbols.push(SymbolDef {
                name,
                owner_type: cur_type.map(str::to_string),
                trait_name: cur_trait.map(str::to_string),
                kind,
                params,
                return_type,
                signature: sig,
                span: node_span(node),
                locals: Vec::new(),
                decl: Decl {
                    modifiers: fn_modifiers(node, src) | blanket_bit(node, cur_type, src),
                    type_params: decl_type_params(node.child_by_field_name("type_parameters"), src),
                    ..Default::default()
                },
            });
            if let Some(b) = body {
                bind_params(node, b, src, cur_type, sym_idx, facts);
                up.push(node);
                // `Config { limit, .. }: &Config` uses the type and its field.
                for p in node.child_by_field_name("parameters").map_or(vec![], named) {
                    if let Some(pat) = p.child_by_field_name("pattern") {
                        walk(pat, src, cur_type, cur_trait, Some(sym_idx), facts, up);
                    }
                }
                walk(b, src, cur_type, cur_trait, Some(sym_idx), facts, up);
                up.pop();
            }
            return;
        }
        "closure_expression" => {
            if let Some(sym_idx) = cur_sym
                && let Some(params_node) = node.child_by_field_name("parameters")
            {
                let scope_span = node_span(node);
                let decl_byte = node.start_byte();
                for p in extract_params(params_node, src) {
                    if !p.name.is_empty()
                        && let Some(tr) = p.type_ref
                    {
                        facts.symbols[sym_idx].locals.push(LocalBinding {
                            name: p.name,
                            decl_byte,
                            scope_span,
                            source: TypeSource::Explicit(tr),
                        });
                    }
                }
                bind_params(node, node, src, cur_type, sym_idx, facts);
            }
        }
        "const_item" | "static_item" => {
            let field = |f| Some(node_text(node.child_by_field_name(f)?, src));
            if let (Some(name), Some(ty)) = (field("name"), field("type")) {
                let of = |scope| LocalBinding {
                    name: name.to_string(),
                    decl_byte: 0,
                    scope_span: node_span(scope),
                    source: TypeSource::Explicit(TypeRef::from_raw(ty)),
                };
                match (cur_sym, node.parent()) {
                    (Some(i), Some(block)) => facts.symbols[i].locals.push(of(block)),
                    (None, Some(root)) if rust_item_is_module_level(node) => {
                        facts.top_locals.push(of(root));
                    }
                    _ => {}
                }
            }
        }
        "let_declaration" => {
            if let Some(sym_idx) = cur_sym {
                extract_let(node, src, cur_type, sym_idx, facts);
            }
        }
        // `found = Some(it)`: what the variable holds from here, or may hold past a branch.
        "assignment_expression" => {
            if let (Some(sym_idx), Some(left), Some(right)) = (
                cur_sym,
                node.child_by_field_name("left"),
                node.child_by_field_name("right"),
            ) && left.kind() == "identifier"
            {
                let source = infer_expr_source(right, src).unwrap_or(TypeSource::Opaque);
                reassign(facts, sym_idx, node, node_text(left, src), source);
            }
        }
        // `for o in &orders` / `for o in orders.iter()`: `o` is an element of the collection.
        "for_expression" => {
            if let (Some(sym_idx), Some(pat), Some(value)) = (
                cur_sym,
                node.child_by_field_name("pattern"),
                node.child_by_field_name("value"),
            ) && let Some(recv) = parse_receiver(value, src)
            {
                // The loop variable is declared at the `for` byte, so `for o in o.items()` still
                // reads the outer `o`; both implied calls sit there too.
                let (at, line) = (node.start_byte(), node.start_position().row + 1);
                let next_recv = ReceiverExpr::CallChain {
                    receiver: Some(Arc::new(recv.clone())),
                    method: "into_iter".to_string(),
                    arg_count: 0,
                };
                let (scope, pos) = ((cur_sym, cur_type), (at, line));
                let into = ("into_iter", recv.clone());
                push_implied(facts, scope, pos, into, "IntoIterator", false);
                push_implied(facts, scope, pos, ("next", next_recv), "Iterator", false);
                let pat = if pat.kind() == "reference_pattern" {
                    pat.named_child(0).unwrap_or(pat)
                } else {
                    pat
                };
                let mut bound = Vec::new();
                bind_element(pat, &recv, cur_type, src, &facts.imports, &mut bound);
                let mut scope_span = node_span(node);
                if let Some(body) = node.child_by_field_name("body") {
                    scope_span.start_byte = body.start_byte();
                }
                for (name, source) in bound {
                    facts.symbols[sym_idx].locals.push(LocalBinding {
                        name,
                        decl_byte: at,
                        scope_span,
                        source,
                    });
                }
            }
        }
        "let_condition" => {
            if let (Some(sym_idx), Some(pat), Some(value)) = (
                cur_sym,
                node.child_by_field_name("pattern"),
                node.child_by_field_name("value"),
            ) {
                let value = unwrap_option_adapters(value, src);
                let source = infer_expr_source(value, src);
                let mut bindings = Vec::new();
                bind_pattern(
                    pat,
                    source,
                    cur_type,
                    src,
                    &facts.imports,
                    false,
                    &mut bindings,
                );
                if !bindings.is_empty() {
                    let scope = match node.parent() {
                        Some(p) if p.kind() == "if_expression" => {
                            p.child_by_field_name("consequence").unwrap_or(p)
                        }
                        Some(p) if p.kind() == "let_chain" => p.parent().unwrap_or(p),
                        Some(p) => p,
                        None => node,
                    };
                    let decl_byte = node.start_byte();
                    let mut scope_span = node_span(scope);
                    scope_span.start_byte = scope_span.start_byte.max(node.end_byte());
                    for (name, source) in bindings {
                        facts.symbols[sym_idx].locals.push(LocalBinding {
                            name,
                            decl_byte,
                            scope_span,
                            source,
                        });
                    }
                }
            }
        }
        "match_arm" => {
            if let Some(sym_idx) = cur_sym
                && let Some(mp) = node.child_by_field_name("pattern")
                && let Some(pat) = mp.named_child(0)
                && !matches!(pat.kind(), "let_condition" | "let_chain")
            {
                let scrutinee = node
                    .parent()
                    .filter(|p| p.kind() == "match_block")
                    .and_then(|p| p.parent())
                    .filter(|p| p.kind() == "match_expression")
                    .and_then(|p| p.child_by_field_name("value"))
                    .and_then(|v| infer_expr_source(v, src));
                let mut bindings = Vec::new();
                bind_pattern(
                    pat,
                    scrutinee,
                    cur_type,
                    src,
                    &facts.imports,
                    true,
                    &mut bindings,
                );
                let decl_byte = node.start_byte();
                let scope_span = node_span(node);
                for (name, source) in bindings {
                    facts.symbols[sym_idx].locals.push(LocalBinding {
                        name,
                        decl_byte,
                        scope_span,
                        source,
                    });
                }
            }
        }
        "call_expression" => {
            extract_call(node, src, cur_type, cur_sym, facts, up);
        }
        // `Genre::History` read or matched, `Event::Borrowed(d)`, `Event::Returned { .. }`: a use
        // of the variant (a call of a tuple one is the call's).
        "scoped_identifier" | "scoped_type_identifier" if variant_path(node, src) => {
            if let (Some(name), Some(recv)) = (
                node.child_by_field_name("name"),
                (node.child_by_field_name("path")).and_then(|p| rust_path_receiver(p, src)),
            ) {
                facts.calls.push(CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: node_text(name, src).to_string(),
                    receiver: Some(recv),
                    args: Vec::new(),
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line: name.start_position().row + 1,
                    byte_offset: node.start_byte(),
                });
            }
            return;
        }
        // `History` after `use Genre::*`: the variant of the one enum the file globs.
        "identifier" if variant_path(node, src) => {
            let mut globs = (facts.imports.iter())
                .filter(|i| i.local_name == "*")
                .filter(|i| {
                    let last = i.module_path.rsplit("::").next().unwrap_or("");
                    last.starts_with(|c: char| c.is_ascii_uppercase())
                });
            if let (Some(g), None) = (globs.next(), globs.next()) {
                facts.calls.push(CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: node_text(node, src).to_string(),
                    receiver: Some(ReceiverExpr::Ident(g.module_path.clone())),
                    args: Vec::new(),
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line: node.start_position().row + 1,
                    byte_offset: node.start_byte(),
                });
            }
        }
        "struct_expression" | "struct_pattern" => {
            struct_fields(node, src, (cur_sym, cur_type), facts);
        }
        "field_expression" if !is_callee(node, up) => {
            if let (Some(field), Some(recv)) = (
                node.child_by_field_name("field"),
                (node.child_by_field_name("value")).and_then(|v| parse_receiver(v, src)),
            ) {
                let (mutated, callee) = deref_place(node, up);
                let kinds: &[(&str, bool)] = match (mutated, callee) {
                    (true, _) => &[("deref_mut", false)],
                    // `w.name.len()`: the method decides and may be std's.
                    (_, true) => &[("deref", true), ("deref_mut", true)],
                    _ => &[("deref", false)],
                };
                let at = (field.start_byte(), field.start_position().row + 1);
                let member = node_text(field, src);
                push_deref(facts, (cur_sym, cur_type), at, &recv, member, false, kinds);
            }
        }
        "binary_expression" | "compound_assignment_expr" => {
            if let (Some(op), Some(left)) = (
                node.child_by_field_name("operator"),
                node.child_by_field_name("left"),
            ) {
                let token = node_text(op, src);
                for &(_, method, via, weak) in RUST_OPS.iter().filter(|r| r.0 == token) {
                    let spec = (method, via, weak);
                    push_operator(facts, (cur_sym, cur_type), op, left, spec, src);
                }
            }
        }
        // `l[i]`: no `return`, `a[b[0]]` holds two. The `]` places it: `a[0][1]` starts twice.
        "index_expression" => {
            if let Some(recv) = node.named_child(0).and_then(|c| parse_receiver(c, src)) {
                let (mutated, callee) = deref_place(node, up);
                let kinds: &[(&str, &str, bool)] = match (mutated, callee) {
                    (true, _) => &[("index_mut", "IndexMut", false)],
                    // `l[0].push(..)`: the method decides and may be std's.
                    (_, true) => &[("index", "Index", true), ("index_mut", "IndexMut", true)],
                    _ => &[("index", "Index", false)],
                };
                for &(callee, via, weak) in kinds {
                    let at = (node.end_byte() - 1, node.start_position().row + 1);
                    let site = (callee, recv.clone());
                    push_implied(facts, (cur_sym, cur_type), at, site, via, weak);
                }
            }
        }
        "unary_expression" if node.child(0).is_some_and(|c| matches!(c.kind(), "-" | "!")) => {
            if let (Some(op), Some(x)) = (node.child(0), node.named_child(0)) {
                let (method, via) = if op.kind() == "-" {
                    ("neg", "Neg")
                } else {
                    ("not", "Not")
                };
                push_operator(facts, (cur_sym, cur_type), op, x, (method, via, false), src);
            }
        }
        "unary_expression" if node.child(0).is_some_and(|c| c.kind() == "*") => {
            if let Some(x) = node.named_child(0) {
                let owned = star_operand(x, src, cur_sym, facts);
                if let (Some(owned), Some(recv)) = (owned, parse_receiver(x, src)) {
                    facts.generics.rust_star.push((node.start_byte(), owned));
                    let name = if deref_place(node, up).0 {
                        "deref_mut"
                    } else {
                        "deref"
                    };
                    let at = (node.start_byte(), node.start_position().row + 1);
                    let kinds = [(name, !owned)];
                    push_deref(facts, (cur_sym, cur_type), at, &recv, "", false, &kinds);
                }
            }
        }
        // `x?` converts the error through `E::from`, a guess: `x` may already fail with `E`.
        // shortcut: `io::Result<T>` and aliases with one argument give no site.
        "try_expression" => {
            if let (Some(q), Some(sym)) =
                (node.child(node.child_count().saturating_sub(1)), cur_sym)
                && let Some(e) = result_error_type(facts.symbols.get(sym))
                && !in_closure(node)
                && !std_name(&e, &facts.imports)
                && let Some(x) = node.named_child(0)
                && let Some(callee) = try_operand(x, src, &e)
            {
                let at = (q.start_byte(), q.start_position().row + 1);
                let e = normalize_type_name(&e);
                let r = conversion_site(facts, (cur_sym, cur_type), at, &e, ("from", "From", true));
                r.member = callee;
            }
        }
        "mod_item" => {
            if let Some(n) = node.child_by_field_name("name") {
                let inline = node.child_by_field_name("body").is_some();
                (facts.generics.rust_mod_names).push((node_text(n, src).to_string(), inline));
            }
            if node.child_by_field_name("body").is_some() {
                (facts.generics.rust_mods).push((node.start_byte(), node.end_byte()));
            }
        }
        "macro_invocation" => {
            let mac = node
                .child_by_field_name("macro")
                .map(|m| node_text(m, src).rsplit("::").next().unwrap_or_default());
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if child.kind() == "token_tree" {
                    if mac.is_some_and(|m| FORMAT_MACROS.contains(&m)) {
                        format_sites(child, src, (cur_sym, cur_type), facts);
                    }
                    // `assert_eq!(a, b)` runs `a == b`.
                    // shortcut: other operators in a macro's tokens (`assert!(a == b)`,
                    // `println!("{}", a + b)`) and arguments that are no plain path give no site.
                    if mac.is_some_and(|m| ASSERT_EQ_MACROS.contains(&m)) {
                        let raw = node_text(child, src);
                        let inner = raw.get(1..raw.len().saturating_sub(1)).unwrap_or("");
                        if let Some(&(_, a)) = split_macro_args(inner).first()
                            && let Some(receiver) = macro_arg_receiver(a, false)
                        {
                            let at = (child.start_byte(), child.start_position().row + 1);
                            let scope = (cur_sym, cur_type);
                            push_implied(facts, scope, at, ("eq", receiver), "PartialEq", false);
                        }
                    }
                    extract_macro_calls(child, src, cur_type, cur_sym, facts);
                }
            }
            return;
        }
        _ => {}
    }

    // Most nodes are leaves: no cursor for them.
    if node.child_count() == 0 {
        return;
    }
    let mut cursor = node.walk();
    up.push(node);
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_trait, cur_sym, facts, up);
    }
    up.pop();
}

/// Records a use of struct `raw` at `node`, and of the fields named at `fields`.
fn push_struct_use(
    facts: &mut FileFacts,
    (cur_sym, cur_type): (Option<usize>, Option<&str>),
    raw: &str,
    (line, reason): (usize, &'static str),
    fields: impl Iterator<Item = usize>,
) {
    // `Order { .. }` after `use Event::Order`: a value of the enum.
    let variant = (facts.imports.iter())
        .find(|i| i.local_name == raw)
        .and_then(|i| i.module_path.rsplit("::").nth(1))
        .filter(|e| e.starts_with(|c: char| c.is_uppercase()));
    let raw = match (raw, cur_type, variant) {
        ("Self", Some(t), _) => t.to_string(),
        (_, _, Some(e)) => e.to_string(),
        _ => raw.to_string(),
    };
    (facts.generics.rust_struct_fields).extend(fields.map(|at| (at, raw.clone())));
    let enclosing = cur_sym.and_then(|i| facts.symbols.get(i)).map_or_else(
        || cur_type.unwrap_or("<top-level>").to_string(),
        SymbolDef::qualified_name,
    );
    facts.type_uses.push(TypeUse {
        raw,
        line,
        enclosing,
        reason,
    });
}

/// `Config { limit, name: n }` as a literal or a pattern.
fn struct_fields(
    node: Node<'_>,
    src: &[u8],
    scope: (Option<usize>, Option<&str>),
    facts: &mut FileFacts,
) {
    let literal = node.kind() == "struct_expression";
    let Some(name) = node.child_by_field_name(if literal { "name" } else { "type" }) else {
        return;
    };
    let list = match literal {
        true => node.child_by_field_name("body").map(named),
        false => Some(named(node)),
    };
    let fields = (list.into_iter().flatten()).filter_map(|c| {
        let n = match c.kind() {
            "shorthand_field_initializer" => {
                named(c).into_iter().find(|n| n.kind() == "identifier")
            }
            "field_initializer" => c.child_by_field_name("field"),
            "field_pattern" => c.child_by_field_name("name"),
            _ => None,
        };
        n.map(|n| n.start_byte())
    });
    let at = (
        name.start_position().row + 1,
        if literal { "new" } else { "pattern" },
    );
    push_struct_use(facts, scope, &literal_type_name(name, src), at, fields);
}

/// `Config { limit, name: n }` in a macro's tokens: `toks[at]` is the braced group.
fn macro_struct_fields(
    toks: &[Node<'_>],
    at: usize,
    src: &[u8],
    scope: (Option<usize>, Option<&str>),
    facts: &mut FileFacts,
) {
    let text = |i: usize| toks.get(i).map_or("", |n| node_text(*n, src));
    let upper = |s: &str| s.starts_with(|c: char| c.is_ascii_uppercase());
    let Some(n) = at.checked_sub(1).filter(|&n| upper(text(n))) else {
        return;
    };
    let path = n >= 2 && text(n - 1) == "::";
    let before = n.checked_sub(1).map_or("", text);
    if matches!(
        before,
        "struct" | "enum" | "union" | "trait" | "impl" | "for" | "mod" | "->" | "==" | "!=" | ">"
    ) {
        return;
    }
    let name = match path && upper(text(n - 2)) {
        true => text(n - 2),
        false => text(n),
    };
    let mut cursor = toks[at].walk();
    let inner: Vec<Node<'_>> = toks[at].children(&mut cursor).collect();
    let mut fields = Vec::new();
    // Each item of the list starts after `{` or `,`.
    for w in inner.windows(3) {
        let (sep, item, next) = (node_text(w[0], src), w[1], node_text(w[2], src));
        if matches!(sep, "{" | ",")
            && item.kind() == "identifier"
            && matches!(next, ":" | "," | "}")
        {
            fields.push(item.start_byte());
        }
    }
    let first = inner.get(1).map_or("", |n| node_text(*n, src));
    if fields.first() == inner.get(1).map(|n| n.start_byte()).as_ref() || first == ".." {
        let at = (toks[n].start_position().row + 1, "new");
        push_struct_use(facts, scope, name, at, fields.into_iter());
    }
}

/// Free functions passed as values (`.map(parse)`, `.to(handlers::create)`), as method refs
/// without a receiver; the rules decide what the name means.
// shortcut: a name in a macro's tokens is not read, but for the elements of `vec![..]`.
fn fn_values<'t>(node: Node<'t>, src: &[u8], facts: &mut FileFacts, up: &mut Vec<Node<'t>>) {
    match node.kind() {
        "token_tree"
            if (up.last().and_then(|p| p.child_by_field_name("macro")))
                .is_some_and(|m| node_text(m, src) == "vec") =>
        {
            let mut cursor = node.walk();
            let toks: Vec<Node<'t>> = node.children(&mut cursor).collect();
            up.push(node);
            for w in toks.windows(3) {
                let ends = |n: Node<'_>| matches!(n.kind(), "[" | "]" | "," | ";" | "(" | ")");
                if let [a, item, b] = w
                    && item.kind() == "identifier"
                    && ends(*a)
                    && ends(*b)
                {
                    fn_values(*item, src, facts, up);
                }
            }
            up.pop();
            return;
        }
        "use_declaration" | "token_tree" | "attribute_item" | "inner_attribute_item" => return,
        "identifier" | "scoped_identifier" => {
            let path = node.child_by_field_name("path");
            let name = node_text(node.child_by_field_name("name").unwrap_or(node), src);
            let lower = |s: &str| s.starts_with(|c: char| c.is_ascii_lowercase() || c == '_');
            let module = path.is_none_or(|p| path_receiver(p, src).is_none());
            if !lower(name) || !module || !is_value(node, up) {
                return;
            }
            // A bare name is a function's if the file declares, imports or globs it.
            let known = path.is_some()
                || (facts.symbols.iter()).any(|s| s.name == name && s.owner_type.is_none())
                || (facts.imports.iter()).any(|i| i.local_name == name || i.local_name == "*");
            if !known || path.is_none() && is_bound(node, name, src, up) {
                return;
            }
            let at = node.start_byte();
            if let Some(p) = path {
                push_path(facts, at, node_text(p, src));
            }
            let enclosing_symbol = (facts.symbols.iter().enumerate())
                .filter(|(_, s)| s.span.start_byte <= at && at < s.span.end_byte)
                .max_by_key(|(_, s)| s.span.start_byte)
                .map(|(i, _)| i);
            facts.method_refs.push(CallSite {
                callee_name: name.to_string(),
                receiver: None,
                args: Vec::new(),
                enclosing_type: enclosing_symbol
                    .and_then(|i| facts.symbols.get(i)?.owner_type.clone()),
                enclosing_symbol,
                line: node.start_position().row + 1,
                byte_offset: at,
                type_args: Vec::new(),
                ref_args: 0,
            });
            return;
        }
        _ => {}
    }
    if node.child_count() == 0 {
        return;
    }
    let mut cursor = node.walk();
    up.push(node);
    for child in node.named_children(&mut cursor) {
        fn_values(child, src, facts, up);
    }
    up.pop();
}

/// Whether `node` stands where a value is passed, stored or returned.
fn is_value(node: Node<'_>, up: &[Node<'_>]) -> bool {
    up.last().is_some_and(|p| match p.kind() {
        // Of a token tree only an element of `vec![..]` comes here.
        "arguments" | "array_expression" | "tuple_expression" | "return_expression" | "block"
        | "token_tree" => true,
        "field_initializer" | "let_declaration" | "const_item" | "static_item" | "match_arm" => {
            p.child_by_field_name("value") == Some(node)
        }
        "assignment_expression" => p.child_by_field_name("right") == Some(node),
        _ => false,
    })
}

/// Whether a parameter, pattern or `let` around `node` (`up`: the nodes above it) binds `name`.
fn is_bound(node: Node<'_>, name: &str, src: &[u8], up: &[Node<'_>]) -> bool {
    fn binds(pat: Node<'_>, name: &str, src: &[u8]) -> bool {
        matches!(pat.kind(), "identifier" | "shorthand_field_identifier")
            && node_text(pat, src) == name
            || named(pat).into_iter().any(|c| binds(c, name, src))
    }
    // `if let P = v`, `while let`, a match guard: any pattern of the condition.
    fn condition(c: Node<'_>, name: &str, src: &[u8]) -> bool {
        match c.kind() {
            "let_condition" => {
                (c.child_by_field_name("pattern")).is_some_and(|p| binds(p, name, src))
            }
            "let_chain" => named(c).into_iter().any(|c| condition(c, name, src)),
            _ => false,
        }
    }
    let at = node.start_byte();
    for a in up.iter().rev() {
        let field = |f| a.child_by_field_name(f);
        let bound = match a.kind() {
            "block" => (named(*a).into_iter())
                .take_while(|s| s.end_byte() <= at)
                .filter(|s| s.kind() == "let_declaration")
                .filter_map(|s| s.child_by_field_name("pattern"))
                .any(|p| binds(p, name, src)),
            "closure_expression" | "function_item" => {
                field("parameters").is_some_and(|p| binds(p, name, src))
            }
            "for_expression" | "match_arm" => field("pattern").is_some_and(|p| binds(p, name, src)),
            "if_expression" | "while_expression" => {
                field("condition").is_some_and(|c| condition(c, name, src))
            }
            _ => false,
        };
        if bound {
            return true;
        }
        if a.kind() == "function_item" {
            return false;
        }
    }
    false
}

/// Whether path `node` names an enum variant as a value or pattern (`Mode::Fast`, or a bare
/// `Fast` a glob imports): a CamelCase name, not a call's callee, a type, or part of a longer path.
fn variant_path(node: Node<'_>, src: &[u8]) -> bool {
    let kind = node.kind();
    let name = match kind {
        // The prelude's own variants are no glob's.
        "identifier" => {
            Some(node_text(node, src)).filter(|n| !["Some", "None", "Ok", "Err"].contains(n))
        }
        _ => node.child_by_field_name("name").map(|n| node_text(n, src)),
    };
    let name = name.unwrap_or("");
    // The name first: `parent()` walks down from the root, and runs for every identifier.
    if !(name.starts_with(|c: char| c.is_ascii_uppercase())
        && name.contains(|c: char| c.is_ascii_lowercase()))
    {
        return false;
    }
    let Some(parent) = node.parent() else {
        return false;
    };
    let callee =
        parent.kind() == "call_expression" && parent.child_by_field_name("function") == Some(node);
    match kind {
        "scoped_type_identifier" => matches!(parent.kind(), "struct_expression" | "struct_pattern"),
        _ => !callee && !matches!(parent.kind(), "scoped_identifier" | "generic_function"),
    }
}

/// A `use` path written `inline` modules deep in its file, from the file's module: each of
/// those modules takes one leading `super` (shortcut: what stays inside the file is read as
/// `self`, the inline modules' own names dropped; spell them if nested `mod`s matter).
fn file_relative(path: &str, inline: usize) -> String {
    let ups = path.split("::").take_while(|s| *s == "super").count();
    if inline == 0 || ups == 0 {
        return path.to_string();
    }
    let rest: Vec<&str> = path.split("::").skip(ups.min(inline)).collect();
    match ups <= inline {
        true => ["self"]
            .into_iter()
            .chain(rest)
            .collect::<Vec<_>>()
            .join("::"),
        false => rest.join("::"),
    }
}

/// Records module path `path` of the call at byte `at`.
fn push_path(facts: &mut FileFacts, at: usize, path: &str) {
    let inline = (facts.generics.rust_mods.iter())
        .filter(|&&(s, e)| s <= at && at < e)
        .count();
    let path = file_relative(path.trim_start_matches("::"), inline);
    facts.generics.rust_path.push((at, path));
}

/// `prefix`: the path of the enclosing `use` groups, so `use crate::{a::{B}}` records `crate::a::B`.
fn extract_use(node: Node<'_>, src: &[u8], prefix: &str, out: &mut Vec<Import>) {
    let join = |p: &str| {
        if prefix.is_empty() {
            p.to_string()
        } else {
            format!("{prefix}::{p}")
        }
    };
    match node.kind() {
        "use_as_clause" => {
            let path = match node.child_by_field_name("path").map(|p| node_text(p, src)) {
                Some("self") if !prefix.is_empty() => prefix.to_string(),
                p => join(p.unwrap_or_default()),
            };
            let orig = path.rsplit("::").next().unwrap_or(&path).to_string();
            let alias = node
                .child_by_field_name("alias")
                .map(|a| node_text(a, src).to_string())
                .unwrap_or_else(|| orig.clone());
            if !orig.is_empty() {
                out.push(Import {
                    local_name: alias,
                    original_name: orig,
                    module_path: path,
                });
            }
        }
        "scoped_identifier" | "identifier" => {
            let path = join(node_text(node, src));
            let name = path.rsplit("::").next().unwrap_or(&path).to_string();
            if !name.is_empty() && name != "self" && name != "*" {
                out.push(Import {
                    local_name: name.clone(),
                    original_name: name,
                    module_path: path,
                });
            }
        }
        // `use std::io::{self}`: the module itself.
        "self" if !prefix.is_empty() => {
            let name = prefix.rsplit("::").next().unwrap_or(prefix).to_string();
            out.push(Import {
                local_name: name.clone(),
                original_name: name,
                module_path: prefix.to_string(),
            });
        }
        // `use super::*`: every public name of the module.
        "use_wildcard" => {
            if let Some(module) = node_text(node, src).strip_suffix("::*") {
                out.push(Import {
                    local_name: "*".to_string(),
                    original_name: "*".to_string(),
                    module_path: join(module),
                });
            }
        }
        "use_list" | "scoped_use_list" => {
            let prefix = node
                .child_by_field_name("path")
                .map_or_else(|| prefix.to_string(), |p| join(node_text(p, src)));
            let target = node.child_by_field_name("list").unwrap_or(node);
            let mut cursor = target.walk();
            for child in target.named_children(&mut cursor) {
                extract_use(child, src, &prefix, out);
            }
        }
        _ => {}
    }
}

fn extract_params(params: Node<'_>, src: &[u8]) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = params.walk();
    for child in params.named_children(&mut cursor) {
        if child.kind() == "parameter" {
            let name = child
                .child_by_field_name("pattern")
                .map(|p| node_text(p, src).trim_start_matches("mut ").to_string())
                .unwrap_or_default();
            let type_ref = child
                .child_by_field_name("type")
                .map(|t| TypeRef::from_raw(node_text(t, src)));
            out.push(ParamDef {
                mode: "",
                name,
                type_ref,
                is_variadic: false,
                is_optional: false,
            });
        }
    }
    out
}

/// Binds the names a destructured parameter of `f` declares (`Json(data): Json<CreateItem>`,
/// `(a, b): (Id, u32)`), visible in `scope`.
fn bind_params(
    f: Node<'_>,
    scope: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    sym_idx: usize,
    facts: &mut FileFacts,
) {
    let Some(params) = f.child_by_field_name("parameters") else {
        return;
    };
    let mut bound = Vec::new();
    for p in named(params) {
        if let (Some(pat), Some(ty)) = (
            p.child_by_field_name("pattern"),
            p.child_by_field_name("type"),
        ) && !matches!(pat.kind(), "identifier" | "mut_pattern" | "self")
        {
            let whole = TypeSource::Explicit(TypeRef::from_raw(node_text(ty, src)));
            let imports = &facts.imports;
            bind_pattern(pat, Some(whole), cur_type, src, imports, false, &mut bound);
        }
    }
    let of = |(name, source)| LocalBinding {
        name,
        decl_byte: f.start_byte(),
        scope_span: node_span(scope),
        source,
    };
    let locals = &mut facts.symbols[sym_idx].locals;
    locals.extend(bound.into_iter().map(of));
}

/// Records struct-variant (`Variant.field`), tuple-variant (`Variant.0`), and tuple-struct (`0`)
/// field types in `variant_fields` for pattern binding in the rules solver.
fn push_variant_fields(
    body: Node<'_>,
    src: &[u8],
    owner: &str,
    variant: Option<&str>,
    bounds: &HashMap<String, String>,
    out: &mut Vec<(String, String, String)>,
) {
    let key = |f: String| match variant {
        Some(v) => format!("{v}.{f}"),
        None => f,
    };
    let mut cursor = body.walk();
    match body.kind() {
        "field_declaration_list" => {
            for f in body.named_children(&mut cursor) {
                if f.kind() == "field_declaration"
                    && let (Some(fn_node), Some(ft_node)) =
                        (f.child_by_field_name("name"), f.child_by_field_name("type"))
                {
                    let ty = bounded_type(node_text(ft_node, src), bounds).raw;
                    out.push((
                        owner.to_string(),
                        key(node_text(fn_node, src).to_string()),
                        ty,
                    ));
                }
            }
        }
        "ordered_field_declaration_list" => {
            for (i, ft_node) in body.children_by_field_name("type", &mut cursor).enumerate() {
                let ty = bounded_type(node_text(ft_node, src), bounds).raw;
                out.push((owner.to_string(), key(i.to_string()), ty));
            }
        }
        _ => {}
    }
}

/// Peels option/reference adapters that keep the held value (`take()`, `as_ref()`, ...).
fn unwrap_option_adapters<'a>(value: Node<'a>, src: &[u8]) -> Node<'a> {
    let mut value = unwrap_rust_wrappers(value);
    while value.kind() == "call_expression"
        && let Some(func) = value.child_by_field_name("function")
        && func.kind() == "field_expression"
        && func.child_by_field_name("field").is_some_and(|f| {
            matches!(
                node_text(f, src),
                "take"
                    | "as_ref"
                    | "as_mut"
                    | "as_deref"
                    | "as_deref_mut"
                    | "cloned"
                    | "copied"
                    | "clone"
            )
        })
        && let Some(inner) = func.child_by_field_name("value")
    {
        value = unwrap_rust_wrappers(inner);
    }
    value
}

fn push_binding(out: &mut Vec<(String, TypeSource)>, name: &str, src: TypeSource) {
    if name.is_empty() || name == "_" {
        return;
    }
    if let Some((_, existing)) = out.iter_mut().find(|(n, _)| n == name) {
        let prev = std::mem::replace(existing, TypeSource::Opaque);
        *existing = TypeSource::either(prev, src);
    } else {
        out.push((name.to_string(), src));
    }
}

/// Resolves a pattern's type node to `(owner_type, optional_variant_name)`.
/// - `Event::Created` -> `("Event", Some("Created"))`
/// - `crate::m::Pair` -> `("Pair", None)`
/// - `Self::Created` -> `(cur_type, Some("Created"))`
/// - `Paid` imported via `use Event::Paid;` -> `("Event", Some("Paid"))`
fn resolve_pattern_type(
    ty_node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    imports: &[Import],
) -> Option<(String, Option<String>)> {
    let ty_node = if ty_node.kind() == "generic_type" {
        ty_node.child_by_field_name("type")?
    } else {
        ty_node
    };
    match ty_node.kind() {
        "scoped_identifier" | "scoped_type_identifier" => {
            let name = node_text(ty_node.child_by_field_name("name")?, src);
            let path = ty_node.child_by_field_name("path")?;
            let path_norm = normalize_type_name(node_text(path, src));
            if path_norm == "Self" {
                let owner = cur_type?.to_string();
                return Some((owner, Some(name.to_string())));
            }
            if path_norm.starts_with(|c: char| c.is_ascii_uppercase()) {
                Some((path_norm, Some(name.to_string())))
            } else {
                Some((name.to_string(), None))
            }
        }
        "identifier" | "type_identifier" => {
            let name = node_text(ty_node, src);
            if name == "Self" {
                return Some((cur_type?.to_string(), None));
            }
            if let Some(imp) = imports.iter().find(|i| i.local_name == name)
                && let Some((parent, var)) = imp.module_path.rsplit_once("::")
            {
                let enum_name = normalize_type_name(parent);
                if enum_name.starts_with(|c: char| c.is_ascii_uppercase()) {
                    return Some((enum_name, Some(var.to_string())));
                }
            }
            Some((name.to_string(), None))
        }
        _ => None,
    }
}

/// Type implied by a concrete struct/enum pattern itself (fallback for `@` patterns).
fn pattern_self_source(
    pat: Node<'_>,
    cur_type: Option<&str>,
    src: &[u8],
    imports: &[Import],
) -> Option<TypeSource> {
    match pat.kind() {
        "struct_pattern" | "tuple_struct_pattern" => {
            let ty_node = pat.child_by_field_name("type")?;
            let base = node_text(ty_node, src);
            if matches!(
                base.rsplit("::").next().unwrap_or(base),
                "Some" | "Ok" | "Err"
            ) {
                return None;
            }
            let (owner, _) = resolve_pattern_type(ty_node, src, cur_type, imports)?;
            Some(TypeSource::Constructed(owner))
        }
        _ => None,
    }
}

/// The receiver a destructuring pattern reads its parts from: `source_to_recv`, or a value's
/// own type (a tuple, array or `vec!` value). Kept apart from `source_to_recv`, whose `Some`
/// arm must not read a `Constructed` scrutinee as an element holder.
fn value_recv(s: &TypeSource) -> Option<ReceiverExpr> {
    match s {
        TypeSource::Constructed(t) => Some(ReceiverExpr::Constructed(t.clone())),
        TypeSource::Explicit(r) => Some(ReceiverExpr::Constructed(r.raw.clone())),
        TypeSource::ElementOf(r) => Some(ReceiverExpr::Element(Arc::new(r.clone()))),
        _ => source_to_recv(s),
    }
}

/// The type text of a value written as a tuple/array element: a constructor call, a struct
/// literal, a nested tuple, or a unit struct's name.
// shortcut: an upper-case local or const named like a type reads as that type.
fn element_type_text(node: Node<'_>, src: &[u8]) -> Option<String> {
    match infer_expr_source(node, src)? {
        TypeSource::Constructed(t) => Some(t),
        TypeSource::Explicit(r) => Some(r.raw),
        TypeSource::Alias(n) if tuple_ctor(&n) => Some(n),
        _ => None,
    }
}

fn source_to_recv(s: &TypeSource) -> Option<ReceiverExpr> {
    match s {
        TypeSource::Alias(n) => Some(ReceiverExpr::Ident(n.clone())),
        TypeSource::Receiver(r) => Some(r.clone()),
        TypeSource::FieldAccess { receiver, field } => Some(ReceiverExpr::Field(
            Arc::new(receiver.clone()),
            field.clone(),
        )),
        TypeSource::CallReturn {
            receiver,
            method,
            arg_count,
        } => Some(ReceiverExpr::CallChain {
            receiver: receiver.clone().map(Arc::new),
            method: method.clone(),
            arg_count: *arg_count,
        }),
        _ => None,
    }
}

/// Recursively collects `(name, source)` bindings from a Rust pattern node.
/// `require_held`: in `match` arms, `Some(x)`/`Ok(x)` read the scrutinee via `ElementOf`
/// (`held()` in the solver) so a non-`Option`/`Result` scrutinee does not type `x`.
fn bind_pattern(
    pat: Node<'_>,
    incoming: Option<TypeSource>,
    cur_type: Option<&str>,
    src: &[u8],
    imports: &[Import],
    require_held: bool,
    out: &mut Vec<(String, TypeSource)>,
) {
    match pat.kind() {
        "reference_pattern" | "ref_pattern" | "mut_pattern" | "parenthesized_pattern" => {
            let mut cursor = pat.walk();
            if let Some(inner) = pat
                .named_children(&mut cursor)
                .filter(|c| c.kind() != "mutable_specifier")
                .last()
            {
                bind_pattern(inner, incoming, cur_type, src, imports, require_held, out);
            }
        }
        "identifier" => {
            let name = node_text(pat, src);
            if name != "_"
                && name != "None"
                && let Some(s) = incoming
            {
                push_binding(out, name, s);
            }
        }
        "or_pattern" => {
            let mut cursor = pat.walk();
            for child in pat.named_children(&mut cursor) {
                bind_pattern(
                    child,
                    incoming.clone(),
                    cur_type,
                    src,
                    imports,
                    require_held,
                    out,
                );
            }
        }
        "captured_pattern" => {
            let mut cursor = pat.walk();
            let children: Vec<Node<'_>> = pat.named_children(&mut cursor).collect();
            if let [bind_pat, inner_pat] = children.as_slice() {
                let whole_src = incoming
                    .clone()
                    .or_else(|| pattern_self_source(*inner_pat, cur_type, src, imports));
                bind_pattern(
                    *bind_pat,
                    whole_src,
                    cur_type,
                    src,
                    imports,
                    require_held,
                    out,
                );
                bind_pattern(
                    *inner_pat,
                    incoming,
                    cur_type,
                    src,
                    imports,
                    require_held,
                    out,
                );
            }
        }
        "struct_pattern" => {
            let Some(ty_node) = pat.child_by_field_name("type") else {
                return;
            };
            let Some((owner, variant)) = resolve_pattern_type(ty_node, src, cur_type, imports)
            else {
                return;
            };
            let mut cursor = pat.walk();
            for child in pat.named_children(&mut cursor) {
                if child.kind() != "field_pattern" {
                    continue;
                }
                let Some(name_node) = child.child_by_field_name("name") else {
                    continue;
                };
                let fname = node_text(name_node, src);
                let field = match &variant {
                    Some(v) => format!("{v}.{fname}"),
                    None => fname.to_string(),
                };
                let fsrc = TypeSource::FieldAccess {
                    receiver: ReceiverExpr::Constructed(owner.clone()),
                    field,
                };
                match child.child_by_field_name("pattern") {
                    Some(sub) => {
                        bind_pattern(sub, Some(fsrc), cur_type, src, imports, require_held, out)
                    }
                    None => push_binding(out, fname, fsrc),
                }
            }
        }
        "slice_pattern" => {
            let elem = incoming
                .as_ref()
                .and_then(value_recv)
                .map(TypeSource::ElementOf);
            let mut cursor = pat.walk();
            for child in pat.named_children(&mut cursor) {
                match child.kind() {
                    "remaining_field_pattern" | "line_comment" | "block_comment" => {}
                    // `rest @ ..` is a sub-slice: the slice's own type.
                    "captured_pattern"
                        if child
                            .named_child(1)
                            .is_some_and(|c| c.kind() == "remaining_field_pattern") =>
                    {
                        if let (Some(name), Some(s)) = (child.named_child(0), incoming.clone()) {
                            bind_pattern(name, Some(s), cur_type, src, imports, require_held, out);
                        }
                    }
                    _ => bind_pattern(
                        child,
                        elem.clone(),
                        cur_type,
                        src,
                        imports,
                        require_held,
                        out,
                    ),
                }
            }
        }
        "tuple_pattern" => {
            let mut cursor = pat.walk();
            let parts = pat.children(&mut cursor).filter(|c| {
                (c.is_named() && !matches!(c.kind(), "line_comment" | "block_comment"))
                    || c.kind() == "_"
            });
            for (i, child) in parts.enumerate() {
                if child.kind() == "remaining_field_pattern" {
                    // shortcut: patterns after `..` are not indexed from the end.
                    break;
                }
                let fsrc = incoming.as_ref().and_then(value_recv).map(|receiver| {
                    TypeSource::FieldAccess {
                        receiver,
                        field: i.to_string(),
                    }
                });
                bind_pattern(child, fsrc, cur_type, src, imports, require_held, out);
            }
        }
        "tuple_struct_pattern" => {
            let Some(ty_node) = pat.child_by_field_name("type") else {
                return;
            };
            let ty_name = match ty_node.kind() {
                "generic_type" => ty_node
                    .child_by_field_name("type")
                    .map_or("", |t| node_text(t, src)),
                _ => node_text(ty_node, src),
            };
            let base = ty_name.rsplit("::").next().unwrap_or(ty_name);
            // `Some(p)` / `Ok(p)` peel the wrapper and keep the incoming source.
            // `Err(e)` holds the error type, not the unwrapped `Ok` type.
            if matches!(base, "Some" | "Ok") {
                let inner = match (require_held, incoming.as_ref().and_then(source_to_recv)) {
                    (true, Some(r)) => Some(TypeSource::ElementOf(r)),
                    _ => incoming,
                };
                let mut cursor = pat.walk();
                for child in pat.named_children(&mut cursor) {
                    if child.id() != ty_node.id() {
                        bind_pattern(
                            child,
                            inner.clone(),
                            cur_type,
                            src,
                            imports,
                            require_held,
                            out,
                        );
                    }
                }
                return;
            }
            if base == "Err" {
                return;
            }
            let Some((owner, variant)) = resolve_pattern_type(ty_node, src, cur_type, imports)
            else {
                return;
            };
            // `Json(data): Json<CreateItem>`: the written type keeps the argument the name drops.
            let receiver = match &incoming {
                Some(TypeSource::Explicit(t)) if variant.is_none() && t.base == owner => {
                    ReceiverExpr::Constructed(t.raw.clone())
                }
                _ => ReceiverExpr::Constructed(owner),
            };
            // Use `children` (not `named_children`): wildcard `_` is an unnamed node in
            // tree-sitter-rust, so skipping it shifts subsequent positional indices.
            let mut cursor = pat.walk();
            for (i, child) in pat
                .children(&mut cursor)
                .filter(|c| {
                    c.id() != ty_node.id()
                        && ((c.is_named() && !matches!(c.kind(), "line_comment" | "block_comment"))
                            || c.kind() == "_")
                })
                .enumerate()
            {
                if child.kind() == "remaining_field_pattern" {
                    // shortcut: patterns after `..` in tuple structs/variants are not indexed from the end.
                    break;
                }
                if child.kind() == "_" {
                    continue;
                }
                let field = match &variant {
                    Some(v) => format!("{v}.{i}"),
                    None => i.to_string(),
                };
                let fsrc = TypeSource::FieldAccess {
                    receiver: receiver.clone(),
                    field,
                };
                bind_pattern(child, Some(fsrc), cur_type, src, imports, require_held, out);
            }
        }
        _ => {}
    }
}

/// Binds the pattern of one element of `recv`; `(i, x)` of `xs.enumerate()`: an element of `xs`.
fn bind_element(
    pat: Node<'_>,
    recv: &ReceiverExpr,
    cur_type: Option<&str>,
    src: &[u8],
    imports: &[Import],
    out: &mut Vec<(String, TypeSource)>,
) {
    let (mut pat, mut of) = (pat, recv);
    if let ReceiverExpr::CallChain {
        receiver: Some(xs),
        method,
        ..
    } = recv
        && method == "enumerate"
        && pat.kind() == "tuple_pattern"
        && let [i, x] = named(pat)[..]
    {
        let index = TypeSource::Explicit(TypeRef::from_raw("usize"));
        bind_pattern(i, Some(index), cur_type, src, imports, false, out);
        (pat, of) = (x, xs);
    }
    let incoming = Some(TypeSource::ElementOf(of.clone()));
    bind_pattern(pat, incoming, cur_type, src, imports, false, out);
}

fn extract_let(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    sym_idx: usize,
    facts: &mut FileFacts,
) {
    let Some(pat) = node.child_by_field_name("pattern") else {
        return;
    };
    let source = if let Some(ty) = node.child_by_field_name("type") {
        Some(TypeSource::Explicit(TypeRef::from_raw(node_text(ty, src))))
    } else {
        node.child_by_field_name("value").and_then(|val| {
            infer_expr_source(val, src).or_else(|| {
                // A closure local shadows a same-named fn item for bare calls.
                (val.kind() == "closure_expression").then_some(TypeSource::Opaque)
            })
        })
    };
    // `let Json(data) = j;`: the written type of `j` keeps the argument.
    let source = match source {
        Some(TypeSource::Alias(n)) if pat.kind() == "tuple_struct_pattern" => {
            let sym = &facts.symbols[sym_idx];
            let local = sym.locals.iter().rfind(|l| l.name == n).map(|l| &l.source);
            let param = sym.params.iter().find(|p| p.name == n);
            let param = || {
                param
                    .and_then(|p| p.type_ref.clone())
                    .map(TypeSource::Explicit)
            };
            local.cloned().or_else(param).or(Some(TypeSource::Alias(n)))
        }
        s => s,
    };
    let mut bindings = Vec::new();
    bind_pattern(
        pat,
        source,
        cur_type,
        src,
        &facts.imports,
        false,
        &mut bindings,
    );
    if bindings.is_empty() {
        return;
    }
    let mut scope_span = find_enclosing_scope(node);
    // The binding is visible only after its statement, not in its own initializer.
    scope_span.start_byte = node.end_byte();
    let decl_byte = node.start_byte();
    if (node.child_by_field_name("value")).is_some_and(|v| is_rc(v, src, Some(sym_idx), facts)) {
        facts.generics.rust_rc.push(decl_byte);
    }
    for (name, source) in bindings {
        facts.symbols[sym_idx].locals.push(LocalBinding {
            name,
            decl_byte,
            scope_span,
            source,
        });
    }
}

/// `P::N` or `<P as Tr>::N` of a type parameter `P` in `tps`, alone or in one `Option<..>` /
/// `Result<.., _>`: `(P, N)`.
fn proj_ret<'a>(ret: &'a str, tps: &[String]) -> Option<(&'a str, &'a str)> {
    let mut t = ret.trim();
    for w in ["Option<", "Result<"] {
        if let Some(inner) = t.strip_prefix(w).and_then(|r| r.strip_suffix('>')) {
            t = split_top_level(inner, ',').first()?.trim();
            break;
        }
    }
    let (p, n) = match t.strip_prefix('<') {
        Some(q) => {
            let (p, rest) = q.split_once(" as ")?;
            (p.trim(), rest.split_once(">::")?.1)
        }
        None => t.split_once("::")?,
    };
    let ident = |s: &str| !s.is_empty() && s.chars().all(is_ident);
    (tps.iter().any(|x| x == p) && ident(n)).then_some((p, n))
}

/// Records a call the source does not write (`for` loops, operators): onto `method_refs`, which
/// only the rules read, so callee lists and token search never see it.
fn push_implied<'f>(
    facts: &'f mut FileFacts,
    (cur_sym, cur_type): (Option<usize>, Option<&str>),
    (byte_offset, line): (usize, usize),
    (callee, receiver): (&str, ReceiverExpr),
    via: &str,
    weak: bool,
) -> &'f mut RustImplied {
    let (at, callee) = (byte_offset, callee.to_string());
    facts.method_refs.push(CallSite {
        callee_name: callee.clone(),
        receiver: Some(receiver),
        args: Vec::new(),
        enclosing_symbol: cur_sym,
        enclosing_type: cur_type.map(str::to_string),
        line,
        byte_offset,
        type_args: Vec::new(),
        ref_args: 0,
    });
    let list = &mut facts.generics.rust_implied;
    let n = list.len();
    list.push(RustImplied {
        at,
        callee,
        via: via.to_string(),
        weak,
        member: String::new(),
        call: false,
        arg: None,
    });
    &mut list[n]
}

/// Records the implied `deref` / `deref_mut` sites of a use of `recv` reaching `member` (empty:
/// `*recv`); each kind is the callee and whether the site is a guess.
fn push_deref(
    facts: &mut FileFacts,
    (cur_sym, cur_type): (Option<usize>, Option<&str>),
    (at, line): (usize, usize),
    recv: &ReceiverExpr,
    member: &str,
    call: bool,
    kinds: &[(&str, bool)],
) {
    for &(callee, weak) in kinds {
        let via = if callee == "deref" {
            "Deref"
        } else {
            "DerefMut"
        };
        let site = (callee, recv.clone());
        let r = push_implied(facts, (cur_sym, cur_type), (at, line), site, via, weak);
        r.member = member.to_string();
        r.call = call;
    }
}

/// Operator token, method, trait, and whether the site is a guess: the provided `ne` / `lt`
/// call `eq` / `partial_cmp` unless the impl overrides them. `&&` and `||` call nothing.
const RUST_OPS: &[(&str, &str, &str, bool)] = &[
    ("+", "add", "Add", false),
    ("-", "sub", "Sub", false),
    ("*", "mul", "Mul", false),
    ("/", "div", "Div", false),
    ("%", "rem", "Rem", false),
    ("&", "bitand", "BitAnd", false),
    ("|", "bitor", "BitOr", false),
    ("^", "bitxor", "BitXor", false),
    ("<<", "shl", "Shl", false),
    (">>", "shr", "Shr", false),
    ("==", "eq", "PartialEq", false),
    ("+=", "add_assign", "AddAssign", false),
    ("-=", "sub_assign", "SubAssign", false),
    ("*=", "mul_assign", "MulAssign", false),
    ("/=", "div_assign", "DivAssign", false),
    ("%=", "rem_assign", "RemAssign", false),
    ("&=", "bitand_assign", "BitAndAssign", false),
    ("|=", "bitor_assign", "BitOrAssign", false),
    ("^=", "bitxor_assign", "BitXorAssign", false),
    ("<<=", "shl_assign", "ShlAssign", false),
    (">>=", "shr_assign", "ShrAssign", false),
    ("!=", "ne", "PartialEq", false),
    ("!=", "eq", "PartialEq", true),
    ("<", "lt", "PartialOrd", false),
    ("<", "partial_cmp", "PartialOrd", true),
    ("<=", "le", "PartialOrd", false),
    ("<=", "partial_cmp", "PartialOrd", true),
    (">", "gt", "PartialOrd", false),
    (">", "partial_cmp", "PartialOrd", true),
    (">=", "ge", "PartialOrd", false),
    (">=", "partial_cmp", "PartialOrd", true),
];

/// The receiver of an operator site: `v[0] + x` is the element's `add`, not the collection's.
fn operand_receiver(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let node = unwrap_parens(node);
    if node.kind() == "index_expression" {
        let inner = parse_receiver(node.named_child(0)?, src)?;
        return Some(ReceiverExpr::Element(Arc::new(inner)));
    }
    parse_receiver(node, src)
}

/// One implied operator call on the left operand, placed at the operator token (in `a + b + c`
/// both expressions start at `a`).
// shortcut: the impl is not picked by the right operand (Add<i64> vs Add<Money>).
fn push_operator(
    facts: &mut FileFacts,
    (cur_sym, cur_type): (Option<usize>, Option<&str>),
    op: Node<'_>,
    operand: Node<'_>,
    (method, via, weak): (&str, &str, bool),
    src: &[u8],
) {
    let Some(recv) = operand_receiver(operand, src) else {
        return;
    };
    let at = (op.start_byte(), op.start_position().row + 1);
    push_implied(facts, (cur_sym, cur_type), at, (method, recv), via, weak);
}

/// Whether `node` is the `function` of a call (`x.m` in `x.m()`), parentheses off.
fn is_callee(node: Node<'_>, up: &[Node<'_>]) -> bool {
    let mut cur = node;
    for &p in up.iter().rev() {
        match p.kind() {
            "parenthesized_expression" => cur = p,
            "call_expression" => return p.child_by_field_name("function") == Some(cur),
            _ => return false,
        }
    }
    false
}

/// Where the value `node` sits: `(a place that is written or borrowed mutably, the climbed
/// expression is the receiver of a method call)`. The climb passes parentheses, `.f` and `[i]`.
fn deref_place(node: Node<'_>, up: &[Node<'_>]) -> (bool, bool) {
    let mut cur = node;
    for (i, &p) in up.iter().enumerate().rev() {
        let held = match p.kind() {
            "parenthesized_expression" => true,
            "field_expression" => p.child_by_field_name("value") == Some(cur),
            "index_expression" => p.named_child(0) == Some(cur),
            _ => false,
        };
        if !held {
            let mutated = match p.kind() {
                "assignment_expression" | "compound_assignment_expr" => {
                    p.child_by_field_name("left") == Some(cur)
                }
                "reference_expression" => {
                    let mut c = p.walk();
                    p.children(&mut c).any(|k| k.kind() == "mutable_specifier")
                }
                _ => false,
            };
            return (mutated, false);
        }
        if p.kind() == "field_expression" && is_callee(p, &up[..i]) {
            return (false, true);
        }
        cur = p;
    }
    (false, false)
}

/// The local variable `name` means at byte `at` of `sym`.
fn local_at<'f>(sym: &'f SymbolDef, name: &str, at: usize) -> Option<&'f LocalBinding> {
    sym.locals.iter().rev().find(|l| {
        l.name == name
            && l.decl_byte < at
            && l.scope_span.start_byte <= at
            && at <= l.scope_span.end_byte
    })
}

/// Whether `node` is an `Rc` / `Arc` we type as its pointee: `Rc::new(x)`, `Rc::clone(&r)`,
/// `r.clone()` or `r` of such a local `r`. (A written `Rc<T>` is the rules' `own_clone`.)
fn is_rc(node: Node<'_>, src: &[u8], sym: Option<usize>, facts: &FileFacts) -> bool {
    let node = unwrap_parens(node);
    let func = match node.kind() {
        "identifier" => {
            return (sym.and_then(|i| facts.symbols.get(i)))
                .and_then(|s| local_at(s, node_text(node, src), node.start_byte()))
                .is_some_and(|l| facts.generics.rust_rc.contains(&l.decl_byte));
        }
        "call_expression" => node.child_by_field_name("function"),
        _ => None,
    };
    let part = |f: &str| func.and_then(|n| n.child_by_field_name(f));
    match func.map(|f| f.kind()) {
        Some("field_expression") => {
            part("field").is_some_and(|n| node_text(n, src) == "clone")
                && part("value").is_some_and(|v| is_rc(v, src, sym, facts))
        }
        Some("scoped_identifier") => {
            part("name").is_some_and(|n| matches!(node_text(n, src), "new" | "clone"))
                && part("path").is_some_and(|p| {
                    let p = normalize_type_name(node_text(path_type(p).0, src));
                    matches!(p.as_str(), "Rc" | "Arc")
                })
        }
        _ => false,
    }
}

/// What `*x` dereferences, read from the binding of `x`: `None` a reference, `Some(true)` an
/// owned value, `Some(false)` unknown.
// shortcut: a by-value `self`, a `match` binding `x @ T(..)` of a reference and a `T::new()`
// returning a reference are misread; `let r = &w; *r` is unknown: `probable`.
fn star_operand(
    x: Node<'_>,
    src: &[u8],
    cur_sym: Option<usize>,
    facts: &FileFacts,
) -> Option<bool> {
    let x = unwrap_parens(x);
    if x.kind() == "self" {
        return None;
    }
    // `**self` in `impl<S: Sink> Sink for &mut S`.
    if x.kind() == "unary_expression" && x.named_child(0).is_some_and(|s| s.kind() == "self") {
        let of = std::iter::successors(Some(x), |n| n.parent())
            .find(|n| n.kind() == "impl_item")
            .and_then(|i| i.child_by_field_name("type"));
        return match of.is_some_and(|t| t.kind() == "reference_type") {
            true => None,
            false => Some(false),
        };
    }
    let of_type = |raw: &str| {
        let t = raw.trim();
        if t.starts_with('&') {
            None
        } else {
            Some(t.chars().all(|c| is_ident(c) || c == ':') && !t.is_empty())
        }
    };
    if x.kind() != "identifier" {
        return Some(false);
    }
    let (name, at) = (node_text(x, src), x.start_byte());
    let Some(sym) = cur_sym.and_then(|i| facts.symbols.get(i)) else {
        return Some(false);
    };
    match local_at(sym, name, at) {
        Some(l) => match &l.source {
            TypeSource::Constructed(_) => Some(true),
            TypeSource::Explicit(t) => of_type(&t.raw),
            _ => Some(false),
        },
        None => match sym
            .params
            .iter()
            .find(|p| p.name == name)
            .and_then(|p| p.type_ref.as_ref())
        {
            Some(t) => of_type(&t.raw),
            None => Some(false),
        },
    }
}

fn extract_call(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
    up: &[Node<'_>],
) {
    let Some(func) = node.child_by_field_name("function") else {
        return;
    };
    let (func, type_args) = callee(unwrap_parens(func), src);
    let (callee_name, receiver, line) = match func.kind() {
        "field_expression" => {
            let Some(field) = func.child_by_field_name("field") else {
                return;
            };
            let value = func.child_by_field_name("value");
            let method = node_text(field, src);
            let recv = match value {
                // `rc.clone()` is the pointer's own `clone`, not the pointee's.
                Some(v) if method == "clone" && is_rc(v, src, cur_sym, facts) => {
                    Some(ReceiverExpr::Ident("Rc".to_string()))
                }
                _ => value.and_then(|v| parse_receiver(v, src)),
            };
            (method.to_string(), recv, field.start_position().row + 1)
        }
        "scoped_identifier" => {
            let Some(name_node) = func.child_by_field_name("name") else {
                return;
            };
            // shortcut: `<T as Tr>::f()` and a bound written in a `where` of an outer impl only
            // are read through type_param_bounds; a bound with arguments (`Into<String>`) keeps
            // them in its text.
            let path = func.child_by_field_name("path");
            let bound = path.filter(|p| p.kind() == "identifier").and_then(|p| {
                let t = node_text(p, src);
                let f = *up.iter().rev().find(|u| u.kind() == "function_item")?;
                // `where Money: From<T>` bounds a type, not a parameter.
                let outer = (f.parent())
                    .filter(|p| p.kind() == "declaration_list")
                    .and_then(|p| p.parent());
                let declared = [Some(f), outer].into_iter().flatten().any(|n| {
                    (n.child_by_field_name("type_parameters")).is_some_and(|tp| {
                        named(tp).into_iter().any(|c| {
                            c.child_by_field_name("name")
                                .is_some_and(|n| node_text(n, src) == t)
                        })
                    })
                });
                if !declared {
                    return None;
                }
                let mut b = type_param_bounds(f, src, false);
                if !b.contains_key(t) {
                    b = type_param_bounds(f, src, true);
                }
                b.remove(t)
            });
            let recv = match bound {
                Some(b) => Some(ReceiverExpr::Constructed(b)),
                None => path.and_then(|p| rust_path_receiver(p, src)),
            };
            if let (None, Some(p)) = (&recv, path) {
                push_path(facts, node.start_byte(), node_text(p, src));
            }
            (
                node_text(name_node, src).to_string(),
                recv,
                name_node.start_position().row + 1,
            )
        }
        "identifier" => (
            node_text(func, src).to_string(),
            None,
            func.start_position().row + 1,
        ),
        _ => return,
    };

    // Untyped closure params: elements of the receiver's collection (`orders.iter().for_each(|o|
    // ..)`), else the callee's declared `Fn(&T)` (`each(&orders, |o| ..)`).
    if let (Some(sym_idx), Some(args_node)) = (cur_sym, node.child_by_field_name("arguments")) {
        let args = named(args_node);
        for (arg_index, lambda) in args
            .iter()
            .enumerate()
            .filter(|(_, a)| a.kind() == "closure_expression")
        {
            let names = closure_param_names(*lambda, src);
            let mut locals = receiver
                .as_ref()
                .map(|r| {
                    element_lambda_locals_in(RUST_ITER_METHODS, &callee_name, r, *lambda, &names)
                })
                .unwrap_or_default();
            // `|(i, o)|`, `|[a, b]|`: the pattern destructures the element.
            if let (Some(r), Some(params)) = (
                receiver
                    .as_ref()
                    .filter(|_| is_element_method(&callee_name)),
                lambda.child_by_field_name("parameters"),
            ) {
                let take = if COMPARATOR_METHODS.contains(&callee_name.as_str()) {
                    2
                } else {
                    1
                };
                for p in named(params).into_iter().take(take) {
                    let pat = match p.kind() {
                        "reference_pattern" => p.named_child(0).unwrap_or(p),
                        _ => p,
                    };
                    if !matches!(
                        pat.kind(),
                        "tuple_pattern" | "slice_pattern" | "tuple_struct_pattern"
                    ) {
                        continue;
                    }
                    let mut bound = Vec::new();
                    bind_element(pat, r, cur_type, src, &facts.imports, &mut bound);
                    locals.extend(bound.into_iter().map(|(name, source)| LocalBinding {
                        name,
                        decl_byte: lambda.start_byte(),
                        scope_span: node_span(*lambda),
                        source,
                    }));
                }
            }
            if locals.is_empty() {
                locals = callback_param_locals(
                    receiver.as_ref(),
                    &callee_name,
                    args.len(),
                    arg_index,
                    *lambda,
                    &names,
                );
            }
            facts.symbols[sym_idx].locals.extend(locals);
        }
    }

    let args = node
        .child_by_field_name("arguments")
        .map(|a| parse_args(a, src))
        .unwrap_or_default();

    // An adapter pulls items through its receiver's `next`; the name alone does not say the
    // receiver is an iterator (`Option::map`, `Ord::max`), so the site is a guess.
    if let (Some(recv), Some(field)) = (&receiver, func.child_by_field_name("field"))
        && func.kind() == "field_expression"
        && RUST_ITER_ADAPTERS.contains(&callee_name.as_str())
    {
        let at = (field.start_byte(), field.start_position().row + 1);
        let site = ("next", recv.clone());
        push_implied(facts, (cur_sym, cur_type), at, site, "Iterator", true);
    }

    // `f(&x)`: the argument may be coerced to the parameter's type through `Deref`.
    // shortcut: `m::f(&x)`, `T::f(&x)` and `a.m(&x)` are not read (the callee's parameter needs
    // its path or receiver type).
    if func.kind() == "identifier"
        && let Some(list) = node.child_by_field_name("arguments")
    {
        for (i, a) in named(list).into_iter().enumerate() {
            let value = a
                .child_by_field_name("value")
                .filter(|_| a.kind() == "reference_expression");
            let Some(recv) = value.and_then(|v| parse_receiver(v, src)) else {
                continue;
            };
            let mutable = {
                let mut c = a.walk();
                a.children(&mut c).any(|k| k.kind() == "mutable_specifier")
            };
            let (callee, via) = match mutable {
                true => ("deref_mut", "DerefMut"),
                false => ("deref", "Deref"),
            };
            let at = (a.start_byte(), a.start_position().row + 1);
            let r = push_implied(facts, (cur_sym, cur_type), at, (callee, recv), via, false);
            r.member = callee_name.clone();
            r.arg = Some(i);
        }
    }

    // `v.for_each(Order::bump)`: std calls the method for each element.
    // shortcut: values stored and called later are not followed.
    for a in node
        .child_by_field_name("arguments")
        .map(named)
        .unwrap_or_default()
        .into_iter()
        .filter(|a| a.kind() == "scoped_identifier")
    {
        let (Some(name), Some(path)) =
            (a.child_by_field_name("name"), a.child_by_field_name("path"))
        else {
            continue;
        };
        let upper = |n: Node<'_>| node_text(n, src).starts_with(|c: char| c.is_uppercase());
        let last = path.child_by_field_name("name").unwrap_or(path);
        if !node_text(name, src).starts_with(|c: char| c.is_lowercase()) || !upper(last) {
            continue;
        }
        let Some(recv) = rust_path_receiver(path, src) else {
            continue;
        };
        let at = (a.start_byte(), a.start_position().row + 1);
        let site = (node_text(name, src), recv);
        push_implied(facts, (cur_sym, cur_type), at, site, "", true);
    }

    // `x.to_string()` runs `Display::fmt`.
    if let (Some(recv), Some(field)) = (&receiver, func.child_by_field_name("field"))
        && func.kind() == "field_expression"
        && callee_name == "to_string"
        && node
            .child_by_field_name("arguments")
            .is_some_and(|a| a.named_child_count() == 0)
    {
        let at = (field.start_byte(), field.start_position().row + 1);
        let site = ("fmt", recv.clone());
        push_implied(facts, (cur_sym, cur_type), at, site, "Display", false);
    }

    // `s.parse::<T>()` runs `T::from_str`.
    if let (Some(field), [t]) = (func.child_by_field_name("field"), &type_args[..])
        && func.kind() == "field_expression"
        && callee_name == "parse"
        && t.starts_with(|c: char| c.is_ascii_uppercase())
    {
        let at = (field.start_byte(), field.start_position().row + 1);
        let weak = !is_str(func, src, cur_sym, facts);
        conversion_site(
            facts,
            (cur_sym, cur_type),
            at,
            t,
            ("from_str", "FromStr", weak),
        );
    }

    // `drop(x)` runs `Drop::drop` of an owned `x`; a reference drops nothing.
    // shortcut: scope-end drops are not modelled, only drop(x).
    if callee_name == "drop"
        && matches!(
            node_text(func, src),
            "drop" | "mem::drop" | "std::mem::drop"
        )
        && let Some(list) = node.child_by_field_name("arguments")
        && let [arg] = named(list).as_slice()
        && let Some(recv) = parse_receiver(*arg, src)
        && arg.kind() != "reference_expression"
        && let Some(owned) = star_operand(*arg, src, cur_sym, facts)
    {
        let at = (arg.start_byte(), arg.start_position().row + 1);
        push_implied(
            facts,
            (cur_sym, cur_type),
            at,
            ("drop", recv),
            "Drop",
            !owned,
        );
    }

    // `x.m()` may go through `deref` / `deref_mut`; the rules pick the one `m`'s self mode wants.
    if let (Some(recv), Some(field)) = (&receiver, func.child_by_field_name("field"))
        && func.kind() == "field_expression"
    {
        let at = (field.start_byte(), field.start_position().row + 1);
        let kinds = [("deref", false), ("deref_mut", false)];
        push_deref(
            facts,
            (cur_sym, cur_type),
            at,
            recv,
            &callee_name,
            true,
            &kinds,
        );
    }

    facts.calls.push(CallSite {
        type_args,
        ref_args: 0,
        callee_name,
        receiver,
        args,
        enclosing_symbol: cur_sym,
        enclosing_type: cur_type.map(str::to_string),
        line,
        byte_offset: node.start_byte(),
    });
}

fn is_element_method(method: &str) -> bool {
    RUST_ITER_METHODS.contains(&method) || ELEMENT_LAMBDA_METHODS.contains(&method)
}

/// `Iterator` methods that pull items through `next`.
const RUST_ITER_ADAPTERS: &[&str] = &[
    "map",
    "filter",
    "filter_map",
    "for_each",
    "count",
    "collect",
    "fold",
    "any",
    "all",
    "find",
    "find_map",
    "position",
    "last",
    "nth",
    "sum",
    "max",
    "min",
    "take_while",
    "skip_while",
    "inspect",
    "zip",
    "enumerate",
];

/// Iterator adapters whose closure takes the collection's elements.
const RUST_ITER_METHODS: &[&str] = &[
    "for_each",
    "any",
    "all",
    "filter_map",
    "inspect",
    "position",
    "take_while",
    "skip_while",
    "find_map",
];

/// `func` sits in an inherent `impl X<A>` whose self type has an argument that is no lifetime and
/// no type parameter of the impl (`impl Wrap<u8>`, not `impl<T> Wrap<T>`).
fn specialised_impl(func: Node<'_>, src: &[u8]) -> bool {
    let Some(imp) = (func.parent())
        .filter(|p| p.kind() == "declaration_list")
        .and_then(|p| p.parent())
        .filter(|p| p.kind() == "impl_item" && p.child_by_field_name("trait").is_none())
    else {
        return false;
    };
    let params = decl_type_params(imp.child_by_field_name("type_parameters"), src);
    let args = (imp.child_by_field_name("type"))
        .filter(|t| t.kind() == "generic_type")
        .and_then(|t| t.child_by_field_name("type_arguments"));
    let Some(args) = args else { return false };
    let mut cur = args.walk();
    args.named_children(&mut cur)
        .filter(|a| a.kind() != "lifetime")
        .any(|a| !params.iter().any(|(n, _)| n == node_text(a, src)))
}

/// `func` sits in an `impl<T> Tr for T`: whether `T` is unbounded (`?Sized` aside).
fn for_all(func: Node<'_>, src: &[u8]) -> Option<bool> {
    let imp = (func.parent().and_then(|p| p.parent()))
        .filter(|p| p.kind() == "impl_item" && p.child_by_field_name("trait").is_some())?;
    let list = imp.child_by_field_name("type_parameters")?;
    let t = node_text(imp.child_by_field_name("type")?, src);
    let mut cur = list.walk();
    let param = (list.named_children(&mut cur))
        .find(|p| (p.child_by_field_name("name")).is_some_and(|n| node_text(n, src) == t))?;
    // shortcut: any `where` clause counts as a bound on `T`.
    let mut cur = imp.walk();
    let clause = imp
        .named_children(&mut cur)
        .any(|c| c.kind() == "where_clause");
    let bound = (param.child_by_field_name("bounds"))
        .map(|b| node_text(b, src).trim_start_matches(':').trim());
    Some(!clause && bound.is_none_or(|b| b == "?Sized"))
}

/// `MOD_BLANKET` when `func` sits in an `impl<S> .. for &S`: its owner is a type parameter.
fn blanket_bit(func: Node<'_>, owner: Option<&str>, src: &[u8]) -> u16 {
    let params = func
        .parent()
        .filter(|p| p.kind() == "declaration_list")
        .and_then(|p| p.parent())
        .filter(|p| p.kind() == "impl_item")
        .map(|p| decl_type_params(p.child_by_field_name("type_parameters"), src));
    match (params, owner) {
        (Some(ps), Some(o)) if ps.iter().any(|(n, _)| n == o) => MOD_BLANKET,
        _ => 0,
    }
}

/// `fn each<F: Fn(&Order)>(..)` / `where F: Fn(&Order)`: callable bounds by type parameter name;
/// `S: Store + Clone`: the first bound that is not a std marker (`S` is used as a `Store`).
/// Those of the item `func` and of the `impl`/`trait` around it.
fn type_param_bounds(func: Node<'_>, src: &[u8], markers: bool) -> HashMap<String, String> {
    let mut out = func
        .parent()
        .filter(|p| p.kind() == "declaration_list")
        .and_then(|p| p.parent())
        .filter(|p| matches!(p.kind(), "impl_item" | "trait_item"))
        .map(|p| type_param_bounds(p, src, markers))
        .unwrap_or_default();
    let mut add = |name: Option<Node<'_>>, bounds: Option<Node<'_>>| {
        if let (Some(n), Some(b)) = (name, bounds) {
            let text = node_text(b, src).trim().trim_start_matches(':').trim();
            let bound = if ["Fn(", "FnMut(", "FnOnce("]
                .iter()
                .any(|p| text.starts_with(p))
            {
                Some(text)
            } else {
                split_top_level(text, '+')
                    .into_iter()
                    .map(str::trim)
                    .find(|b| {
                        !b.starts_with(['\'', '?'])
                            && !b.starts_with("Fn")
                            && (markers
                                || !matches!(
                                    *b,
                                    "Send"
                                        | "Sync"
                                        | "Sized"
                                        | "Unpin"
                                        | "Copy"
                                        | "Clone"
                                        | "Debug"
                                        | "Default"
                                        | "PartialEq"
                                        | "Eq"
                                        | "Hash"
                                        | "PartialOrd"
                                        | "Ord"
                                ))
                    })
            };
            if let Some(bound) = bound.filter(|b| !b.is_empty()) {
                out.insert(node_text(n, src).to_string(), bound.to_string());
            }
        }
    };
    if let Some(tp) = func.child_by_field_name("type_parameters") {
        for c in named(tp) {
            add(
                c.child_by_field_name("name"),
                c.child_by_field_name("bounds"),
            );
        }
    }
    for c in named(func)
        .into_iter()
        .filter(|c| c.kind() == "where_clause")
    {
        for pred in named(c) {
            add(
                pred.child_by_field_name("left"),
                pred.child_by_field_name("bounds"),
            );
        }
    }
    out
}

/// `raw` with its type parameters read as their bounds (`&S` as `&Store`); a callable bound only
/// for the whole type (`F`).
fn bounded_type(raw: &str, bounds: &HashMap<String, String>) -> TypeRef {
    if let Some(b) = bounds.get(raw.trim()) {
        return TypeRef::from_raw(b);
    }
    let mut out = String::with_capacity(raw.len());
    let mut word = String::new();
    for c in raw.chars().chain(std::iter::once(' ')) {
        if is_ident(c) {
            word.push(c);
            continue;
        }
        match bounds.get(&word) {
            Some(b) if !b.starts_with("Fn") => out.push_str(b),
            _ => out.push_str(&word),
        }
        word.clear();
        out.push(c);
    }
    out.pop();
    TypeRef::from_raw(&out)
}

/// Names of an untyped closure's parameters: `|o|`, `|&o|`, `|(i, o)|` yields none for the tuple.
fn closure_param_names(closure: Node<'_>, src: &[u8]) -> Vec<String> {
    let Some(params) = closure.child_by_field_name("parameters") else {
        return Vec::new();
    };
    named(params)
        .into_iter()
        .map(|p| {
            // `&o` wraps the name in a reference pattern.
            let inner = if p.kind() == "reference_pattern" {
                p.named_child(0).unwrap_or(p)
            } else {
                p
            };
            if inner.kind() == "identifier" {
                node_text(inner, src).to_string()
            } else {
                String::new()
            }
        })
        .collect()
}

/// `rgtest!(name, |dir: Dir, mut cmd: TestCommand| {..})`: typed closure params inside macro
/// tokens become locals. Outside any function the macro gets a symbol named after its first
/// identifier (the function such macros generate), so the params have a scope.
fn macro_closure_params(
    tt: Node<'_>,
    toks: &[Node<'_>],
    src: &[u8],
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) -> Option<usize> {
    let text = |i: usize| toks.get(i).map_or("", |n| node_text(*n, src));
    // A closure's `|` starts an argument; a bitwise `a | b` (`bitflags!`) follows an operand.
    let Some(open) = (0..toks.len()).find(|&i| {
        text(i) == "|" && (i == 0 || matches!(text(i - 1), "," | "(" | "{" | "=" | "move"))
    }) else {
        return cur_sym;
    };
    let Some(close) = (open + 1..toks.len()).find(|&i| text(i) == "|") else {
        return cur_sym;
    };
    let params: Vec<(String, TypeRef)> = (open + 1..close)
        .filter(|&i| text(i) == ":" && toks.get(i - 1).is_some_and(|n| n.kind() == "identifier"))
        .filter_map(|i| {
            let ty = toks.get(i + 1).filter(|n| n.kind() == "identifier")?;
            Some((
                text(i - 1).to_string(),
                TypeRef::from_raw(node_text(*ty, src)),
            ))
        })
        .collect();
    if params.is_empty() {
        return cur_sym;
    }
    let sym_idx = match cur_sym {
        Some(i) => i,
        None => {
            let Some(name) = toks.iter().find(|n| n.kind() == "identifier") else {
                return cur_sym;
            };
            let inv = tt.parent().unwrap_or(tt);
            let end = toks.get(close).map(|n| n.end_byte());
            facts.symbols.push(SymbolDef {
                name: node_text(*name, src).to_string(),
                owner_type: None,
                trait_name: None,
                kind: if in_test_code(tt, src) {
                    SymbolKind::Test
                } else {
                    SymbolKind::Function
                },
                params: Vec::new(),
                return_type: None,
                signature: compact_signature(src, inv, end),
                span: node_span(tt),
                locals: Vec::new(),
                decl: Default::default(),
            });
            facts.symbols.len() - 1
        }
    };
    let decl_byte = toks.get(open).map_or(tt.start_byte(), |n| n.start_byte());
    let scope_span = node_span(tt);
    for (name, tr) in params {
        facts.symbols[sym_idx].locals.push(LocalBinding {
            name,
            decl_byte,
            scope_span,
            source: TypeSource::Explicit(tr),
        });
    }
    Some(sym_idx)
}

fn extract_macro_calls(
    tt: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let mut cursor = tt.walk();
    let children: Vec<Node<'_>> = tt.children(&mut cursor).collect();
    let cur_sym = macro_closure_params(tt, &children, src, cur_sym, facts);

    for (j, child) in children.iter().enumerate() {
        if child.kind() == "token_tree" {
            extract_macro_calls(*child, src, cur_type, cur_sym, facts);
            if node_text(*child, src).starts_with('{') {
                macro_struct_fields(&children, j, src, (cur_sym, cur_type), facts);
            }
            if j >= 1
                && node_text(*child, src).starts_with('(')
                && children[j - 1].kind() == "identifier"
            {
                let callee = node_text(children[j - 1], src);
                if matches!(
                    callee,
                    "if" | "while"
                        | "for"
                        | "match"
                        | "return"
                        | "loop"
                        | "unsafe"
                        | "async"
                        | "move"
                        | "fn"
                        | "let"
                        | "mut"
                        | "ref"
                        | "pub"
                        | "struct"
                        | "enum"
                        | "impl"
                        | "trait"
                        | "type"
                        | "where"
                        | "in"
                        | "as"
                ) {
                    continue;
                }
                let k = j - 1;
                let receiver = parse_macro_receiver(&children, k, src);
                let args = parse_macro_args(*child, src);
                if let Some(p) = macro_module_path(&children, k, src) {
                    push_path(facts, children[k].start_byte(), &p);
                }
                facts.calls.push(CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: callee.to_string(),
                    receiver,
                    args,
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line: children[k].start_position().row + 1,
                    byte_offset: children[k].start_byte(),
                });
            }
        }
    }
}

/// Macros that compare their first two arguments with `==`.
const ASSERT_EQ_MACROS: &[&str] = &[
    "assert_eq",
    "assert_ne",
    "debug_assert_eq",
    "debug_assert_ne",
];

const FORMAT_MACROS: &[&str] = &[
    "format",
    "print",
    "println",
    "eprint",
    "eprintln",
    "write",
    "writeln",
    "panic",
    "format_args",
];

/// The receiver of a format argument: `self`, one name or `a.b.c` after leading `&`s.
fn format_operand(text: &str) -> Option<ReceiverExpr> {
    let t = text.trim().trim_start_matches(['&', ' ']);
    let parts: Vec<&str> = t.split('.').map(str::trim).collect();
    if parts
        .iter()
        .any(|p| p.is_empty() || !p.chars().all(is_ident))
    {
        return None;
    }
    Some(match parts.as_slice() {
        ["self"] => ReceiverExpr::This,
        [one] => ReceiverExpr::Ident((*one).to_string()),
        _ => ReceiverExpr::FieldChain(
            (parts.iter())
                .map(|p| if *p == "self" { "this" } else { p }.to_string())
                .collect(),
        ),
    })
}

/// One `fmt` site per placeholder of a format macro whose operand is readable; the trait is the
/// one the placeholder's spec names.
// shortcut: a call or another expression as operand, `assert!` messages and user macros give no
// site.
fn format_sites(
    tt: Node<'_>,
    src: &[u8],
    (cur_sym, cur_type): (Option<usize>, Option<&str>),
    facts: &mut FileFacts,
) {
    let Some(inner) = (node_text(tt, src).strip_prefix('(')).and_then(|s| s.strip_suffix(')'))
    else {
        return;
    };
    let pieces = split_macro_args(inner);
    let is_lit = |s: &str| {
        let s = s.trim();
        s.starts_with('"') || s.starts_with("r\"") || s.starts_with("r#")
    };
    let Some(f) = pieces.iter().position(|(_, p)| is_lit(p)) else {
        return;
    };
    let (mut positional, mut named) = (Vec::new(), Vec::new());
    for (_, p) in &pieces[f + 1..] {
        match p.split_once('=') {
            Some((n, v)) if !v.starts_with('=') && n.trim().chars().all(is_ident) => {
                named.push((n.trim(), v));
            }
            _ => positional.push(*p),
        }
    }
    let (off, lit) = pieces[f];
    let (Some(open), Some(close)) = (lit.find('"'), lit.rfind('"')) else {
        return;
    };
    if close <= open {
        return;
    }
    let body = &lit[open + 1..close];
    let body_at = tt.start_byte() + 1 + off + open + 1;
    let line =
        tt.start_position().row + 1 + inner[..off + open].bytes().filter(|&b| b == b'\n').count();
    let mut sites = Vec::new();
    let (mut next, mut i) = (0usize, 0usize);
    while i < body.len() {
        let rest = &body[i..];
        if rest.starts_with("{{") || rest.starts_with("}}") {
            i += 2;
            continue;
        }
        let Some(end) = rest.find('}').filter(|_| rest.starts_with('{')) else {
            i += rest.chars().next().map_or(1, char::len_utf8);
            continue;
        };
        let inside = &rest[1..end];
        let (sel, spec) = inside.split_once(':').unwrap_or((inside, ""));
        if spec.contains('*') {
            return;
        }
        let sel = sel.trim();
        let operand = if sel.is_empty() {
            next += 1;
            positional.get(next - 1).copied()
        } else if sel.bytes().all(|b| b.is_ascii_digit()) {
            (sel.parse::<usize>().ok()).and_then(|n| positional.get(n).copied())
        } else {
            (named.iter().find(|(n, _)| *n == sel))
                .map(|(_, v)| *v)
                .or(Some(sel))
        };
        let via = match spec.chars().last() {
            Some('?') => "Debug",
            Some('x') => "LowerHex",
            Some('X') => "UpperHex",
            Some('o') => "Octal",
            Some('b') => "Binary",
            Some('e') => "LowerExp",
            Some('E') => "UpperExp",
            Some('p') => "Pointer",
            _ => "Display",
        };
        if let Some(recv) = operand.and_then(format_operand) {
            sites.push((body_at + i, recv, via));
        }
        i += end + 1;
    }
    for (at, recv, via) in sites {
        push_implied(
            facts,
            (cur_sym, cur_type),
            (at, line),
            ("fmt", recv),
            via,
            false,
        );
    }
}

/// The module path before the callee of a macro's tokens (`a::b` of `a::b::f(x)`).
fn macro_module_path(children: &[Node<'_>], callee_idx: usize, src: &[u8]) -> Option<String> {
    let mut segs = Vec::new();
    let mut i = callee_idx;
    while i >= 2 && node_text(children[i - 1], src) == "::" {
        let seg = node_text(children[i - 2], src);
        if !seg.starts_with(|c: char| c.is_ascii_lowercase())
            || crate::lang::RUST_PRIMITIVES.contains(&seg)
        {
            return None;
        }
        segs.push(seg);
        i -= 2;
    }
    segs.reverse();
    (!segs.is_empty()).then(|| segs.join("::"))
}

fn parse_macro_receiver(
    children: &[Node<'_>],
    callee_idx: usize,
    src: &[u8],
) -> Option<ReceiverExpr> {
    if callee_idx < 2 {
        return None;
    }
    let sep = node_text(children[callee_idx - 1], src);
    if sep == "::" {
        let prev = children[callee_idx - 2];
        if prev.kind() == "identifier" {
            return Some(ReceiverExpr::Ident(node_text(prev, src).to_string()));
        }
        return None;
    }
    if sep != "." {
        return None;
    }

    // Check if the expression right before `.` is a method call `recv.foo().bar()`
    let before_dot = callee_idx - 2;
    if children[before_dot].kind() == "token_tree"
        && node_text(children[before_dot], src).starts_with('(')
        && before_dot >= 1
        && children[before_dot - 1].kind() == "identifier"
    {
        let m_idx = before_dot - 1;
        let method = node_text(children[m_idx], src).to_string();
        let recv = parse_macro_receiver(children, m_idx, src).map(Arc::new);
        if recv.is_none() && tuple_ctor(&method) {
            return Some(ReceiverExpr::Constructed(method));
        }
        let arg_count = parse_macro_args(children[before_dot], src).len();
        return Some(ReceiverExpr::CallChain {
            receiver: recv,
            method,
            arg_count,
        });
    }

    // Walk backwards collecting `self.a.b` or `ident`
    let mut parts = Vec::new();
    let mut idx = before_dot;
    loop {
        let n = children[idx];
        if n.kind() != "identifier" && n.kind() != "self" {
            break;
        }
        let txt = node_text(n, src);
        parts.push(if txt == "self" {
            "this".to_string()
        } else {
            txt.to_string()
        });
        if idx >= 2 && node_text(children[idx - 1], src) == "." {
            idx -= 2;
            continue;
        }
        break;
    }
    if parts.is_empty() {
        return None;
    }
    parts.reverse();
    if parts.len() == 1 {
        if parts[0] == "this" {
            Some(ReceiverExpr::This)
        } else {
            Some(ReceiverExpr::Ident(parts.remove(0)))
        }
    } else {
        Some(ReceiverExpr::FieldChain(parts))
    }
}

fn parse_macro_args(paren_tt: Node<'_>, src: &[u8]) -> Vec<ArgExpr> {
    let raw = node_text(paren_tt, src).trim();
    let inner = raw
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or("")
        .trim();
    if inner.is_empty() {
        return Vec::new();
    }
    split_macro_args(inner)
        .into_iter()
        .map(|(_, piece)| classify_macro_arg(piece))
        .collect()
}

/// Top-level comma pieces of a macro's inner text with their offsets; a blank last piece (a
/// trailing comma) is dropped.
fn split_macro_args(inner: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut in_str = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (idx, ch) in inner.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = (depth - 1).max(0),
            ',' if depth == 0 => {
                out.push((start, &inner[start..idx]));
                start = idx + 1;
            }
            _ => {}
        }
    }
    if !inner[start..].trim().is_empty() {
        out.push((start, &inner[start..]));
    }
    out
}

fn classify_macro_arg(raw: &str) -> ArgExpr {
    let s = raw.trim();
    if s.starts_with('"') && s.ends_with('"') {
        ArgExpr::Literal(PrimitiveType::String)
    } else if s == "true" || s == "false" {
        ArgExpr::Literal(PrimitiveType::Bool)
    } else if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit() || b == b'_') {
        ArgExpr::Literal(PrimitiveType::Int)
    } else if !s.is_empty()
        && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && s.as_bytes()[0].is_ascii_alphabetic()
    {
        ArgExpr::Ident(s.to_string())
    } else {
        ArgExpr::Unknown
    }
}

/// A same-file `macro_rules!` rule reduced to what the resolver needs.
struct MacroRule {
    /// The comma pieces before the repetition (a variable `$x`, or literal text), then the
    /// repeated variable (`rep`).
    lead: Vec<String>,
    rep: Option<String>,
    /// Every variable is an `expr`: an argument that is none is an error, not the next rule's.
    exprs: bool,
    calls: Vec<BodyCall>,
    /// Variables written after `fn` in the body.
    fns: Vec<String>,
}

impl MacroRule {
    fn fits(&self, args: &[&str]) -> bool {
        let n = self.lead.len();
        (args.len() == n || self.rep.is_some() && args.len() > n)
            && (self.lead.iter().zip(args)).all(|(l, a)| l.starts_with('$') || l == a)
    }
}

/// A `macro_rules!` definition: where it is written, the end of its block or module, and its
/// rules (`None`: one of them has a matcher we do not read).
struct MacroDef {
    at: usize,
    end: usize,
    rules: Vec<Option<MacroRule>>,
}

/// A call in a macro body on a variable (`$o.m()`, `$t::m()`, `<$t>::m()`).
struct BodyCall {
    var: String,
    method: String,
    on_type: bool,
    /// Where `method` is written: the line and byte of the weak body site.
    line: usize,
    byte: usize,
    repeated: bool,
}

/// `(lead, rep, exprs)` of a matcher; `None`: a piece that mixes a variable with other tokens
/// (`$k:expr => $v:expr`, `mut $x:ident`), or more than one repeated variable.
fn macro_matcher(left: Node<'_>, src: &[u8]) -> Option<(Vec<String>, Option<String>, bool)> {
    let (mut lead, mut rep, mut exprs) = (Vec::new(), None, true);
    let mut piece: Option<String> = None;
    let mut c = left.walk();
    let kids: Vec<_> = left.children(&mut c).collect();
    for &k in kids.get(1..kids.len().saturating_sub(1))? {
        match k.kind() {
            "token_repetition_pattern" => {
                let (mut vars, mut other, mut stack) = (Vec::new(), false, vec![k]);
                while let Some(n) = stack.pop() {
                    if n.kind() == "token_binding_pattern" {
                        vars.push(n);
                    } else if n.child_count() == 0 {
                        other |= !matches!(
                            node_text(n, src),
                            "$" | "(" | ")" | "," | "*" | "+" | "?" | "$("
                        );
                    } else {
                        let mut c = n.walk();
                        stack.extend(n.children(&mut c));
                    }
                }
                match vars[..] {
                    _ if other => return None,
                    [] => {}
                    [v] if rep.is_none() => {
                        rep = Some(node_text(v.child_by_field_name("name")?, src).to_string());
                        exprs &= v
                            .child_by_field_name("type")
                            .is_some_and(|t| node_text(t, src) == "expr");
                    }
                    _ => return None,
                }
            }
            "," => lead.extend(piece.take()),
            _ if rep.is_some() || piece.is_some() => return None,
            "token_binding_pattern" => {
                piece = Some(node_text(k.child_by_field_name("name")?, src).to_string());
                exprs &= k
                    .child_by_field_name("type")
                    .is_some_and(|t| node_text(t, src) == "expr");
            }
            _ => piece = Some(node_text(k, src).to_string()),
        }
    }
    lead.extend(piece);
    Some((lead, rep, exprs))
}

fn macro_rule(rule: Node<'_>, src: &[u8]) -> Option<MacroRule> {
    let right = rule.child_by_field_name("right")?;
    let (lead, rep, exprs) = macro_matcher(rule.child_by_field_name("left")?, src)?;
    let mut toks: Vec<(&str, usize, bool, usize)> = Vec::new();
    let mut stack = vec![(right, false)];
    while let Some((n, in_rep)) = stack.pop() {
        if n.child_count() == 0 {
            toks.push((
                node_text(n, src),
                n.start_position().row + 1,
                in_rep,
                n.start_byte(),
            ));
            continue;
        }
        let rep_here = in_rep || n.kind() == "token_repetition";
        let mut c = n.walk();
        let kids: Vec<_> = n.children(&mut c).collect();
        stack.extend(kids.into_iter().rev().map(|k| (k, rep_here)));
    }
    let var = |t: &str| t.starts_with('$') && t.len() > 1;
    let (mut calls, mut fns) = (Vec::new(), Vec::new());
    for (i, &(t, ..)) in toks.iter().enumerate() {
        let at = |k: usize| toks.get(i + k).map(|x| x.0).unwrap_or("");
        if t == "fn" && var(at(1)) {
            fns.push(at(1).to_string());
        }
        let Some(&(m, line, repeated, byte)) = toks.get(i + 2) else {
            continue;
        };
        let is_m = m
            .chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_');
        if var(t) && is_m && at(3) == "(" && matches!(at(1), "." | "::") {
            calls.push(BodyCall {
                var: t.to_string(),
                method: m.to_string(),
                on_type: at(1) == "::",
                line,
                byte,
                repeated,
            });
        }
        if t == "<" && var(at(1)) && at(2) == ">" && at(3) == "::" && at(5) == "(" {
            let (mm, line, repeated, byte) = toks.get(i + 4).copied().unwrap_or(("", 0, false, 0));
            calls.push(BodyCall {
                var: at(1).to_string(),
                method: mm.to_string(),
                on_type: true,
                line,
                byte,
                repeated,
            });
        }
    }
    Some(MacroRule {
        lead,
        rep,
        exprs,
        calls,
        fns,
    })
}

/// The receiver a macro argument becomes, from its text alone (`None`: not a plain name/path).
fn macro_arg_receiver(arg: &str, on_type: bool) -> Option<ReceiverExpr> {
    let arg = arg.trim();
    let parts: Vec<&str> = arg.split(['.', ':']).filter(|p| !p.is_empty()).collect();
    if parts.is_empty() || !parts.iter().all(|p| p.chars().all(is_ident)) {
        return None;
    }
    let (dots, colons) = (arg.contains('.'), arg.contains("::"));
    if dots && colons || arg.replace("::", "").contains(':') {
        return None;
    }
    let last = parts.last()?.to_string();
    if on_type {
        return (!dots).then_some(ReceiverExpr::Ident(last));
    }
    if colons {
        let path = (parts.len() > 1).then(|| parts[..parts.len() - 1].join("::"));
        return ctor_of(path, &last).map(ReceiverExpr::Constructed);
    }
    match parts.as_slice() {
        ["self"] => Some(ReceiverExpr::This),
        [one] => Some(ReceiverExpr::Ident((*one).to_string())),
        _ => Some(ReceiverExpr::FieldChain(
            parts
                .iter()
                .map(|p| if *p == "self" { "this" } else { p }.to_string())
                .collect(),
        )),
    }
}

/// Turns each invocation of a `macro_rules!` of THIS file into ordinary facts: a call and a weak
/// body-line site per body call on an argument, and a function for a generated `fn $name`.
// shortcut: a macro of another file or crate is not expanded (found by name only it would guess);
// a macro calling a macro is not expanded.
fn expand_macros(root: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    if !src.windows(12).any(|w| w == b"macro_rules!") {
        return;
    }
    let mut defs: HashMap<&str, Vec<MacroDef>> = HashMap::new();
    let mut invs = Vec::new();
    // Each node with the end of the block, module or impl around it and the impl it is in.
    let mut stack = vec![(root, root.end_byte(), None)];
    while let Some((n, end, imp)) = stack.pop() {
        match n.kind() {
            "macro_definition" => {
                let Some(name) = n.child_by_field_name("name") else {
                    continue;
                };
                let mut c = n.walk();
                let rules = n
                    .children(&mut c)
                    .filter(|k| k.kind() == "macro_rule")
                    .map(|k| macro_rule(k, src))
                    .collect();
                let at = n.start_byte();
                (defs.entry(node_text(name, src)).or_default()).push(MacroDef { at, end, rules });
                continue;
            }
            "macro_invocation" => invs.push((n, imp)),
            _ => {}
        }
        let end = match n.kind() {
            "block" | "declaration_list" => n.end_byte(),
            _ => end,
        };
        let imp = match n.kind() {
            "impl_item" => Some(n),
            "block" => None,
            _ => imp,
        };
        let mut c = n.walk();
        let kids: Vec<_> = n.children(&mut c).collect();
        stack.extend(kids.into_iter().rev().map(|k| (k, end, imp)));
    }
    let nsyms = facts.symbols.len();
    let mut body_sites = std::collections::HashSet::new();
    for (inv, imp) in invs {
        let (Some(mac), Some(tt)) = (inv.child_by_field_name("macro"), {
            let mut c = inv.walk();
            inv.children(&mut c).find(|k| k.kind() == "token_tree")
        }) else {
            continue;
        };
        // Textual scope: the last definition before the call whose block or module holds it.
        // Else an exported one (`#[macro_export]`, `#[macro_use]`) may be meant: a guess.
        let mac = node_text(mac, src);
        let own = ["crate::", "self::", "super::"];
        let name = own.iter().find_map(|p| mac.strip_prefix(p)).unwrap_or(mac);
        let Some(ds) = defs.get(name) else {
            continue;
        };
        let here = inv.start_byte();
        let seen = (ds.iter().filter(|_| name == mac))
            .filter(|d| d.at < here && here < d.end)
            .max_by_key(|d| d.at);
        let ds: Vec<&MacroDef> = seen.map_or_else(|| ds.iter().collect(), |d| vec![d]);
        let raw = node_text(tt, src).trim();
        let inner = raw.get(1..raw.len().saturating_sub(1)).unwrap_or("").trim();
        let args: Vec<&str> = split_macro_args(inner)
            .into_iter()
            .map(|(_, a)| a.trim())
            .collect();
        let all = || ds.iter().flat_map(|d| &d.rules);
        let mut fits: Vec<&MacroRule> = all().flatten().filter(|r| r.fits(&args)).collect();
        // The first rule that matches is expanded; which one that is may stay open.
        let sure = seen.is_some()
            && all().all(Option::is_some)
            && (fits.len() == 1 || fits.first().is_some_and(|r| r.exprs));
        if sure {
            fits.truncate(1);
        }
        for rule in fits {
            let at = inv.start_byte();
            let sym = (0..nsyms)
                .filter(|&i| {
                    let s = facts.symbols[i].span;
                    s.start_byte <= at && at < s.end_byte
                })
                .min_by_key(|&i| facts.symbols[i].span.end_byte - facts.symbols[i].span.start_byte);
            let owner = sym.and_then(|i| facts.symbols[i].owner_type.clone());
            let arg_of = |v: &str| -> Vec<&str> {
                if let Some(i) = rule.lead.iter().position(|l| l == v) {
                    args.get(i).copied().into_iter().collect()
                } else if rule.rep.as_deref() == Some(v) {
                    args[rule.lead.len()..].to_vec()
                } else {
                    Vec::new()
                }
            };
            for bc in &rule.calls {
                let (v, repeated) = (&bc.var, &bc.repeated);
                let given = arg_of(v);
                // A repeated variable is only read inside its repetition.
                if rule.rep.as_deref() == Some(v) && !repeated || given.len() > 1 && !repeated {
                    continue;
                }
                for a in given {
                    let Some(receiver) = macro_arg_receiver(a, bc.on_type) else {
                        continue;
                    };
                    if sure {
                        facts.calls.push(CallSite {
                            type_args: Vec::new(),
                            ref_args: 0,
                            callee_name: bc.method.clone(),
                            receiver: Some(receiver.clone()),
                            args: Vec::new(),
                            enclosing_symbol: sym,
                            enclosing_type: owner.clone(),
                            line: inv.start_position().row + 1,
                            byte_offset: at,
                        });
                    }
                    // The body site shows (and is found at) the body line, so a parameter passed on
                    // is typed here: the invocation's scope is not reachable from there.
                    let declared = sym.and_then(|i| {
                        facts.symbols[i]
                            .params
                            .iter()
                            .find(|p| p.name == a.trim())?
                            .type_ref
                            .clone()
                    });
                    let receiver = declared.map_or(receiver, |t| ReceiverExpr::Ident(t.base));
                    // The body is not written in the invoking function: no enclosing symbol.
                    if body_sites.insert((bc.byte, Some(receiver.clone()), owner.clone())) {
                        let site = (bc.method.as_str(), receiver);
                        let scope = (None, owner.as_deref());
                        push_implied(facts, scope, (bc.byte, bc.line), site, "", true);
                    }
                }
            }
            for v in &rule.fns {
                if let [name] = arg_of(v)[..]
                    && !name.is_empty()
                    && name.chars().all(is_ident)
                {
                    // shortcut: parameters, return type and body calls of a generated fn are not read.
                    let named = |f: &str| {
                        let t = imp?.child_by_field_name(f)?;
                        Some(normalize_type_name(node_text(t, src)))
                    };
                    let owner_type = named("type");
                    facts.symbols.push(SymbolDef {
                        name: name.to_string(),
                        kind: match owner_type {
                            Some(_) => SymbolKind::Method,
                            None => SymbolKind::Function,
                        },
                        owner_type,
                        trait_name: named("trait"),
                        params: Vec::new(),
                        return_type: None,
                        signature: compact_signature(src, inv, None),
                        span: node_span(inv),
                        locals: Vec::new(),
                        decl: Decl::default(),
                    });
                }
            }
        }
    }
}

const STD_COLLECTIONS: &[&str] = &["Vec", "VecDeque", "BinaryHeap", "HashSet", "BTreeSet"];

/// `raw`'s type argument between the outer `<` `>`, when there is exactly one.
fn only_type_arg(raw: &str) -> Option<&str> {
    let inner = raw.get(raw.find('<')? + 1..raw.rfind('>')?)?;
    let args = split_top_level(inner, ',');
    (args.len() == 1).then(|| args[0].trim())
}

/// Element types of `Vec::new()` bindings and the expected type of `Default::default()` /
/// `From::from(x)`: sibling nodes of one function decide both, so the extractor settles them
/// and the solver sees an `Explicit` collection and a `T::default()` receiver.
fn expected_pass(root: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    // The call walk only matters for these two shapes; skipping it keeps other files cheap.
    let has = |sp: crate::ir::Span| {
        let text = (src.get(sp.start_byte..sp.end_byte)).and_then(|b| std::str::from_utf8(b).ok());
        text.is_some_and(|t| {
            ["Default::default", "From::from", ".into()", ".parse"]
                .iter()
                .any(|n| t.contains(n))
        })
    };
    let has_coll = |s: &SymbolDef| {
        s.locals.iter().any(|b| {
            matches!(&b.source, TypeSource::Constructed(r) if STD_COLLECTIONS.contains(&r.as_str()))
        })
    };
    for si in 0..facts.symbols.len() {
        let sp = facts.symbols[si].span;
        let calls = has(sp);
        if !calls && !has_coll(&facts.symbols[si]) {
            continue;
        }
        // The def's span starts at its `function_item`; a smaller node at that byte is no fn.
        let Some(n) = root
            .descendant_for_byte_range(sp.start_byte, sp.end_byte)
            .filter(|n| n.kind() == "function_item" && n.start_byte() == sp.start_byte)
        else {
            continue;
        };
        let Some(body) = n.child_by_field_name("body") else {
            continue;
        };
        collection_elements(body, si, src, facts);
        let mut inner = if calls { vec![body] } else { Vec::new() };
        while let Some(m) = inner.pop() {
            if m.kind() == "function_item" {
                continue;
            }
            if m.kind() == "call_expression" {
                default_target(m, si, src, facts);
                conversion_target(m, si, src, facts);
            }
            let mut c = m.walk();
            inner.extend(m.children(&mut c));
        }
    }
}

// shortcut: only unparameterised std collections, the element read from the return type or the
// first push of a constructed value; a pushed variable or call is not typed.
fn collection_elements(body: Node<'_>, si: usize, src: &[u8], facts: &mut FileFacts) {
    let returned = {
        let mut c = body.walk();
        let last = (body.named_children(&mut c))
            .filter(|k| !k.kind().contains("comment"))
            .last();
        last.filter(|l| l.kind() == "identifier")
            .map(|l| node_text(l, src).to_string())
    };
    let ret = (facts.symbols[si].return_type.as_ref()).map(|r| r.raw.clone());
    for li in 0..facts.symbols[si].locals.len() {
        let b = &facts.symbols[si].locals[li];
        let TypeSource::Constructed(raw) = &b.source else {
            continue;
        };
        if !STD_COLLECTIONS.contains(&raw.as_str()) {
            continue;
        }
        let from_ret = ret
            .as_deref()
            .filter(|r| r.split('<').next().map(str::trim) == Some(raw.as_str()))
            .filter(|_| returned.as_deref() == Some(b.name.as_str()))
            .and_then(only_type_arg)
            .map(str::to_string);
        let adds: &[&str] = match raw.as_str() {
            "HashSet" | "BTreeSet" => &["insert"],
            _ => &["push", "push_back", "push_front"],
        };
        let t = from_ret.or_else(|| {
            facts.calls.iter().find_map(|c| {
                let hit = c.enclosing_symbol == Some(si)
                    && c.byte_offset > b.decl_byte
                    && adds.contains(&c.callee_name.as_str())
                    && matches!(&c.receiver, Some(ReceiverExpr::Ident(n)) if *n == b.name);
                match (hit, c.args.last()) {
                    (true, Some(ArgExpr::Constructed(t))) => Some(t.clone()),
                    _ => None,
                }
            })
        });
        if let Some(t) = t {
            let source = TypeSource::Explicit(TypeRef::from_raw(&format!("{raw}<{t}>")));
            facts.symbols[si].locals[li].source = source;
        }
    }
}

/// The call `top.unwrap()` (also `expect`, `unwrap_or`, `unwrap_or_default`) when `m` is its
/// callee `top.unwrap`.
fn unwrapping_call<'a>(m: Node<'a>, top: Node<'a>, src: &[u8]) -> Option<Node<'a>> {
    let field = m.child_by_field_name("field")?;
    let call = m.parent()?;
    (m.child_by_field_name("value") == Some(top)
        && call.child_by_field_name("function") == Some(m)
        && matches!(
            node_text(field, src),
            "unwrap" | "expect" | "unwrap_or" | "unwrap_or_default"
        ))
    .then_some(call)
}

/// `E` of a function returning `Result<T, E>` with an uppercase-initial `E`.
fn result_error_type(sym: Option<&SymbolDef>) -> Option<String> {
    let raw = &sym?.return_type.as_ref()?.raw;
    let inner = raw.trim().strip_prefix("Result<")?.strip_suffix('>')?;
    let [_, e] = split_top_level(inner, ',')[..] else {
        return None;
    };
    let last = normalize_type_name(e);
    (last.starts_with(|c: char| c.is_ascii_uppercase())).then(|| e.trim().to_string())
}

/// Whether path `p` (`io::Error`, `Error`) names something of std, by its root or its import.
fn std_name(p: &str, imports: &[Import]) -> bool {
    let std = |m: &str| matches!(m.split("::").next(), Some("std" | "core" | "alloc"));
    let root = p.split("::").next().unwrap_or(p);
    std(p) || (imports.iter()).any(|i| i.local_name == root && std(&i.module_path))
}

/// The operand `x` of `x?` in a function failing with `e`: `None` when it already fails with
/// `e` (`.ok_or(E::A)?`, `.map_err(E::B)?`: no conversion of the user's runs), else the function
/// it calls (`f`, `self.f`; empty: another), which [`drop_identity_tries`] looks up.
fn try_operand(x: Node<'_>, src: &[u8], e: &str) -> Option<String> {
    let x = unwrap_parens(x);
    let Some(func) = (x.child_by_field_name("function")).filter(|_| x.kind() == "call_expression")
    else {
        return Some(String::new());
    };
    match func.kind() {
        "identifier" => return Some(node_text(func, src).to_string()),
        "field_expression" => {}
        _ => return Some(String::new()),
    }
    let text = |f: &str| {
        func.child_by_field_name(f)
            .map_or("", |n| node_text(n, src))
    };
    let method = text("field");
    if text("value") == "self" {
        return Some(format!("self.{method}"));
    }
    if matches!(method, "ok_or" | "ok_or_else" | "map_err")
        && let Some(a) = x
            .child_by_field_name("arguments")
            .and_then(|a| a.named_child(0))
    {
        let a = match a.kind() {
            "closure_expression" => a.child_by_field_name("body").unwrap_or(a),
            _ => a,
        };
        let made = node_text(a, src).strip_prefix(normalize_type_name(e).as_str());
        if made.is_some_and(|r| r.starts_with(['(', ':', ' ', '{'])) {
            return None;
        }
    }
    Some(String::new())
}

/// `f()?` where `f`, of this file, fails with the caller's own error type: `From<T> for T` runs,
/// not the user's impl. After the walk, when every function of the file is known.
fn drop_identity_tries(facts: &mut FileFacts) {
    let error = |i: Option<usize>| result_error_type(i.and_then(|i| facts.symbols.get(i)));
    let mut dead = std::collections::HashSet::new();
    for r in facts.generics.rust_implied.iter() {
        if r.callee != "from" || r.member.is_empty() {
            continue;
        }
        let Some(site) =
            (facts.method_refs.iter()).find(|c| c.byte_offset == r.at && c.callee_name == "from")
        else {
            continue;
        };
        let (own, name) = match r.member.strip_prefix("self.") {
            Some(n) => (site.enclosing_type.as_deref(), n),
            None => (None, r.member.as_str()),
        };
        let mut fns = (0..facts.symbols.len()).filter(|&i| {
            facts.symbols[i].name == name && facts.symbols[i].owner_type.as_deref() == own
        });
        let f = fns.next().filter(|_| fns.next().is_none());
        if f.is_some() && error(f) == error(site.enclosing_symbol) {
            dead.insert(r.at);
        }
    }
    let live = |callee: &str, at: usize| callee != "from" || !dead.contains(&at);
    facts
        .method_refs
        .retain(|c| live(&c.callee_name, c.byte_offset));
    facts
        .generics
        .rust_implied
        .retain(|r| live(&r.callee, r.at));
}

/// Whether `node` sits in a closure of its function (its `?` returns from the closure).
fn in_closure(node: Node<'_>) -> bool {
    let mut cur = node.parent();
    while let Some(p) = cur.filter(|p| p.kind() != "function_item") {
        if p.kind() == "closure_expression" {
            return true;
        }
        cur = p.parent();
    }
    false
}

/// A call std makes on type `t` (`T::from(..)`, `T::from_str(..)`): method, trait, guess.
fn conversion_site<'f>(
    facts: &'f mut FileFacts,
    (cur_sym, cur_type): (Option<usize>, Option<&str>),
    (byte_offset, line): (usize, usize),
    t: &str,
    (method, via, weak): (&str, &str, bool),
) -> &'f mut RustImplied {
    let site = (method, ReceiverExpr::Ident(t.to_string()));
    push_implied(
        facts,
        (cur_sym, cur_type),
        (byte_offset, line),
        site,
        via,
        weak,
    )
}

/// The type a value is expected to have: the annotation of the `let` it initialises, or the
/// parameter of a free function declared once in the file that takes it as argument.
fn expected_type(node: Node<'_>, src: &[u8], facts: &FileFacts) -> Option<String> {
    let parent = node.parent()?;
    match parent.kind() {
        "let_declaration" => {
            let ty = parent.child_by_field_name("type")?;
            (parent.child_by_field_name("value")?.id() == node.id())
                .then(|| normalize_type_name(node_text(ty, src)))
        }
        "arguments" => {
            let name = parent.parent()?.child_by_field_name("function")?;
            let name = (name.kind() == "identifier").then(|| node_text(name, src))?;
            let i = named(parent).iter().position(|a| a.id() == node.id())?;
            free_param_type(name, i, facts)
        }
        _ => None,
    }
}

/// `x.into()` and `s.parse()` whose target the context names: the user's `T::from` /
/// `T::from_str` runs.
fn conversion_target(call: Node<'_>, si: usize, src: &[u8], facts: &mut FileFacts) {
    let Some(f) = call
        .child_by_field_name("function")
        .filter(|f| f.kind() == "field_expression")
    else {
        return;
    };
    let (Some(field), Some(value)) = (
        f.child_by_field_name("field"),
        f.child_by_field_name("value"),
    ) else {
        return;
    };
    let name = node_text(field, src);
    if !matches!(name, "into" | "parse")
        || named_child_count(call.child_by_field_name("arguments")) != 0
        || (name == "into" && parse_receiver(value, src).is_none())
    {
        return;
    }
    let (t, method, via) = if name == "into" {
        (expected_type(call, src, facts), "from", "From")
    } else {
        // `parse().unwrap()`, `?`: the value of the whole chain is what is annotated.
        let mut top = call;
        while let Some(p) = top.parent() {
            match p.kind() {
                "try_expression" => top = p,
                "field_expression" => match unwrapping_call(p, top, src) {
                    Some(c) => top = c,
                    None => break,
                },
                _ => break,
            }
        }
        let t = if top.id() == call.id() {
            // `let r: Result<Port, _> = s.parse()`.
            let ann = call
                .parent()
                .filter(|p| p.kind() == "let_declaration")
                .filter(|p| p.child_by_field_name("value") == Some(call))
                .and_then(|p| p.child_by_field_name("type"))
                .map(|ty| node_text(ty, src));
            ann.filter(|a| a.trim_start().starts_with("Result<"))
                .and_then(|a| a.get(a.find('<')? + 1..a.rfind('>')?))
                .and_then(|inner| split_top_level(inner, ',').first().copied())
                .map(normalize_type_name)
        } else {
            expected_type(top, src, facts)
        };
        (t, "from_str", "FromStr")
    };
    let weak = name == "parse" && !is_str(f, src, Some(si), facts);
    let Some(t) = t.filter(|t| t.starts_with(|c: char| c.is_ascii_uppercase())) else {
        return;
    };
    let sym = &facts.symbols[si];
    if sym.decl.type_params.iter().any(|(p, _)| *p == t) {
        return;
    }
    let cur_type = sym.owner_type.clone();
    let at = (field.start_byte(), field.start_position().row + 1);
    conversion_site(
        facts,
        (Some(si), cur_type.as_deref()),
        at,
        &t,
        (method, via, weak),
    );
}

/// Whether the receiver of method access `func` is written as a string: a literal, or a
/// parameter or local typed `str` / `String` (another type may have its own `parse`).
fn is_str(func: Node<'_>, src: &[u8], sym: Option<usize>, facts: &FileFacts) -> bool {
    let Some(x) = func.child_by_field_name("value").map(unwrap_parens) else {
        return false;
    };
    let named = |t: &TypeRef| matches!(normalize_type_name(&t.raw).as_str(), "str" | "String");
    match x.kind() {
        "string_literal" | "raw_string_literal" => true,
        "identifier" => (sym.and_then(|i| facts.symbols.get(i))).is_some_and(|s| {
            let n = node_text(x, src);
            match local_at(s, n, x.start_byte()) {
                Some(l) => match &l.source {
                    TypeSource::Explicit(t) => named(t),
                    TypeSource::Literal(p) => matches!(p, PrimitiveType::String),
                    _ => false,
                },
                None => {
                    (s.params.iter()).any(|p| p.name == n && p.type_ref.as_ref().is_some_and(named))
                }
            }
        }),
        _ => false,
    }
}

/// `Default::default()` / `From::from(x)` read as `T::default()` where the let annotation or the
/// collection it is pushed into names `T`; without a `T` the site stays as it is.
fn default_target(call: Node<'_>, si: usize, src: &[u8], facts: &mut FileFacts) {
    let Some(f) =
        (call.child_by_field_name("function")).filter(|f| f.kind() == "scoped_identifier")
    else {
        return;
    };
    let path = f.child_by_field_name("path").map(|p| node_text(p, src));
    let name = f.child_by_field_name("name").map(|p| node_text(p, src));
    if !matches!(
        (path, name),
        (Some("Default"), Some("default")) | (Some("From"), Some("from"))
    ) {
        return;
    }
    let Some(parent) = call.parent() else {
        return;
    };
    let mut bind = None;
    let t = match parent.kind() {
        "let_declaration" if parent.child_by_field_name("type").is_none() => {
            let pat = parent.child_by_field_name("pattern");
            let x = pat
                .filter(|p| p.kind() == "identifier")
                .map(|p| node_text(p, src));
            bind = x.map(|x| (x, parent.start_byte()));
            x.and_then(|x| later_param_type(x, parent.end_byte(), si, facts))
        }
        "let_declaration" => (parent.child_by_field_name("value"))
            .filter(|v| v.id() == call.id())
            .and_then(|_| parent.child_by_field_name("type"))
            .map(|ty| normalize_type_name(node_text(ty, src))),
        "arguments" => (parent.parent())
            .and_then(|c| c.child_by_field_name("function"))
            .filter(|f| f.kind() == "field_expression")
            .and_then(|f| {
                let field = node_text(f.child_by_field_name("field")?, src);
                let v = (f.child_by_field_name("value")).filter(|v| v.kind() == "identifier")?;
                if !["push", "push_back", "push_front", "insert"].contains(&field) {
                    return None;
                }
                let n = node_text(v, src);
                let b = (facts.symbols[si].locals.iter())
                    .filter(|b| b.name == n && b.decl_byte < call.start_byte())
                    .max_by_key(|b| b.decl_byte)?;
                match &b.source {
                    TypeSource::Explicit(r) => only_type_arg(&r.raw).map(normalize_type_name),
                    _ => None,
                }
            }),
        _ => None,
    };
    // A type parameter or a primitive has no `default` listed in the code.
    let generic = |t: &str| {
        !t.starts_with(|c: char| c.is_ascii_uppercase())
            || (facts.symbols[si].decl.type_params.iter()).any(|(p, _)| p == t)
    };
    let Some(t) = t.filter(|t| !generic(t)) else {
        return;
    };
    let at = call.start_byte();
    for c in facts.calls.iter_mut() {
        if c.byte_offset == at && c.enclosing_symbol == Some(si) {
            c.receiver = Some(ReceiverExpr::Ident(t.clone()));
        }
    }
    // Only the binding made by this very `let` takes the type (its value is this call).
    if let Some((x, at)) = bind {
        for b in facts.symbols[si].locals.iter_mut() {
            if b.name == x && b.decl_byte == at {
                b.source = TypeSource::Explicit(TypeRef::from_raw(&t));
            }
        }
    }
}

/// The type of the parameter that the first later free call `f(.., &x, ..)` passes `x` to.
// shortcut: the callee is declared in this file; a function of another file leaves the value
// untyped (06h D's `FnParam` could carry it).
fn later_param_type(x: &str, after: usize, si: usize, facts: &FileFacts) -> Option<String> {
    let (name, i) = facts.calls.iter().find_map(|c| {
        let ok = c.enclosing_symbol == Some(si) && c.receiver.is_none() && c.byte_offset > after;
        let i = c
            .args
            .iter()
            .position(|a| matches!(a, ArgExpr::Ident(n) if n == x))?;
        ok.then_some((c.callee_name.as_str(), i))
    })?;
    free_param_type(name, i, facts)
}

/// The type of parameter `i` of the one free function `name` of this file; a generic function's
/// is not known here (its parameter reads as the bound: `t: &T` with `T: Debug` is `Debug`).
fn free_param_type(name: &str, i: usize, facts: &FileFacts) -> Option<String> {
    let mut fns = facts.symbols.iter().filter(|s| {
        s.name == name && s.owner_type.is_none() && matches!(s.kind, SymbolKind::Function)
    });
    let f = fns.next().filter(|_| fns.next().is_none())?;
    let t = &f.params.get(i)?.type_ref.as_ref()?.raw;
    let open = !f.decl.type_params.is_empty() || t.contains("impl ");
    (!open).then(|| normalize_type_name(t))
}

/// The types of the values an `if` / `match` expression may give, pushed to `out`. `false`: a
/// branch has no value we can type (or an `if` has no `else`), so the whole is untyped.
// shortcut: branches are typed by infer_expr_source only; a branch that is a block of
// statements ending in a call is typed as that call, not by flow.
fn branch_sources(node: Node<'_>, src: &[u8], out: &mut Vec<TypeSource>) -> bool {
    let diverges = |e: Node<'_>| match e.kind() {
        "return_expression" | "break_expression" | "continue_expression" => true,
        "macro_invocation" => e.child_by_field_name("macro").is_some_and(|m| {
            let m = node_text(m, src).rsplit("::").next();
            m.is_some_and(|m| {
                ["bail", "panic", "unreachable", "todo", "unimplemented"].contains(&m)
            })
        }),
        _ => false,
    };
    let leaf = |e: Node<'_>, out: &mut Vec<TypeSource>| match e.kind() {
        _ if diverges(e) => true,
        "if_expression" | "match_expression" => branch_sources(e, src, out),
        "block" => {
            let mut c = e.walk();
            let last = (e.named_children(&mut c))
                .filter(|k| !k.kind().contains("comment"))
                .last();
            let Some(last) = last else { return false };
            if last.kind() == "expression_statement" {
                // A trailing `return;` / `break;` diverges; any other `x;` gives no value.
                return last.named_child(0).is_some_and(diverges);
            }
            if matches!(last.kind(), "let_declaration" | "empty_statement")
                || last.kind().ends_with("_item")
            {
                return false;
            }
            match last.kind() {
                _ if diverges(last) => true,
                "if_expression" | "match_expression" => branch_sources(last, src, out),
                _ => infer_expr_source(last, src).map(|s| out.push(s)).is_some(),
            }
        }
        _ => infer_expr_source(e, src).map(|s| out.push(s)).is_some(),
    };
    match node.kind() {
        "if_expression" => {
            let Some(alt) = node.child_by_field_name("alternative") else {
                return false;
            };
            let Some(cons) = node.child_by_field_name("consequence") else {
                return false;
            };
            alt.named_child(0)
                .is_some_and(|a| leaf(cons, out) && leaf(a, out))
        }
        "match_expression" => {
            let Some(body) = node.child_by_field_name("body") else {
                return false;
            };
            let mut c = body.walk();
            let arms: Vec<_> = (body.named_children(&mut c))
                .filter(|a| a.kind() == "match_arm")
                .collect();
            !arms.is_empty()
                && arms.iter().all(|a| {
                    let Some(mut v) = a.child_by_field_name("value") else {
                        return false;
                    };
                    // `Look::Match(m) => m`, `=> { m }`: what the arm's own pattern binds.
                    if v.kind() == "block"
                        && v.named_child_count() == 1
                        && let Some(only) = v.named_child(0).filter(|n| n.kind() == "identifier")
                    {
                        v = only;
                    }
                    let mut bound = Vec::new();
                    if v.kind() == "identifier"
                        && let Some(pat) =
                            (a.child_by_field_name("pattern")).and_then(|p| p.named_child(0))
                    {
                        let whole = node.child_by_field_name("value");
                        let whole = whole.and_then(|w| infer_expr_source(w, src));
                        bind_pattern(pat, whole, None, src, &[], true, &mut bound);
                    }
                    let name = node_text(v, src);
                    match bound.into_iter().find(|(n, _)| n == name) {
                        Some((_, s)) => {
                            out.push(s);
                            true
                        }
                        None => leaf(v, out),
                    }
                })
        }
        _ => false,
    }
}

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_rust_wrappers(node);
    match node.kind() {
        "if_expression" | "match_expression" => {
            let mut all = Vec::new();
            if !branch_sources(node, src, &mut all) {
                return None;
            }
            let first = all.pop()?;
            Some(all.into_iter().fold(first, |a, b| TypeSource::either(b, a)))
        }
        "struct_expression" => node
            .child_by_field_name("name")
            .map(|n| TypeSource::Constructed(literal_type_name(n, src))),
        // `Priority::High`: a value of its enum.
        "scoped_identifier" if variant_path(node, src) => {
            ctor_type(node, src).map(TypeSource::Constructed)
        }
        "call_expression" => {
            let (func, type_args) =
                callee(unwrap_parens(node.child_by_field_name("function")?), src);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "field_expression" => {
                    let method = node_text(func.child_by_field_name("field")?, src).to_string();
                    if method == "parse"
                        && let [t] = type_args.as_slice()
                    {
                        return Some(TypeSource::Constructed(t.clone()));
                    }
                    // std `Iterator::collect::<B>` returns `B`.
                    if method == "collect"
                        && let [t] = type_args.as_slice()
                    {
                        return Some(TypeSource::Explicit(TypeRef::from_raw(t)));
                    }
                    let receiver = func
                        .child_by_field_name("value")
                        .and_then(|v| parse_receiver(v, src));
                    Some(TypeSource::CallReturn {
                        receiver,
                        method,
                        arg_count,
                    })
                }
                "scoped_identifier" => {
                    let method = node_text(func.child_by_field_name("name")?, src).to_string();
                    let type_name = func
                        .child_by_field_name("path")
                        .map(|p| normalize_type_name(node_text(path_type(p).0, src)));
                    if let Some(r) = smart_ptr_new(func, node, src) {
                        return Some(TypeSource::Receiver(r));
                    }
                    if let Some(t) = ctor_type(func, src) {
                        return Some(TypeSource::Constructed(t));
                    }
                    if method == "default" && type_name.as_deref() == Some("Default") {
                        return Some(TypeSource::Literal(PrimitiveType::Null));
                    }
                    Some(TypeSource::CallReturn {
                        // Keep lowercase module paths (`storage::open()`) so the resolver can
                        // restrict the lookup to that module.
                        receiver: type_name.map(ReceiverExpr::Ident),
                        method,
                        arg_count,
                    })
                }
                // `Some(it)`, `Ok(it)`: an option or result resolves to what it holds.
                "identifier" if matches!(node_text(func, src), "Some" | "Ok") => {
                    infer_expr_source(node.child_by_field_name("arguments")?.named_child(0)?, src)
                }
                "identifier" if tuple_ctor(node_text(func, src)) => {
                    Some(TypeSource::Constructed(node_text(func, src).to_string()))
                }
                "identifier" => Some(TypeSource::CallReturn {
                    receiver: None,
                    method: node_text(func, src).to_string(),
                    arg_count,
                }),
                _ => None,
            }
        }
        "field_expression" => {
            let val = node.child_by_field_name("value")?;
            let field = node.child_by_field_name("field")?;
            Some(TypeSource::FieldAccess {
                receiver: parse_receiver(val, src)?,
                field: node_text(field, src).to_string(),
            })
        }
        // `let mut found = None;`: no value yet, what is assigned later decides.
        "identifier" if node_text(node, src) == "None" => {
            Some(TypeSource::Literal(PrimitiveType::Null))
        }
        // `[Order(1), Order(2)]`, `[x; n]`: `[T]` of the first element.
        "array_expression" => {
            let first = named(node)
                .into_iter()
                .find(|c| !matches!(c.kind(), "line_comment" | "block_comment"))?;
            element_type_text(first, src).map(|t| TypeSource::Constructed(format!("[{t}]")))
        }
        "macro_invocation"
            if node
                .child_by_field_name("macro")
                .is_some_and(|m| node_text(m, src) == "vec") =>
        {
            // shortcut: vec![] elements by ctor name only (no paths, calls or literals); upgrade
            // when repo rows show vec! of other values.
            let tree = named(node).into_iter().find(|c| c.kind() == "token_tree")?;
            let mut cursor = tree.walk();
            let toks: Vec<Node<'_>> = tree.children(&mut cursor).collect();
            let inner = toks.get(1..toks.len().checked_sub(1)?)?;
            token_elem_type(inner, src).map(|t| TypeSource::Constructed(format!("Vec<{t}>")))
        }
        // `(Invoice, Order(6))`: the tuple type, `_` for an element of unknown type.
        "tuple_expression" => {
            let mut cursor = node.walk();
            let elems: Vec<String> = node
                .named_children(&mut cursor)
                .filter(|c| !matches!(c.kind(), "line_comment" | "block_comment"))
                .map(|c| element_type_text(c, src).unwrap_or_else(|| "_".to_string()))
                .collect();
            elems
                .iter()
                .any(|t| t != "_")
                .then(|| TypeSource::Constructed(format!("({})", elems.join(", "))))
        }
        "identifier" => Some(TypeSource::Alias(node_text(node, src).to_string())),
        _ => parse_literal(node).map(TypeSource::Literal),
    }
}

/// The type of the first element in the macro tokens `toks` (up to the first top-level `,` / `;`):
/// `Name`, `Name(..)`, `Name{..}`, or a `(..)` tuple of those (`_` for an unknown part).
fn token_elem_type(toks: &[Node<'_>], src: &[u8]) -> Option<String> {
    let end = toks
        .iter()
        .position(|t| matches!(t.kind(), "," | ";"))
        .unwrap_or(toks.len());
    let open =
        |t: &Node<'_>| t.kind() == "token_tree" && node_text(*t, src).starts_with(['(', '{']);
    match &toks[..end] {
        [id] | [id, _] if id.kind() == "identifier" && tuple_ctor(node_text(*id, src)) => {
            match toks[..end].get(1) {
                Some(t) if !open(t) => None,
                _ => Some(node_text(*id, src).to_string()),
            }
        }
        [tt] if node_text(*tt, src).starts_with('(') => {
            let mut cursor = tt.walk();
            let inner: Vec<Node<'_>> = tt.children(&mut cursor).collect();
            let inner = inner.get(1..inner.len().checked_sub(1)?)?;
            let parts: Vec<String> = inner
                .split(|t| t.kind() == ",")
                .filter(|run| !run.is_empty())
                .map(|run| token_elem_type(run, src).unwrap_or_else(|| "_".to_string()))
                .collect();
            parts
                .iter()
                .any(|t| t != "_")
                .then(|| format!("({})", parts.join(", ")))
        }
        _ => None,
    }
}

/// `MOD_*` bits of a fn: `#[cfg]`, the `self` parameter's kind, no body.
fn fn_modifiers(node: Node<'_>, src: &[u8]) -> u16 {
    let mut mods = if has_cfg_attr(node, src) { MOD_CFG } else { 0 };
    if node.child_by_field_name("body").is_none() {
        mods |= MOD_NO_BODY;
    }
    if let Some(params) = node.child_by_field_name("parameters") {
        let mut cur = params.walk();
        if let Some(sp) = params
            .named_children(&mut cur)
            .find(|p| p.kind() == "self_parameter")
        {
            mods |= MOD_SELF;
            let mut c2 = sp.walk();
            let kids: Vec<_> = sp.children(&mut c2).collect();
            if kids.iter().any(|k| k.kind() == "&") {
                mods |= MOD_SELF_REF;
                if kids.iter().any(|k| k.kind() == "mutable_specifier") {
                    mods |= MOD_SELF_MUT;
                }
            }
        }
    }
    mods
}

/// An attribute `#[cfg(..)]` among the item's preceding attributes (`cfg_attr` does not count).
fn has_cfg_attr(node: Node<'_>, src: &[u8]) -> bool {
    let mut prev = node.prev_named_sibling();
    while let Some(p) = prev {
        match p.kind() {
            "attribute_item" => {
                let mut cur = p.walk();
                let is_cfg = p.named_children(&mut cur).any(|a| {
                    a.kind() == "attribute"
                        && a.named_child(0)
                            .is_some_and(|path| node_text(path, src) == "cfg")
                });
                if is_cfg {
                    return true;
                }
            }
            "line_comment" | "block_comment" => {}
            _ => return false,
        }
        prev = p.prev_named_sibling();
    }
    false
}

/// `#[test]`, `#[tokio::test]`, or anything inside a `#[cfg(test)] mod`.
fn in_test_code(node: Node<'_>, src: &[u8]) -> bool {
    let mut cur = Some(node);
    while let Some(n) = cur {
        if matches!(n.kind(), "function_item" | "mod_item" | "impl_item") {
            let mut prev = n.prev_named_sibling();
            while let Some(p) = prev {
                match p.kind() {
                    "attribute_item" => {
                        let inner = node_text(p, src)
                            .trim_start_matches("#[")
                            .trim_end_matches(']')
                            .trim();
                        let path = inner.split('(').next().unwrap_or(inner);
                        if inner == "cfg(test)" || path.rsplit("::").next() == Some("test") {
                            return true;
                        }
                    }
                    "line_comment" | "block_comment" => {}
                    _ => break,
                }
                prev = p.prev_named_sibling();
            }
        }
        cur = n.parent();
    }
    false
}

fn parse_receiver(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    memo_receiver(node, src, 0, || parse_receiver_uncached(node, src))
}

fn parse_receiver_uncached(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let Some(_link) = receiver_link() else {
        return Some(ReceiverExpr::Unknown);
    };
    let node = unwrap_parens(node);
    // `v[i]` is an element of `v`, `v[a..b]` a slice of it.
    if node.kind() == "index_expression"
        && let (Some(base), Some(i)) = (node.named_child(0), node.named_child(1))
        && i.kind() != "range_expression"
    {
        return Some(ReceiverExpr::Element(Arc::new(parse_receiver(base, src)?)));
    }
    let node = unwrap_rust_wrappers(node);
    match node.kind() {
        "self" => Some(ReceiverExpr::This),
        "identifier" => {
            let txt = node_text(node, src);
            if txt == "self" {
                Some(ReceiverExpr::This)
            } else {
                Some(ReceiverExpr::Ident(txt.to_string()))
            }
        }
        "struct_expression" => node
            .child_by_field_name("name")
            .map(|n| ReceiverExpr::Constructed(literal_type_name(n, src))),
        "unary_expression" if node.child(0).is_some_and(|c| c.kind() == "*") => {
            let x = parse_receiver(node.named_child(0)?, src)?;
            Some(ReceiverExpr::Star(Arc::new(x), node.start_byte()))
        }
        "scoped_identifier" if variant_path(node, src) => {
            ctor_type(node, src).map(ReceiverExpr::Constructed)
        }
        // `crate::defs::FLAGS`: written with its path, so no local or constant of the file is it.
        "scoped_identifier" => {
            let n = node_text(node.child_by_field_name("name")?, src);
            let path = node_text(node.child_by_field_name("path")?, src);
            let module = (path.rsplit("::").next())
                .is_some_and(|p| p.starts_with(|c: char| c.is_ascii_lowercase()));
            (module && n.len() > 1 && !n.contains(char::is_lowercase))
                .then(|| ReceiverExpr::Ident(format!("{path}::{n}")))
        }
        "field_expression" => {
            let mut chain = Vec::new();
            collect_field_chain(node, src, &mut chain);
            if chain.is_empty() {
                None
            } else {
                Some(ReceiverExpr::FieldChain(chain))
            }
        }
        "call_expression" => {
            let (func, type_args) =
                callee(unwrap_parens(node.child_by_field_name("function")?), src);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "field_expression" => {
                    let method = node_text(func.child_by_field_name("field")?, src).to_string();
                    // std `str::parse::<T>` yields `T`.
                    // shortcut: a repository type's own generic `parse::<T>()` is read as std's.
                    if method == "parse"
                        && let [t] = type_args.as_slice()
                    {
                        return Some(ReceiverExpr::Constructed(t.clone()));
                    }
                    let receiver = func
                        .child_by_field_name("value")
                        .and_then(|v| parse_receiver(v, src))
                        .map(Arc::new);
                    Some(ReceiverExpr::CallChain {
                        receiver,
                        method,
                        arg_count,
                    })
                }
                "scoped_identifier" => {
                    let method = node_text(func.child_by_field_name("name")?, src).to_string();
                    let path = func
                        .child_by_field_name("path")
                        .and_then(|p| rust_path_receiver(p, src))
                        .map(Arc::new);
                    if let Some(r) = smart_ptr_new(func, node, src) {
                        return Some(r);
                    }
                    if let Some(t) = ctor_type(func, src) {
                        return Some(ReceiverExpr::Constructed(t));
                    }
                    Some(ReceiverExpr::CallChain {
                        receiver: path,
                        method,
                        arg_count,
                    })
                }
                "identifier" if tuple_ctor(node_text(func, src)) => {
                    Some(ReceiverExpr::Constructed(node_text(func, src).to_string()))
                }
                "identifier" => {
                    let call = ReceiverExpr::CallChain {
                        receiver: None,
                        method: node_text(func, src).to_string(),
                        arg_count,
                    };
                    // shortcut: `m::f(a)` and `x.f(a)` chains keep no argument values.
                    let Some(args) = node.child_by_field_name("arguments").map(named) else {
                        return Some(call);
                    };
                    if args.is_empty() && type_args.is_empty() {
                        return Some(call);
                    }
                    Some(ReceiverExpr::RustCall {
                        call: Arc::new(call),
                        args: args.into_iter().map(|a| parse_receiver(a, src)).collect(),
                        type_args,
                    })
                }
                _ => None,
            }
        }
        _ => literal_type(node, src).map(|t| ReceiverExpr::Constructed(t.to_string())),
    }
}

fn collect_field_chain(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let node = unwrap_rust_wrappers(node);
    match node.kind() {
        "self" => out.push("this".to_string()),
        "identifier" => {
            let txt = node_text(node, src);
            out.push(if txt == "self" {
                "this".to_string()
            } else {
                txt.to_string()
            });
        }
        "field_expression" => {
            if let Some(val) = node.child_by_field_name("value") {
                collect_field_chain(val, src, out);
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
        let arg = unwrap_rust_wrappers(child);
        let parsed = match arg.kind() {
            "identifier" => ArgExpr::Ident(node_text(arg, src).to_string()),
            "struct_expression" => arg
                .child_by_field_name("name")
                .map(|n| ArgExpr::Constructed(literal_type_name(n, src)))
                .unwrap_or(ArgExpr::Unknown),
            "call_expression" => {
                if let Some(func) = arg.child_by_field_name("function") {
                    let (func, _) = callee(unwrap_parens(func), src);
                    let arg_count = named_child_count(arg.child_by_field_name("arguments"));
                    match func.kind() {
                        "field_expression" => func
                            .child_by_field_name("field")
                            .map(|f| ArgExpr::Call {
                                receiver: func
                                    .child_by_field_name("value")
                                    .and_then(|v| parse_receiver(v, src))
                                    .map(Arc::new),
                                method: node_text(f, src).to_string(),
                                arg_count,
                            })
                            .unwrap_or(ArgExpr::Unknown),
                        "scoped_identifier" => func
                            .child_by_field_name("name")
                            .map(|n| {
                                let method = node_text(n, src).to_string();
                                if let Some(t) = ctor_type(func, src) {
                                    return ArgExpr::Constructed(t);
                                }
                                ArgExpr::Call {
                                    receiver: func
                                        .child_by_field_name("path")
                                        .and_then(|p| rust_path_receiver(p, src))
                                        .map(Arc::new),
                                    method,
                                    arg_count,
                                }
                            })
                            .unwrap_or(ArgExpr::Unknown),
                        "identifier" if tuple_ctor(node_text(func, src)) => {
                            ArgExpr::Constructed(node_text(func, src).to_string())
                        }
                        "identifier" => ArgExpr::Call {
                            receiver: None,
                            method: node_text(func, src).to_string(),
                            arg_count,
                        },
                        _ => ArgExpr::Unknown,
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

/// `Amount(5)`: a CamelCase callee is a tuple struct's (or an imported tuple variant's)
/// constructor; `Some`/`Ok`/`Err` wrap their argument instead.
fn tuple_ctor(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_uppercase())
        && name.contains(|c: char| c.is_ascii_lowercase())
        && !matches!(name, "Some" | "Ok" | "Err")
}

/// `Foo::new()`, `Foo::default()`, and `Error::Io(e)` / `crate::Wrapper(x)`: an uppercase last
/// segment is a tuple variant or struct constructor, so the value has the named type.
/// `Box::new(x)`, `Rc::new(x)`, `Arc::new(x)` (`func` the callee, `call` the call): the
/// receiver of `x`, which the solver sees through those wrappers. A `Receiver`, not `x`'s own
/// source: `*Rc::new(w)` is `Rc`'s deref, not `W`'s.
// shortcut: `RefCell::new(x)` and `Mutex::new(x)` keep their path (typed `RefCell`).
fn smart_ptr_new(func: Node<'_>, call: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let path = normalize_type_name(node_text(
        path_type(func.child_by_field_name("path")?).0,
        src,
    ));
    if node_text(func.child_by_field_name("name")?, src) != "new"
        || !matches!(path.as_str(), "Box" | "Rc" | "Arc")
    {
        return None;
    }
    match named(call.child_by_field_name("arguments")?).as_slice() {
        [arg] => parse_receiver(*arg, src),
        _ => None,
    }
}

fn ctor_type(func: Node<'_>, src: &[u8]) -> Option<String> {
    let name = node_text(func.child_by_field_name("name")?, src);
    let path = func.child_by_field_name("path").map(|p| {
        let (t, args) = path_type(p);
        let args = written_type_args(args, src);
        let t = written_type(t, src);
        if args.is_empty() {
            t
        } else {
            format!("{t}<{}>", args.join(","))
        }
    });
    ctor_of(path, name)
}

/// The type of a struct literal written `n { .. }`: `Shape::Circle { r }` is a `Shape`.
fn literal_type_name(n: Node<'_>, src: &[u8]) -> String {
    let owner = (n.child_by_field_name("path"))
        .map(|p| written_type(path_type(p).0, src))
        .filter(|p| normalize_type_name(p).starts_with(|c: char| c.is_uppercase()));
    owner.unwrap_or_else(|| written_type(n, src))
}

/// The type a call of `name` constructs, from its written `path` (`None`: not a constructor).
fn ctor_of(path: Option<String>, name: &str) -> Option<String> {
    if matches!(name, "new" | "default") {
        return path;
    }
    if !name.starts_with(|c: char| c.is_uppercase()) {
        return None;
    }
    // `crate::Wrapper(x)`: a lowercase path is a module, so the name is the type.
    let upper = |p: &String| normalize_type_name(p).starts_with(|c: char| c.is_uppercase());
    Some(path.filter(upper).unwrap_or_else(|| name.to_string()))
}

fn unwrap_rust_wrappers(mut node: Node<'_>) -> Node<'_> {
    loop {
        node = unwrap_parens(node);
        match node.kind() {
            // `v[i]` is `v`: collection types already resolve to their element.
            "try_expression" | "await_expression" | "reference_expression" | "index_expression" => {
                if let Some(inner) = node
                    .child_by_field_name("value")
                    .or_else(|| node.named_child(0))
                {
                    node = inner;
                    continue;
                }
                break;
            }
            _ => break,
        }
    }
    node
}

/// `x.collect::<T>()`: the call's function is a `generic_function`; its type arguments are the
/// call's. Any other callee is itself.
fn callee<'a>(func: Node<'a>, src: &[u8]) -> (Node<'a>, Vec<String>) {
    match (
        func.kind(),
        func.child_by_field_name("function"),
        func.child_by_field_name("type_arguments"),
    ) {
        ("generic_function", Some(f), args) => (f, written_type_args(args, src)),
        _ => (func, Vec::new()),
    }
}

/// The type a path qualifies: `<T as Trait>::f` and `<T>::f` give `T`, `Vec::<T>::f` gives `Vec`
/// and its `<T>` arguments node.
fn path_type(p: Node<'_>) -> (Node<'_>, Option<Node<'_>>) {
    match p.kind() {
        "bracketed_type" => {
            let inner = p.named_child(0).unwrap_or(p);
            let ty = if inner.kind() == "qualified_type" {
                inner.child_by_field_name("type").unwrap_or(inner)
            } else {
                inner
            };
            (ty, None)
        }
        "generic_type" => match p.child_by_field_name("type") {
            Some(t) => (t, p.child_by_field_name("type_arguments")),
            None => (p, None),
        },
        _ => (p, None),
    }
}

/// `Boxed::<Invoice>::get`: the type path keeps its arguments, so `get`'s `&T` is an `Invoice`.
fn rust_path_receiver(p: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let (ty, args) = path_type(p);
    match (path_receiver(ty, src), args) {
        (Some(ReceiverExpr::Ident(t)), Some(a)) => Some(ReceiverExpr::Ident(format!(
            "{t}<{}>",
            written_type_args(Some(a), src).join(",")
        ))),
        (r, _) => r,
    }
}

/// The type rustc picks for an unconstrained literal, or its written suffix.
fn literal_type(node: Node<'_>, src: &[u8]) -> Option<&'static str> {
    const INTS: &[&str] = &[
        "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
    ];
    let text = node_text(node, src);
    match node.kind() {
        "integer_literal" => Some(
            INTS.iter()
                .find(|s| text.ends_with(**s))
                .copied()
                .unwrap_or("i32"),
        ),
        "float_literal" => Some(if text.ends_with("f32") { "f32" } else { "f64" }),
        "string_literal" | "raw_string_literal" => Some("str"),
        "char_literal" => Some("char"),
        "boolean_literal" => Some("bool"),
        _ => None,
    }
}

fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    match node.kind() {
        "integer_literal" => Some(PrimitiveType::Int),
        "float_literal" => Some(PrimitiveType::Float),
        "string_literal" | "raw_string_literal" => Some(PrimitiveType::String),
        "boolean_literal" => Some(PrimitiveType::Bool),
        "char_literal" => Some(PrimitiveType::Char),
        _ => None,
    }
}
