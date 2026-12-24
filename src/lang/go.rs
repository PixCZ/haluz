use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, Decl, FieldDef, FileFacts, Import, LangId, LocalBinding, ParamDef,
    PrimitiveType, ReceiverExpr, Span, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef,
    TypeSource, TypeUse, normalize_type_name,
};
use crate::lang::{
    LanguageLayer, compact_signature, constructor_call, find_enclosing_scope, memo_receiver,
    method_ref, named, named_child_count, node_span, node_text, receiver_link, type_alias_import,
    unwrap_parens,
};

pub struct GoLayer;

impl LanguageLayer for GoLayer {
    fn id(&self) -> LangId {
        LangId::Go
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["go"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_go::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::Go);
        walk(tree.root_node(), source, None, None, None, &mut facts);
        defined_over_local(&mut facts, source);
        facts
    }
}

/// `type J I` / `type D T` of a type this file declares: `J` keeps `I`'s methods, `D` the
/// fields (and embedded types) of `T`.
/// shortcut: a type declared in another file keeps no members here, move it into the rules if
/// that shows up.
fn defined_over_local(facts: &mut FileFacts, src: &[u8]) {
    for i in 0..facts.types.len() {
        let t = &facts.types[i];
        let body = src.get(t.span.start_byte..t.span.end_byte);
        let body = body.and_then(|b| std::str::from_utf8(b).ok()).unwrap_or("");
        let words: Vec<&str> = body.split_whitespace().collect();
        let [name, target] = words.as_slice() else {
            continue;
        };
        if t.kind != TypeKind::TypeAlias || *name != t.name {
            continue;
        }
        let Some(u) = facts.types.iter().find(|u| u.name == *target).cloned() else {
            continue;
        };
        let t = &mut facts.types[i];
        match u.kind {
            TypeKind::Interface => {
                t.kind = TypeKind::Interface;
                // An alias, not a supertype: a call on `J` is a call of `I`'s method, not of a
                // subtype's.
                type_alias_import(facts, name, &u.name);
            }
            TypeKind::Struct => {
                (t.kind, t.fields, t.supertypes) = (TypeKind::Struct, u.fields, u.supertypes)
            }
            _ => {}
        }
    }
}

/// An interface's method specs are definitions (so `Viewer.Close` has a def); the embedded
/// types and type terms it returns act as supertypes (`io.Reader`).
fn interface_members(ty: Node<'_>, src: &[u8], name: &str, facts: &mut FileFacts) -> Vec<String> {
    let mut supertypes = Vec::new();
    let mut cursor = ty.walk();
    for child in ty.named_children(&mut cursor) {
        match child.kind() {
            "method_elem" => extract_interface_method(child, src, name, facts),
            "type_elem" => supertypes.push(normalize_type_name(node_text(child, src))),
            _ => {}
        }
    }
    supertypes
}

fn walk(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_recv_var: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "import_spec" => {
            if let Some(path_node) = node.child_by_field_name("path") {
                let path = node_text(path_node, src).trim_matches('"').to_string();
                let orig = path.rsplit('/').next().unwrap_or(&path).to_string();
                let local = node
                    .child_by_field_name("name")
                    .map(|n| node_text(n, src).to_string())
                    .unwrap_or_else(|| assumed_name(&path).to_string());
                if local != "_" && local != "." {
                    facts.imports.push(Import {
                        local_name: local,
                        original_name: orig,
                        module_path: path,
                    });
                }
            }
            return;
        }
        "type_alias" => {
            if let (Some(n), Some(t)) = (
                node.child_by_field_name("name"),
                node.child_by_field_name("type"),
            ) {
                // `type BsA = []*B` names the collection, not `B`: kept as a type the rules
                // index and range as its collection (it has no methods of its own).
                match t.kind() {
                    "slice_type" | "array_type" | "map_type" | "channel_type" | "function_type" => {
                        facts.types.push(TypeDef {
                            name: node_text(n, src).to_string(),
                            kind: TypeKind::TypeAlias,
                            supertypes: Vec::new(),
                            fields: Vec::new(),
                            span: node_span(node),
                            schema: None,
                        })
                    }
                    _ => {
                        type_alias_import(facts, node_text(n, src), node_text(t, src));
                        // Its own declaration, so a query for the alias is not one for `B`.
                        facts.types.push(TypeDef {
                            name: node_text(n, src).to_string(),
                            kind: TypeKind::TypeAlias,
                            supertypes: Vec::new(),
                            fields: Vec::new(),
                            span: node_span(node),
                            schema: None,
                        })
                    }
                }
            }
        }
        // An interface literal (`x interface{ M() }`) is an unnamed interface type, known by its
        // text as written.
        "interface_type" => {
            let name = node_text(node, src);
            if !facts.types.iter().any(|t| t.name == name) {
                let supertypes = interface_members(node, src, name, facts);
                facts.types.push(TypeDef {
                    name: name.to_string(),
                    kind: TypeKind::Interface,
                    supertypes,
                    fields: Vec::new(),
                    span: node_span(node),
                    schema: None,
                });
            }
        }
        "type_spec" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let Some(ty) = node.child_by_field_name("type") else {
                return;
            };
            let (kind, supertypes, fields) = match ty.kind() {
                "struct_type" => {
                    let mut supertypes = Vec::new();
                    let mut fields = Vec::new();
                    let mut cursor = ty.walk();
                    for child in ty.named_children(&mut cursor) {
                        if child.kind() == "field_declaration_list" {
                            extract_struct_fields(child, src, &mut supertypes, &mut fields);
                        }
                    }
                    (TypeKind::Struct, supertypes, fields)
                }
                "interface_type" => {
                    let supertypes = interface_members(ty, src, &name, facts);
                    (TypeKind::Interface, supertypes, Vec::new())
                }
                "function_type" => {
                    type_names(ty, src, &name, "func type", facts);
                    (TypeKind::TypeAlias, Vec::new(), Vec::new())
                }
                _ => (TypeKind::TypeAlias, Vec::new(), Vec::new()),
            };
            // `type Pair[K, V any]`: the parameters, for the arguments of an instance.
            if let Some(tps) = node.child_by_field_name("type_parameters") {
                let mut params = Vec::new();
                for decl in named(tps) {
                    let mut cur = decl.walk();
                    params.extend(
                        (decl.children_by_field_name("name", &mut cur))
                            .map(|n| node_text(n, src).to_string()),
                    );
                }
                facts.generics.params.push((name.clone(), params));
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
        "method_declaration" | "function_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let (owner_type, recv_var) = if node.kind() == "method_declaration" {
                node.child_by_field_name("receiver")
                    .and_then(|r| extract_receiver_param(r, src))
                    .map_or((None, None), |(v, t)| (Some(t), Some(v)))
            } else {
                (None, None)
            };
            let kind = if owner_type.is_some() {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            };
            let params = node
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src))
                .unwrap_or_default();
            let return_type = node
                .child_by_field_name("result")
                .map(|r| TypeRef::from_raw(node_text(r, src)));
            let body = node.child_by_field_name("body");
            let sig = compact_signature(src, node, body.map(|b| b.start_byte()));
            let sym_idx = facts.symbols.len();
            let owner_clone = owner_type.clone();
            facts.symbols.push(SymbolDef {
                name,
                owner_type,
                trait_name: None,
                kind,
                params,
                return_type,
                signature: sig,
                span: node_span(node),
                locals: body.map_or_else(Vec::new, |b| result_locals(node, b, src)),
                decl: Decl {
                    type_params: go_type_params(node, src),
                    ..Default::default()
                },
            });
            // Only for the interface literals a signature writes.
            for sig_part in ["type_parameters", "parameters", "result"] {
                if let Some(n) = node.child_by_field_name(sig_part) {
                    walk(n, src, None, None, None, facts);
                }
            }
            if let Some(b) = body {
                walk(
                    b,
                    src,
                    owner_clone.as_deref(),
                    recv_var.as_deref(),
                    Some(sym_idx),
                    facts,
                );
            }
            return;
        }
        "func_literal" => {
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
            }
            if let (Some(sym_idx), Some(b)) = (cur_sym, node.child_by_field_name("body")) {
                let rs = result_locals(node, b, src);
                facts.symbols[sym_idx].locals.extend(rs);
            }
        }
        "short_var_declaration" | "assignment_statement" => {
            if node.kind() == "short_var_declaration"
                && let Some(sym_idx) = cur_sym
            {
                extract_short_var(node, src, cur_recv_var, sym_idx, facts);
            }
            if let Some(right) = node.child_by_field_name("right") {
                for v in named(right) {
                    value_ref(v, src, cur_type, cur_recv_var, cur_sym, facts);
                }
            }
        }
        // `switch v := x.(type)`: in a one-type case `v` has that type, in any other case (and
        // a `case nil:`) `x`'s.
        "type_switch_statement" => {
            let alias = (node.child_by_field_name("alias"))
                .and_then(|a| named(a).into_iter().next())
                .filter(|a| node_text(*a, src) != "_");
            if let (Some(sym_idx), Some(alias), Some(value)) =
                (cur_sym, alias, node.child_by_field_name("value"))
            {
                for case in named(node) {
                    let mut c = case.walk();
                    let types: Vec<Node<'_>> =
                        case.children_by_field_name("type", &mut c).collect();
                    let source = match types.as_slice() {
                        [t] if node_text(*t, src) != "nil" => {
                            Some(TypeSource::Explicit(TypeRef::from_raw(node_text(*t, src))))
                        }
                        _ if matches!(case.kind(), "type_case" | "default_case") => {
                            infer_expr_source(value, src, cur_recv_var)
                        }
                        _ => None,
                    };
                    if let Some(source) = source {
                        facts.symbols[sym_idx].locals.push(LocalBinding {
                            name: node_text(alias, src).to_string(),
                            decl_byte: case.start_byte(),
                            scope_span: node_span(case),
                            source,
                        });
                    }
                }
            }
        }
        // `case v := <-ch:` declares `v`, the channel's element, in that case.
        "communication_case" => {
            let recv = (node.child_by_field_name("communication"))
                .filter(|r| r.kind() == "receive_statement")
                .filter(|r| r.children(&mut r.walk()).any(|c| c.kind() == ":="));
            if let (Some(sym_idx), Some(r)) = (cur_sym, recv)
                && let (Some(left), Some(right)) = (
                    r.child_by_field_name("left"),
                    r.child_by_field_name("right"),
                )
                && let Some(v) = named(left).into_iter().next()
                && node_text(v, src) != "_"
                && let Some(source) = infer_expr_source(right, src, cur_recv_var)
            {
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(v, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: node_span(node),
                    source,
                });
            }
        }
        "var_declaration" | "const_declaration" => match cur_sym {
            Some(sym_idx) => extract_var_decl(node, src, cur_recv_var, sym_idx, facts),
            None => extract_package_vars(node, src, facts),
        },
        // `for k, v := range xs`: `v` is an element of `xs` (the value for maps), `k` what the
        // rules make of `xs`'s type (a map's key, a channel's element, an untyped index). Over
        // `range 10` neither is typed: declared with `:=`, each still hides a package variable.
        "range_clause" => {
            if let (Some(sym_idx), Some(left), Some(right), Some(stmt)) = (
                cur_sym,
                node.child_by_field_name("left"),
                node.child_by_field_name("right"),
                node.parent(),
            ) {
                let declares = node.children(&mut node.walk()).any(|c| c.kind() == ":=");
                let body_start = (stmt.child_by_field_name("body"))
                    .map_or(stmt.start_byte(), |b| b.start_byte());
                for (i, v) in named(left).into_iter().enumerate() {
                    if v.kind() != "identifier" || node_text(v, src) == "_" {
                        continue;
                    }
                    let of = [TypeSource::KeyOf, TypeSource::ElementOf];
                    let elem =
                        (of.get(i)).and_then(|f| parse_receiver(right, src, cur_recv_var).map(f));
                    if let Some(source) = elem.or(declares.then_some(TypeSource::Opaque)) {
                        facts.symbols[sym_idx].locals.push(LocalBinding {
                            name: node_text(v, src).to_string(),
                            decl_byte: node.start_byte(),
                            scope_span: Span {
                                start_byte: body_start,
                                ..node_span(stmt)
                            },
                            source,
                        });
                    }
                }
            }
        }
        // `Map[Order](xs)` parses as a conversion to the generic type `Map[Order]`: a call of
        // the generic function (a real conversion matches no function, so it lists nothing).
        "type_conversion_expression" => {
            if let Some(name) = node
                .child_by_field_name("type")
                .filter(|t| t.kind() == "generic_type")
                .and_then(|t| t.child_by_field_name("type"))
                .filter(|n| n.kind() == "type_identifier")
            {
                facts.calls.push(CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: node_text(name, src).to_string(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line: name.start_position().row + 1,
                    byte_offset: node.start_byte(),
                });
            }
        }
        "call_expression" => {
            extract_call(node, src, cur_type, cur_recv_var, cur_sym, facts);
            // Method values as callbacks: `r.Get(path, h.List)`, `http.HandleFunc(p, handle)`.
            if let Some(args) = node.child_by_field_name("arguments") {
                // `d.Tokens = new(token.Store)`: no local's binding records the type.
                if let Some(t) = args.named_child(0)
                    && (node.child_by_field_name("function"))
                        .is_some_and(|f| matches!(node_text(f, src), "new" | "make"))
                {
                    let place = (cur_sym.and_then(|i| facts.symbols.get(i)))
                        .map_or_else(String::new, SymbolDef::qualified_name);
                    type_names(t, src, &place, "new", facts);
                }
                for a in named(args) {
                    value_ref(a, src, cur_type, cur_recv_var, cur_sym, facts);
                }
            }
        }
        // Types only an expression names: `Compare[resource.Error]()`, `x.(T)`, `case T:`, and the
        // fields of an unnamed struct. What a parameter or field has is listed there.
        "type_arguments" | "type_assertion_expression" | "type_case" | "field_declaration" => {
            let reason = match node.kind() {
                "type_arguments" => "type argument",
                "field_declaration" => "field",
                _ => "type assertion",
            };
            let place = (cur_sym.and_then(|i| facts.symbols.get(i)))
                .map_or_else(String::new, SymbolDef::qualified_name);
            let mut cur = node.walk();
            let types: Vec<_> = match node.kind() {
                "type_arguments" => vec![node],
                _ => node.children_by_field_name("type", &mut cur).collect(),
            };
            for t in types {
                type_names(t, src, &place, reason, facts);
            }
        }
        // `f := m.View`, `x.cb = s.Handle`, `Handler{Serve: s.Serve}`.
        "keyed_element" => {
            if let Some(v) = node
                .child_by_field_name("value")
                .and_then(|v| v.named_child(0))
            {
                value_ref(v, src, cur_type, cur_recv_var, cur_sym, facts);
            }
        }
        // `[]Fn{h.Ping, s.Serve}`
        "literal_value" => {
            for v in named(node).iter().filter(|e| e.kind() == "literal_element") {
                if let Some(v) = v.named_child(0) {
                    value_ref(v, src, cur_type, cur_recv_var, cur_sym, facts);
                }
            }
        }
        "return_statement" => {
            for v in named(node).into_iter().flat_map(named) {
                value_ref(v, src, cur_type, cur_recv_var, cur_sym, facts);
            }
        }
        // `ch <- handle`, `var f Fn = handle`
        "send_statement" | "var_spec" => {
            // `var _ port.Store = (*pg.Store)(nil)`: a local's binding records its type itself.
            if cur_sym.is_none()
                && let Some(t) = node.child_by_field_name("type")
            {
                facts.type_uses.push(TypeUse {
                    raw: node_text(t, src).to_string(),
                    line: t.start_position().row + 1,
                    enclosing: (node.child_by_field_name("name"))
                        .map_or_else(String::new, |n| node_text(n, src).to_string()),
                    reason: "variable",
                });
            }
            if let Some(v) = node.child_by_field_name("value") {
                let list = match v.kind() {
                    "expression_list" => named(v),
                    _ => vec![v],
                };
                for v in list {
                    value_ref(v, src, cur_type, cur_recv_var, cur_sym, facts);
                }
            }
        }
        // `Storage{}` / `&Storage{}`; slice and map literals are not constructions.
        "composite_literal" => {
            let ty = node.child_by_field_name("type").filter(|t| {
                matches!(
                    t.kind(),
                    "type_identifier" | "qualified_type" | "generic_type"
                )
            });
            facts.calls.extend(constructor_call(
                node,
                ty,
                Vec::new(),
                src,
                cur_type,
                cur_sym,
            ));
        }
        _ => {}
    }

    let refs = facts.method_refs.len();
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_recv_var, cur_sym, facts);
    }
    if node.kind() == "func_literal" && cur_sym.is_none() && facts.method_refs.len() > refs {
        let mut own = Vec::new();
        bound_names(node, src, &mut own);
        super::drop_bound_refs(facts, refs, &own);
    }
}

/// The parameters and locals `node` declares at any depth.
fn bound_names(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let field = match node.kind() {
        "parameter_declaration" | "variadic_parameter_declaration" | "var_spec" | "const_spec" => {
            "name"
        }
        "short_var_declaration" | "range_clause" | "receive_statement" => "left",
        "type_switch_statement" => "alias",
        _ => "",
    };
    let mut cursor = node.walk();
    for n in node.children_by_field_name(field, &mut cursor) {
        let names = match n.kind() {
            "identifier" => vec![n],
            _ => named(n),
        };
        out.extend(names.iter().map(|n| node_text(*n, src).to_string()));
    }
    for c in named(node) {
        bound_names(c, src, out);
    }
}

/// Records the types named within the type `t`, each on its own line.
fn type_names(t: Node<'_>, src: &[u8], place: &str, reason: &'static str, facts: &mut FileFacts) {
    if matches!(t.kind(), "type_identifier" | "qualified_type") {
        facts.type_uses.push(TypeUse {
            raw: node_text(t, src).to_string(),
            line: t.start_position().row + 1,
            enclosing: place.to_string(),
            reason,
        });
        return;
    }
    for c in named(t) {
        type_names(c, src, place, reason, facts);
    }
}

/// What a name standing where a field may stand is.
pub(crate) enum FieldUse {
    /// `x.F`, with `x` where it can be told.
    Access(Option<ReceiverExpr>),
    /// `T{F: v}`, with a value of the literal's type.
    Key(ReceiverExpr),
    None,
}

pub(crate) fn field_use(root: Node<'_>, src: &[u8], at: usize, end: usize) -> FieldUse {
    let Some(n) = root.descendant_for_byte_range(at, end) else {
        return FieldUse::None;
    };
    match (n.kind(), n.parent()) {
        ("field_identifier", Some(p)) if p.kind() == "selector_expression" => {
            let method = std::iter::successors(Some(p), |n| n.parent())
                .find(|n| n.kind() == "method_declaration");
            let recv = method
                .and_then(|m| m.child_by_field_name("receiver"))
                .and_then(|r| extract_receiver_param(r, src));
            let recv_var = recv.as_ref().map(|(v, _)| v.as_str());
            let operand = p.child_by_field_name("operand");
            FieldUse::Access(operand.and_then(|o| parse_receiver(o, src, recv_var)))
        }
        ("identifier", Some(p)) if p.kind() == "literal_element" => {
            literal_of_key(p, src).map_or(FieldUse::None, FieldUse::Key)
        }
        _ => FieldUse::None,
    }
}

/// A value of the type of the literal that `el` (`F` in `{F: v}`) is a key of, through the types
/// inner literals leave out (`[]T{{F: 1}}`, `map[K]*T{"a": {F: 1}}`); `None` where the key
/// names no field of a declared type (a map's key, an array's index, an unnamed struct).
fn literal_of_key(el: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let first = |kv: Node<'_>, el: Node<'_>| kv.named_child(0).is_some_and(|k| k.id() == el.id());
    let kv = (el.parent()).filter(|kv| kv.kind() == "keyed_element" && first(*kv, el))?;
    let mut value = kv.parent()?;
    // From the inside out: whether each literal left without a type is a map's key.
    let mut elided = Vec::new();
    let mut ty = loop {
        let p = value.parent()?;
        if p.kind() == "composite_literal" {
            break p.child_by_field_name("type")?;
        }
        let around = p.parent()?;
        elided.push(around.kind() == "keyed_element" && first(around, p));
        value = match around.kind() {
            "keyed_element" => around.parent()?,
            _ => around,
        };
    };
    while let Some(&key) = elided.last() {
        let part = match pointee(ty).kind() {
            "slice_type" | "array_type" | "implicit_length_array_type" => "element",
            "map_type" if key => "key",
            "map_type" => "value",
            // `Limits{{Max: 1}}` of a `type Limits []Limit`: the resolver knows its element.
            _ if !elided.contains(&true) => break,
            _ => return Some(ReceiverExpr::Unknown),
        };
        ty = pointee(ty).child_by_field_name(part)?;
        elided.pop();
    }
    let ty = pointee(ty);
    if !matches!(
        ty.kind(),
        "type_identifier" | "qualified_type" | "generic_type"
    ) {
        return None;
    }
    let base = ReceiverExpr::Constructed(literal_type(ty, src));
    Some((elided.iter()).fold(base, |r, _| ReceiverExpr::Element(Arc::new(r))))
}

fn pointee(t: Node<'_>) -> Node<'_> {
    match t.kind() {
        "pointer_type" => t.named_child(0).unwrap_or(t),
        _ => t,
    }
}

/// The package name an import of `path` is written by when its package clause is not read, as
/// `goimports` assumes it: the last element without a `/vN` major version, a `go-` prefix or
/// what follows the first non-identifier character (`go-redis/v9` and `yaml.v3`: `redis`,
/// `yaml`).
pub(crate) fn assumed_name(path: &str) -> &str {
    let mut segs = path.rsplit('/');
    let mut base = segs.next().unwrap_or(path);
    let major = |s: &str| {
        s.strip_prefix('v')
            .is_some_and(|n| n.parse::<u32>().is_ok())
    };
    if major(base)
        && let Some(dir) = segs.next()
    {
        base = dir;
    }
    let base = base.strip_prefix("go-").unwrap_or(base);
    let end = (base.find(|c: char| !(c.is_alphanumeric() || c == '_'))).filter(|&e| e > 0);
    &base[..end.unwrap_or(base.len())]
}

fn extract_struct_fields(
    list: Node<'_>,
    src: &[u8],
    supertypes: &mut Vec<String>,
    fields: &mut Vec<FieldDef>,
) {
    let mut cursor = list.walk();
    for child in list.named_children(&mut cursor) {
        if child.kind() != "field_declaration" {
            continue;
        }
        let type_node = child.child_by_field_name("type");
        let type_ref = type_node.map(|t| TypeRef::from_raw(node_text(t, src)));
        let mut names = Vec::new();
        let mut fcur = child.walk();
        for sub in child.named_children(&mut fcur) {
            if sub.kind() == "field_identifier" {
                names.push(node_text(sub, src).to_string());
            }
        }
        if names.is_empty() {
            // Anonymous embedded struct/interface acts as a supertype.
            if let Some(tr) = &type_ref {
                supertypes.push(tr.base.clone());
                // It is also a field named by its type (`c.Store.Get(id)`).
                fields.push(FieldDef {
                    init: None,
                    name: tr.base.rsplit('.').next().unwrap_or(&tr.base).to_string(),
                    type_ref: type_ref.clone(),
                    span: node_span(child),
                });
            }
        } else {
            for name in names {
                fields.push(FieldDef {
                    init: None,
                    name,
                    type_ref: type_ref.clone(),
                    span: node_span(child),
                });
            }
        }
    }
}

fn extract_receiver_param(recv: Node<'_>, src: &[u8]) -> Option<(String, String)> {
    let mut cursor = recv.walk();
    for child in recv.named_children(&mut cursor) {
        if child.kind() == "parameter_declaration" {
            let var = child
                .child_by_field_name("name")
                .map(|n| node_text(n, src).to_string())
                .unwrap_or_default();
            let ty = child
                .child_by_field_name("type")
                .map(|t| normalize_type_name(node_text(t, src)))?;
            return Some((var, ty));
        }
    }
    None
}

fn extract_params(params: Node<'_>, src: &[u8]) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = params.walk();
    for child in params.named_children(&mut cursor) {
        if !matches!(
            child.kind(),
            "parameter_declaration" | "variadic_parameter_declaration"
        ) {
            continue;
        }
        let is_variadic = child.kind() == "variadic_parameter_declaration";
        let type_ref = child
            .child_by_field_name("type")
            .map(|t| TypeRef::from_raw(node_text(t, src)));
        let mut names = Vec::new();
        let mut pcur = child.walk();
        for sub in child.named_children(&mut pcur) {
            if sub.kind() == "identifier" {
                names.push(node_text(sub, src).to_string());
            }
        }
        if names.is_empty() {
            out.push(ParamDef {
                mode: "",
                name: String::new(),
                type_ref,
                is_variadic,
                is_optional: false,
            });
        } else {
            for name in names {
                out.push(ParamDef {
                    mode: "",
                    name,
                    type_ref: type_ref.clone(),
                    is_variadic,
                    is_optional: false,
                });
            }
        }
    }
    out
}

/// Named results (`func open() (conn *B, err error)`) are the body's locals: they hide a
/// package-level variable of their name.
fn result_locals(f: Node<'_>, body: Node<'_>, src: &[u8]) -> Vec<LocalBinding> {
    let results = f
        .child_by_field_name("result")
        .filter(|r| r.kind() == "parameter_list");
    (results
        .map(|r| extract_params(r, src))
        .into_iter()
        .flatten())
    .filter(|p| !p.name.is_empty() && p.name != "_")
    .map(|p| LocalBinding {
        name: p.name,
        decl_byte: body.start_byte(),
        scope_span: node_span(body),
        source: p.type_ref.map_or(TypeSource::Opaque, TypeSource::Explicit),
    })
    .collect()
}

fn extract_short_var(
    node: Node<'_>,
    src: &[u8],
    recv_var: Option<&str>,
    sym_idx: usize,
    facts: &mut FileFacts,
) {
    let Some(left) = node.child_by_field_name("left") else {
        return;
    };
    let Some(right) = node.child_by_field_name("right") else {
        return;
    };
    let mut lhs_names = Vec::new();
    let mut lcur = left.walk();
    for c in left.named_children(&mut lcur) {
        if c.kind() == "identifier" {
            lhs_names.push(node_text(c, src).to_string());
        }
    }
    let mut rhs_exprs = Vec::new();
    let mut rcur = right.walk();
    for c in right.named_children(&mut rcur) {
        rhs_exprs.push(c);
    }

    let block = find_enclosing_scope(node);
    // A short variable is in scope from the end of its declaration, not in its initializer.
    let scope_span = Span {
        start_byte: node.end_byte(),
        ..block
    };
    // `i, n := T{}, 1` with `i` declared in the same block reuses `i`, typed as declared.
    let locals = &facts.symbols[sym_idx].locals;
    let redeclared: Vec<bool> = (lhs_names.iter())
        .map(|n| (locals.iter()).any(|l| l.name == *n && l.scope_span.end_byte == block.end_byte))
        .collect();
    let lhs_names: Vec<String> = (lhs_names.into_iter().zip(redeclared))
        .map(|(n, r)| if r { "_".to_string() } else { n })
        .collect();
    if !lhs_names.is_empty() && rhs_exprs.len() == 1 {
        // Multi-return `svc, err := NewUserService()` binds `svc` to the primary return type.
        if let Some(first_name) = lhs_names.first()
            && first_name != "_"
        {
            let source = infer_expr_source(rhs_exprs[0], src, recv_var);
            facts.symbols[sym_idx].locals.push(LocalBinding {
                name: first_name.clone(),
                decl_byte: node.start_byte(),
                scope_span,
                source: source.unwrap_or(TypeSource::Opaque),
            });
        }
        // `n, handle := parse()`: untyped here, `handle` still hides a function of its name.
        for name in lhs_names.into_iter().skip(1).filter(|n| n != "_") {
            facts.symbols[sym_idx].locals.push(LocalBinding {
                name,
                decl_byte: node.start_byte(),
                scope_span,
                source: TypeSource::Opaque,
            });
        }
    } else {
        for (name, expr) in lhs_names.into_iter().zip(rhs_exprs) {
            if name == "_" {
                continue;
            }
            let source = infer_expr_source(expr, src, recv_var);
            facts.symbols[sym_idx].locals.push(LocalBinding {
                name,
                decl_byte: node.start_byte(),
                scope_span,
                source: source.unwrap_or(TypeSource::Opaque),
            });
        }
    }
}

fn extract_var_decl(
    node: Node<'_>,
    src: &[u8],
    recv_var: Option<&str>,
    sym_idx: usize,
    facts: &mut FileFacts,
) {
    let block = find_enclosing_scope(node);
    for (spec, name, source) in spec_bindings(node, src, recv_var) {
        facts.symbols[sym_idx].locals.push(LocalBinding {
            name,
            decl_byte: spec.start_byte(),
            scope_span: Span {
                start_byte: spec.end_byte(),
                ..block
            },
            source,
        });
    }
}

/// Package-level `var` and `const` names with their type or value (`var Epoch = time.Unix(0,
/// 0)`, `Tools Category = iota`): in scope in the whole package, so the file's whole span.
fn extract_package_vars(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let mut root = node;
    while let Some(p) = root.parent() {
        root = p;
    }
    let scope_span = node_span(root);
    for (_, name, source) in spec_bindings(node, src, None) {
        facts.top_locals.push(LocalBinding {
            name,
            decl_byte: 0,
            scope_span,
            source,
        });
    }
}

/// The names a `var` or `const` declaration binds, by spec, with their types: a spec's type is
/// every name's, else each name has its own value's (`var a, b = x, y`) and a single value is
/// the first name's (`var t, err = mk()`); a const spec with neither repeats the previous
/// spec's (the spec's implicit repetition).
fn spec_bindings<'t>(
    node: Node<'t>,
    src: &[u8],
    recv_var: Option<&str>,
) -> Vec<(Node<'t>, String, TypeSource)> {
    let specs = named(node).into_iter().flat_map(|c| match c.kind() {
        "var_spec_list" => named(c),
        _ => vec![c],
    });
    let (mut out, mut last) = (Vec::new(), None::<TypeSource>);
    for spec in specs.filter(|s| matches!(s.kind(), "const_spec" | "var_spec")) {
        let mut c = spec.walk();
        let names: Vec<Node<'_>> = spec.children_by_field_name("name", &mut c).collect();
        let values: Vec<Node<'_>> = (spec.child_by_field_name("value"))
            .map(named)
            .unwrap_or_default();
        let ty = spec.child_by_field_name("type");
        if ty.is_some() || !values.is_empty() {
            last = ty
                .map(|t| TypeSource::Explicit(TypeRef::from_raw(node_text(unwrap_parens(t), src))));
        }
        for (i, n) in names.iter().enumerate() {
            let own = names.len() == values.len() || i == 0 && values.len() == 1;
            let source = match (&last, values.get(i)) {
                (Some(s), _) => Some(s.clone()),
                (None, Some(v)) if own => infer_expr_source(*v, src, recv_var),
                (None, _) => None,
            };
            if node_text(*n, src) != "_" {
                let source = source.unwrap_or(TypeSource::Opaque);
                out.push((spec, node_text(*n, src).to_string(), source));
            }
        }
    }
    out
}

/// A variable of the enclosing function: `return err` names no function.
fn is_local(v: Node<'_>, src: &[u8], cur_sym: Option<usize>, facts: &FileFacts) -> bool {
    let (name, at) = (node_text(v, src), v.start_byte());
    (cur_sym.and_then(|i| facts.symbols.get(i))).is_some_and(|s| {
        s.params.iter().any(|p| p.name == name)
            || (s.locals.iter()).any(|l| {
                l.name == name
                    && l.decl_byte < at
                    && (l.scope_span.start_byte..=l.scope_span.end_byte).contains(&at)
            })
    })
}

/// A function or method named as a value.
fn value_ref(
    v: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    recv_var: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let site = match v.kind() {
        "selector_expression" => v.child_by_field_name("field").map(|name| {
            let receiver = v
                .child_by_field_name("operand")
                .and_then(|o| parse_receiver(o, src, recv_var));
            method_ref(v, name, receiver, src, cur_type, cur_sym)
        }),
        "identifier"
            if recv_var != Some(node_text(v, src)) && !is_local(v, src, cur_sym, facts) =>
        {
            Some(method_ref(v, v, None, src, cur_type, cur_sym))
        }
        // `f := Map[int, int]`: an instantiated function as a value. shortcut: a one-argument
        // `Map[int]` parses as an index expression and is listed only as a call argument.
        "type_instantiation_expression" => v
            .child_by_field_name("type")
            .or_else(|| v.named_child(0))
            .filter(|n| matches!(n.kind(), "identifier" | "type_identifier"))
            .map(|n| method_ref(n, n, None, src, cur_type, cur_sym)),
        _ => None,
    };
    facts.method_refs.extend(site);
}

fn extract_interface_method(node: Node<'_>, src: &[u8], owner: &str, facts: &mut FileFacts) {
    let Some(name_node) = node.child_by_field_name("name") else {
        return;
    };
    facts.symbols.push(SymbolDef {
        name: node_text(name_node, src).to_string(),
        owner_type: Some(owner.to_string()),
        trait_name: None,
        kind: SymbolKind::Method,
        params: node
            .child_by_field_name("parameters")
            .map(|p| extract_params(p, src))
            .unwrap_or_default(),
        return_type: node
            .child_by_field_name("result")
            .map(|r| TypeRef::from_raw(node_text(r, src))),
        signature: compact_signature(src, node, None),
        span: node_span(node),
        locals: Vec::new(),
        decl: Default::default(),
    });
}

fn extract_call(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    recv_var: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let Some(func) = node.child_by_field_name("function") else {
        return;
    };
    let func = callee(func);
    let (callee_name, receiver, line) = match func.kind() {
        "selector_expression" => {
            let Some(field) = func.child_by_field_name("field") else {
                return;
            };
            let recv = func
                .child_by_field_name("operand")
                .and_then(|o| parse_receiver(o, src, recv_var));
            (
                node_text(field, src).to_string(),
                recv,
                field.start_position().row + 1,
            )
        }
        "identifier" => (
            node_text(func, src).to_string(),
            None,
            func.start_position().row + 1,
        ),
        _ => return,
    };

    let args = node
        .child_by_field_name("arguments")
        .map(|a| parse_args(a, src, recv_var))
        .unwrap_or_default();

    facts.calls.push(CallSite {
        type_args: Vec::new(),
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

/// A call's callee: `Map[Order](xs)`'s explicit type arguments wrap it, a conversion
/// `(*T)(p)` the pointer type's parentheses.
fn callee(func: Node<'_>) -> Node<'_> {
    let func = unwrap_go_wrappers(func);
    match func.kind() {
        "index_expression" | "type_instantiation_expression" => func
            .child_by_field_name("operand")
            .or_else(|| func.named_child(0))
            .map_or(func, unwrap_parens),
        _ => func,
    }
}

/// The first argument of `append(s, ..)`, `min(x, ..)`, `max(x, ..)`, whose type the call has.
/// shortcut: a package function shadowing the built-in is read as the built-in too; check the
/// file's declarations if one with another result type shows up.
fn builtin_like_first<'t>(call: Node<'t>, func: Node<'t>, src: &[u8]) -> Option<Node<'t>> {
    (func.kind() == "identifier" && matches!(node_text(func, src), "append" | "min" | "max"))
        .then(|| call.child_by_field_name("arguments")?.named_child(0))
        .flatten()
}

/// A composite literal's type with its package kept (`billing.Client`): which of same-named
/// types of several packages it builds. A collection's stays whole, for its key and element.
fn literal_type(t: Node<'_>, src: &[u8]) -> String {
    // An instance keeps its arguments (`Pair[int, U]`): a field or result typed by a parameter
    // reads them.
    if t.kind() == "generic_type"
        && let Some(base) = t.child_by_field_name("type")
    {
        let rest = node_text(t, src)
            .get(node_text(base, src).len()..)
            .unwrap_or("");
        return literal_type(base, src) + rest;
    }
    match t.kind() {
        "qualified_type"
        | "slice_type"
        | "array_type"
        | "implicit_length_array_type"
        | "map_type"
        | "channel_type" => node_text(t, src).to_string(),
        _ => normalize_type_name(node_text(t, src)),
    }
}

fn infer_expr_source(node: Node<'_>, src: &[u8], recv_var: Option<&str>) -> Option<TypeSource> {
    let node = unwrap_go_wrappers(node);
    match node.kind() {
        "composite_literal" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Constructed(literal_type(t, src))),
        // `c := in.(*Command)`: the asserted type.
        "type_assertion_expression" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Explicit(TypeRef::from_raw(node_text(t, src)))),
        // `g := func() U {..}`: a call of `g` gives `U`.
        "func_literal" => {
            let params = node_text(node.child_by_field_name("parameters")?, src);
            let result = node
                .child_by_field_name("result")
                .map_or("", |r| node_text(r, src));
            Some(TypeSource::Explicit(TypeRef::from_raw(&format!(
                "func{params} {result}"
            ))))
        }
        // `[1]U(ts)`; `Map[Order](xs)` calls the generic function.
        "type_conversion_expression" => match parse_receiver(node, src, recv_var)? {
            ReceiverExpr::Cast(t) => Some(TypeSource::Explicit(TypeRef::from_raw(&t))),
            r => Some(TypeSource::Receiver(r)),
        },
        "call_expression" => {
            let func = callee(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            if let Some(first) = builtin_like_first(node, func, src) {
                return infer_expr_source(first, src, recv_var);
            }
            match func.kind() {
                "selector_expression" => {
                    let method = node_text(func.child_by_field_name("field")?, src).to_string();
                    let receiver = func
                        .child_by_field_name("operand")
                        .and_then(|o| parse_receiver(o, src, recv_var));
                    Some(TypeSource::CallReturn {
                        receiver,
                        method,
                        arg_count,
                    })
                }
                // `new(notify.Buffer)`, `make(chan *B)`: the type it allocates.
                "identifier" if matches!(node_text(func, src), "new" | "make") => node
                    .child_by_field_name("arguments")
                    .and_then(|a| a.named_child(0))
                    .map(|t| TypeSource::Constructed(literal_type(t, src))),
                "identifier" => Some(TypeSource::CallReturn {
                    receiver: None,
                    method: node_text(func, src).to_string(),
                    arg_count,
                }),
                _ => None,
            }
        }
        "selector_expression" => {
            let op = node.child_by_field_name("operand")?;
            let field = node.child_by_field_name("field")?;
            Some(TypeSource::FieldAccess {
                receiver: parse_receiver(op, src, recv_var)?,
                field: node_text(field, src).to_string(),
            })
        }
        "identifier" => Some(TypeSource::Alias(node_text(node, src).to_string())),
        "index_expression" | "slice_expression" | "unary_expression" => {
            parse_receiver(node, src, recv_var).map(TypeSource::Receiver)
        }
        _ => parse_literal(node).map(TypeSource::Literal),
    }
}

fn parse_receiver(node: Node<'_>, src: &[u8], recv_var: Option<&str>) -> Option<ReceiverExpr> {
    // The method receiver's name changes the result: it is part of the memo key.
    let variant = recv_var.map_or(0, |v| {
        let mut h = std::hash::DefaultHasher::new();
        std::hash::Hash::hash(v, &mut h);
        std::hash::Hasher::finish(&h) as usize | 1
    });
    memo_receiver(node, src, variant, || {
        parse_receiver_uncached(node, src, recv_var)
    })
}

fn parse_receiver_uncached(
    node: Node<'_>,
    src: &[u8],
    recv_var: Option<&str>,
) -> Option<ReceiverExpr> {
    let Some(_link) = receiver_link() else {
        return Some(ReceiverExpr::Unknown);
    };
    let node = unwrap_go_wrappers(node);
    match node.kind() {
        "identifier" => {
            let name = node_text(node, src);
            if recv_var.is_some_and(|rv| rv == name) {
                Some(ReceiverExpr::This)
            } else {
                Some(ReceiverExpr::Ident(name.to_string()))
            }
        }
        "composite_literal" => node
            .child_by_field_name("type")
            .map(|t| ReceiverExpr::Constructed(literal_type(t, src))),
        "selector_expression" => {
            let mut chain = Vec::new();
            if collect_selector_chain(node, src, recv_var, &mut chain) {
                return Some(ReceiverExpr::FieldChain(chain));
            }
            // `bs[0].inner`, `load().inner`: a field of a value that is not a name.
            let base = parse_receiver(node.child_by_field_name("operand")?, src, recv_var)?;
            let field = node_text(node.child_by_field_name("field")?, src).to_string();
            Some(ReceiverExpr::Field(Arc::new(base), field))
        }
        // `bs[i]`, `m[k]`, `<-ch`: an element or a map's value; `bs[1:]` is still the collection.
        "index_expression" | "unary_expression" => node
            .child_by_field_name("operand")
            .and_then(|o| parse_receiver(o, src, recv_var))
            .map(|b| ReceiverExpr::Element(Arc::new(b))),
        "slice_expression" => parse_receiver(node.child_by_field_name("operand")?, src, recv_var),
        // `i.(T)` has type `T`.
        "type_assertion_expression" => node
            .child_by_field_name("type")
            .map(|t| ReceiverExpr::Cast(node_text(t, src).to_string())),
        // `[1]U(ts)` has the type converted to; `Map[Order](xs)` calls the generic function.
        "type_conversion_expression" => {
            let t = node.child_by_field_name("type")?;
            let generic = (t.child_by_field_name("type"))
                .filter(|n| t.kind() == "generic_type" && n.kind() == "type_identifier");
            Some(match generic {
                Some(n) => ReceiverExpr::CallChain {
                    receiver: None,
                    method: node_text(n, src).to_string(),
                    arg_count: 1,
                },
                None => ReceiverExpr::Cast(node_text(t, src).to_string()),
            })
        }
        "call_expression" => {
            let func = callee(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            if let Some(first) = builtin_like_first(node, func, src) {
                return parse_receiver(first, src, recv_var);
            }
            match func.kind() {
                "selector_expression" => {
                    let method = node_text(func.child_by_field_name("field")?, src).to_string();
                    let receiver = func
                        .child_by_field_name("operand")
                        .and_then(|o| parse_receiver(o, src, recv_var))
                        .map(Arc::new);
                    Some(ReceiverExpr::CallChain {
                        receiver,
                        method,
                        arg_count,
                    })
                }
                "identifier" => Some(ReceiverExpr::CallChain {
                    receiver: None,
                    method: node_text(func, src).to_string(),
                    arg_count,
                }),
                _ => None,
            }
        }
        _ => None,
    }
}

/// `a.b.c` as its names; false when the chain does not start at a name.
fn collect_selector_chain(
    node: Node<'_>,
    src: &[u8],
    recv_var: Option<&str>,
    out: &mut Vec<String>,
) -> bool {
    let node = unwrap_go_wrappers(node);
    match node.kind() {
        "identifier" => {
            let name = node_text(node, src);
            if recv_var.is_some_and(|rv| rv == name) {
                out.push("this".to_string());
            } else {
                out.push(name.to_string());
            }
            true
        }
        "selector_expression" => {
            let (Some(op), Some(field)) = (
                node.child_by_field_name("operand"),
                node.child_by_field_name("field"),
            ) else {
                return false;
            };
            let named = collect_selector_chain(op, src, recv_var, out);
            out.push(node_text(field, src).to_string());
            named
        }
        _ => false,
    }
}

fn parse_args(args_node: Node<'_>, src: &[u8], recv_var: Option<&str>) -> Vec<ArgExpr> {
    let mut out = Vec::new();
    let mut cursor = args_node.walk();
    for child in args_node.named_children(&mut cursor) {
        let arg = unwrap_go_wrappers(child);
        let parsed = match arg.kind() {
            "identifier" => ArgExpr::Ident(node_text(arg, src).to_string()),
            "composite_literal" => arg
                .child_by_field_name("type")
                .map(|t| ArgExpr::Constructed(literal_type(t, src)))
                .unwrap_or(ArgExpr::Unknown),
            "call_expression" => {
                if let Some(func) = arg.child_by_field_name("function") {
                    let func = callee(func);
                    let arg_count = named_child_count(arg.child_by_field_name("arguments"));
                    match func.kind() {
                        "selector_expression" => func
                            .child_by_field_name("field")
                            .map(|f| ArgExpr::Call {
                                receiver: func
                                    .child_by_field_name("operand")
                                    .and_then(|o| parse_receiver(o, src, recv_var))
                                    .map(Arc::new),
                                method: node_text(f, src).to_string(),
                                arg_count,
                            })
                            .unwrap_or(ArgExpr::Unknown),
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

/// `(x)`, `&x`, `*x` as `x`; a receive `<-ch` is kept, it is the channel's element.
fn unwrap_go_wrappers(mut node: Node<'_>) -> Node<'_> {
    loop {
        node = unwrap_parens(node);
        if node.kind() == "unary_expression"
            && node.child_by_field_name("operator").map(|o| o.kind()) != Some("<-")
            && let Some(op) = node.child_by_field_name("operand")
        {
            node = op;
            continue;
        }
        break;
    }
    node
}

fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    match node.kind() {
        "int_literal" => Some(PrimitiveType::Int),
        "float_literal" => Some(PrimitiveType::Float),
        "interpreted_string_literal" | "raw_string_literal" => Some(PrimitiveType::String),
        "true" | "false" => Some(PrimitiveType::Bool),
        "rune_literal" => Some(PrimitiveType::Char),
        "nil" => Some(PrimitiveType::Null),
        _ => None,
    }
}

/// A function's type parameters with their constraints as written (`[K, V any]`: `K` and `V`
/// both `any`), or a method's receiver arguments (`func (l *List[T])`: `T`, no bound).
fn go_type_params(node: Node<'_>, src: &[u8]) -> Vec<(String, Option<String>)> {
    let mut out = Vec::new();
    if let Some(tps) = node.child_by_field_name("type_parameters") {
        for decl in named(tps) {
            let bound = decl
                .child_by_field_name("type")
                .map(|t| node_text(t, src).to_string());
            let mut cur = decl.walk();
            out.extend(
                decl.children_by_field_name("name", &mut cur)
                    .map(|n| (node_text(n, src).to_string(), bound.clone())),
            );
        }
    }
    let recv_ty = node
        .child_by_field_name("receiver")
        .and_then(|r| named(r).into_iter().next())
        .and_then(|p| p.child_by_field_name("type"));
    let generic = recv_ty.and_then(|t| match t.kind() {
        "pointer_type" => named(t).into_iter().next(),
        _ => Some(t),
    });
    if let Some(args) = generic
        .filter(|g| g.kind() == "generic_type")
        .and_then(|g| g.child_by_field_name("type_arguments"))
    {
        out.extend(
            named(args)
                .into_iter()
                .map(|a| (node_text(a, src).to_string(), None)),
        );
    }
    out
}
