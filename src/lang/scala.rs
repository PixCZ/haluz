use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, Import, LangId, LocalBinding, ParamDef, PrimitiveType,
    ReceiverExpr, Span, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource, TypeUse,
    normalize_type_name,
};
use crate::lang::{
    LanguageLayer, compact_signature, compact_text, constructor_call, find_enclosing_scope,
    memo_receiver, method_ref, named, named_child_count, node_span, node_text, receiver_link,
    unwrap_parens, written_type,
};

pub struct ScalaLayer;

impl LanguageLayer for ScalaLayer {
    fn id(&self) -> LangId {
        LangId::Scala
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["scala", "sc"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_scala::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::Scala);
        let mut bare = Bare::default();
        walk(tree.root_node(), source, None, None, &mut facts, &mut bare);
        add_bare_reads(bare, &mut facts);
        facts
    }
}

#[derive(Default)]
struct Bare {
    reads: Vec<CallSite>,
    /// A `def` in another's body or in an anonymous class, and the block it hides the name in.
    local_defs: Vec<(String, Span)>,
}

/// Lists the names read alone (`total` in `def big = total > 9`) as uses of a member, except
/// those a local, a parameter or a field of the enclosing class binds.
fn add_bare_reads(bare: Bare, facts: &mut FileFacts) {
    let mut bound: HashMap<&str, Vec<(usize, usize)>> = HashMap::new();
    let locals = facts.symbols.iter().flat_map(|s| &s.locals);
    for l in locals.chain(&facts.top_locals) {
        let scope = (l.decl_byte, l.scope_span.end_byte);
        bound.entry(&l.name).or_default().push(scope);
    }
    let params = (facts.symbols.iter()).flat_map(|s| s.params.iter().map(|p| (&p.name, s.span)));
    let fields = (facts.types.iter()).flat_map(|t| t.fields.iter().map(|f| (&f.name, t.span)));
    let local_defs = bare.local_defs.iter().map(|(n, span)| (n, *span));
    for (name, span) in params.chain(fields).chain(local_defs) {
        let scope = (span.start_byte, span.end_byte);
        bound.entry(name).or_default().push(scope);
    }
    let free: Vec<CallSite> = (bare.reads.into_iter())
        .filter(|c| {
            !bound.get(c.callee_name.as_str()).is_some_and(|scopes| {
                (scopes.iter()).any(|&(from, to)| from <= c.byte_offset && c.byte_offset <= to)
            })
        })
        .collect();
    facts.calls.extend(free);
}

/// The node's span without the blank lines and comments the grammar puts after an indented body.
fn code_span(node: Node<'_>) -> Span {
    let mut last = node;
    while let Some(child) = {
        let mut cursor = last.walk();
        let kids: Vec<Node<'_>> = last.children(&mut cursor).collect();
        // The text after the last `${..}` of a string is no node of its own.
        (kids.into_iter().rev()).find(|c| {
            last.kind() != "interpolated_string" && !c.is_extra() && c.start_byte() < c.end_byte()
        })
    } {
        last = child;
    }
    Span {
        end_line: last.end_position().row + 1,
        end_byte: last.end_byte(),
        ..node_span(node)
    }
}

fn enclosing_name(cur_type: Option<&str>, cur_sym: Option<usize>, facts: &FileFacts) -> String {
    match cur_sym.and_then(|i| facts.symbols.get(i)) {
        Some(sym) => sym.qualified_name(),
        None => cur_type.unwrap_or("<top-level>").to_string(),
    }
}

fn bind(
    name: Node<'_>,
    source: TypeSource,
    (decl_byte, scope_span): (usize, Span),
    src: &[u8],
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let binding = LocalBinding {
        name: node_text(name, src).to_string(),
        decl_byte,
        scope_span,
        source,
    };
    match cur_sym {
        Some(i) => facts.symbols[i].locals.push(binding),
        None => facts.top_locals.push(binding),
    }
}

/// What a pattern binds and which types it tests: `case Placed(id, _)`, `case p: Placed`,
/// `case Closed`. A name in lower case binds; any other is compared with (SLS 8.1.1, 8.1.5).
fn walk_pattern(
    node: Node<'_>,
    src: &[u8],
    at: (usize, Span),
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let explicit = |t: Node<'_>| TypeSource::Explicit(TypeRef::from_raw(node_text(t, src)));
    let tested = match node.kind() {
        "identifier"
            if node_text(node, src).starts_with(|c: char| c.is_lowercase() || c == '_') =>
        {
            bind(node, TypeSource::Opaque, at, src, cur_sym, facts);
            return;
        }
        "identifier" | "stable_identifier" => Some(node),
        "case_class_pattern" | "typed_pattern" => node.child_by_field_name("type"),
        _ => None,
    };
    if let Some(t) = tested {
        facts.type_uses.push(TypeUse {
            raw: node_text(t, src).to_string(),
            line: t.start_position().row + 1,
            enclosing: enclosing_name(cur_type, cur_sym, facts),
            reason: "pattern",
        });
        if node.kind() == "typed_pattern" {
            if let Some(name) =
                (node.child_by_field_name("pattern")).filter(|p| p.kind() == "identifier")
            {
                bind(name, explicit(t), at, src, cur_sym, facts);
            }
            return;
        }
        if t == node {
            return;
        }
    }
    let mut cursor = node.walk();
    let mut more = cursor.goto_first_child();
    while more {
        let (child, field) = (cursor.node(), cursor.field_name());
        match field {
            // `p @ Placed(_, _)`, `p @ (_: Placed)`
            Some("name") => {
                let mut inner = node.child_by_field_name("pattern");
                while let Some(only) =
                    inner.filter(|p| p.kind() == "tuple_pattern" && p.named_child_count() == 1)
                {
                    inner = only.named_child(0);
                }
                let source = inner
                    .filter(|p| matches!(p.kind(), "case_class_pattern" | "typed_pattern"))
                    .and_then(|p| p.child_by_field_name("type"))
                    .map_or(TypeSource::Opaque, explicit);
                bind(child, source, at, src, cur_sym, facts);
            }
            Some("type" | "operator" | "interpolator") => {}
            _ if child.is_named() => walk_pattern(child, src, at, cur_type, cur_sym, facts),
            _ => {}
        }
        more = cursor.goto_next_sibling();
    }
}

/// `given Show[Money]` is `given_Show_Money` to the compiler: the type and its arguments by
/// their simple names.
fn given_name(ty: Node<'_>, src: &[u8]) -> String {
    let simple = |t: Node<'_>| {
        let t = t.child_by_field_name("type").unwrap_or(t);
        let text = node_text(t, src);
        text.rsplit('.').next().unwrap_or(text).to_string()
    };
    let args = ty.child_by_field_name("type_arguments").map(named);
    let parts = std::iter::once(ty).chain(args.into_iter().flatten());
    parts.fold("given".to_string(), |name, t| name + "_" + &simple(t))
}

fn value_symbol(name: String, owner: Option<&str>, signature: String, span: Span) -> SymbolDef {
    SymbolDef {
        name,
        owner_type: owner.map(str::to_string),
        trait_name: None,
        kind: SymbolKind::Variable,
        params: Vec::new(),
        // Its type stands on the field: a value is not a candidate for what `name(..)` returns.
        return_type: None,
        signature,
        span,
        locals: Vec::new(),
        decl: Default::default(),
    }
}

/// A `val`, `var` or `given` of a type or of a file: a definition, and a field of its type.
fn member_value(
    node: Node<'_>,
    names: Vec<String>,
    src: &[u8],
    cur_type: Option<&str>,
    facts: &mut FileFacts,
) -> Option<usize> {
    let span = code_span(node);
    let first = facts.symbols.len();
    let value = (node.child_by_field_name("value")).or_else(|| node.child_by_field_name("body"));
    let type_ref = (node.child_by_field_name("type"))
        .or_else(|| node.child_by_field_name("return_type"))
        .map(|t| TypeRef::from_raw(node_text(t, src)));
    // Of `val (a, b) = f()` neither name has the type of the value.
    let init = value
        .filter(|_| type_ref.is_none() && names.len() == 1)
        .and_then(|v| infer_expr_source(v, src));
    let head = node_text(node, src).lines().next().unwrap_or_default();
    let mut owner = (facts.types.iter_mut().rev()).find(|t| {
        cur_type == Some(t.name.as_str())
            && t.span.start_byte <= span.start_byte
            && span.end_byte <= t.span.end_byte
    });
    for name in names {
        if let Some(owner) = &mut owner {
            owner.fields.push(FieldDef {
                init: init.clone(),
                name: name.clone(),
                type_ref: type_ref.clone(),
                span,
            });
        }
        let sym = value_symbol(name, cur_type, compact_text(head), span);
        facts.symbols.push(sym);
    }
    (first < facts.symbols.len()).then_some(first)
}

/// The names a member's pattern defines: `val a`, `val a, b`, `val (a, b)`, `val Job(a) = ..`.
fn defined_names(pattern: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    match pattern.kind() {
        "identifier" => out.push(node_text(pattern, src).to_string()),
        "stable_identifier" | "stable_type_identifier" => {}
        _ => (named(pattern).into_iter()).for_each(|p| defined_names(p, src, out)),
    }
}

/// Whether the node is what a call calls: `c.total` in `c.total(1)` or `c.total[Int](1)`.
fn is_callee(node: Node<'_>) -> bool {
    let mut node = node;
    while let Some(p) = node.parent() {
        match p.kind() {
            "generic_function" | "parenthesized_expression" => node = p,
            "call_expression" => return p.child_by_field_name("function") == Some(node),
            _ => return false,
        }
    }
    false
}

/// What a call calls, without the type arguments and parentheses around it.
fn callee_of(call: Node<'_>) -> Option<Node<'_>> {
    let mut func = unwrap_parens(call.child_by_field_name("function")?);
    while func.kind() == "generic_function" {
        func = unwrap_parens(func.child_by_field_name("function")?);
    }
    Some(func)
}

fn walk(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
    bare: &mut Bare,
) {
    match node.kind() {
        "package_clause" => {
            if let Some(body) = node.child_by_field_name("body") {
                walk(body, src, cur_type, cur_sym, facts, bare);
            }
            return;
        }
        // Names in types and headers are no reads of a value.
        "export_declaration"
        | "self_type"
        | "stable_type_identifier"
        | "singleton_type"
        | "type_definition"
        | "type_parameters"
        | "modifiers" => return,
        "import_declaration" => {
            let kids = named(node);
            // `import a.b.Logger`, `import a.b.{Logger, X}`: names a type brings in as is.
            let plain: Vec<Node<'_>> = match kids.last() {
                Some(sel) if sel.kind() == "namespace_selectors" => named(*sel),
                Some(last) => vec![*last],
                None => Vec::new(),
            };
            for n in plain.into_iter().filter(|n| n.kind() == "identifier") {
                let name = node_text(n, src).to_string();
                facts.imports.push(Import {
                    local_name: name.clone(),
                    original_name: name,
                    module_path: node_text(node, src).to_string(),
                });
            }
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if child.kind() == "namespace_selectors" {
                    let mut sc = child.walk();
                    for sel in child.named_children(&mut sc) {
                        if sel.kind() == "arrow_renamed_identifier"
                            && let (Some(n), Some(a)) = (
                                sel.child_by_field_name("name"),
                                sel.child_by_field_name("alias"),
                            )
                        {
                            let orig = node_text(n, src).to_string();
                            facts.imports.push(Import {
                                local_name: node_text(a, src).to_string(),
                                original_name: orig.clone(),
                                module_path: node_text(node, src).to_string(),
                            });
                        }
                    }
                }
            }
            return;
        }
        // `extension (o: Order) def ship2()`: the methods belong to the receiver's type.
        "extension_definition" => {
            let receiver = node
                .child_by_field_name("parameters")
                .and_then(|p| p.named_child(0))
                .and_then(|p| p.child_by_field_name("type"))
                .map(|t| normalize_type_name(node_text(t, src)))
                .filter(|t| !t.is_empty());
            if let Some(owner) = receiver {
                let first = facts.symbols.len();
                for body in node.children_by_field_name("body", &mut node.walk()) {
                    walk(body, src, Some(&owner), None, facts, bare);
                }
                // The extension's own parameter (`o` in `extension (o: Order)`) is in scope
                // inside every method it declares.
                let param = node
                    .child_by_field_name("parameters")
                    .and_then(|p| p.named_child(0))
                    .and_then(|p| {
                        Some(ParamDef {
                            mode: "",
                            name: node_text(p.child_by_field_name("name")?, src).to_string(),
                            type_ref: Some(TypeRef::from_raw(&owner)),
                            is_variadic: false,
                            is_optional: false,
                        })
                    });
                if let Some(param) = param {
                    for sym in &mut facts.symbols[first..] {
                        sym.params.push(param.clone());
                    }
                }
            }
            return;
        }
        "class_definition" | "trait_definition" | "object_definition" | "enum_definition" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let kind = match node.kind() {
                "trait_definition" => TypeKind::Trait,
                "enum_definition" => TypeKind::Enum,
                _ => TypeKind::Class,
            };
            let mut supertypes = Vec::new();
            if let Some(ext) = node.child_by_field_name("extend") {
                let mut ec = ext.walk();
                for sub in ext.named_children(&mut ec) {
                    let norm = normalize_type_name(node_text(sub, src));
                    if !norm.is_empty() && !supertypes.contains(&norm) {
                        supertypes.push(norm);
                    }
                }
            }
            let mut fields = Vec::new();
            let mut values = Vec::new();
            for cp in node.children_by_field_name("class_parameters", &mut node.walk()) {
                let mut pc = cp.walk();
                for p in cp.named_children(&mut pc) {
                    if p.kind() == "class_parameter"
                        && let Some(n) = p.child_by_field_name("name")
                    {
                        fields.push(FieldDef {
                            init: None,
                            name: node_text(n, src).to_string(),
                            type_ref: p
                                .child_by_field_name("type")
                                .map(|t| TypeRef::from_raw(node_text(t, src))),
                            span: node_span(p),
                        });
                        // A one-line header stays whole, so that `impact` counts a changed
                        // parameter as a change of the constructor.
                        if p.start_position().row > node.start_position().row {
                            values.push(value_symbol(
                                node_text(n, src).to_string(),
                                Some(&type_name),
                                compact_text(node_text(p, src)),
                                node_span(p),
                            ));
                        }
                    }
                }
            }
            // Enum cases are static fields of the enum (`Color.Red.paint()`).
            if node.kind() == "enum_definition"
                && let Some(body) = node.child_by_field_name("body")
            {
                for case in named(body)
                    .into_iter()
                    .filter(|c| c.kind() == "enum_case_definitions")
                    .flat_map(named)
                {
                    if let Some(n) = case.child_by_field_name("name") {
                        fields.push(FieldDef {
                            init: None,
                            name: node_text(n, src).to_string(),
                            type_ref: Some(TypeRef::from_raw(&type_name)),
                            span: code_span(case),
                        });
                    }
                }
            }
            facts.types.push(TypeDef {
                name: type_name.clone(),
                kind,
                supertypes,
                fields,
                span: code_span(node),
                schema: None,
            });
            facts.symbols.extend(values);
            if let Some(body) = node.child_by_field_name("body") {
                let mut bcur = body.walk();
                for child in body.named_children(&mut bcur) {
                    walk(child, src, Some(&type_name), None, facts, bare);
                }
            }
            return;
        }
        // `given x: Show[Money] with { .. }` declares an object, `given x: Show[Money] = ..` a value.
        "given_definition" => {
            let ty = node.child_by_field_name("return_type");
            let name = match (node.child_by_field_name("name"), ty) {
                (Some(n), _) => node_text(n, src).to_string(),
                (None, Some(t)) => given_name(t, src),
                (None, None) => return,
            };
            let body = node.child_by_field_name("body");
            match body.filter(|b| b.kind() == "with_template_body") {
                Some(body) => {
                    facts.types.push(TypeDef {
                        name: name.clone(),
                        kind: TypeKind::Class,
                        supertypes: ty
                            .map(|t| normalize_type_name(node_text(t, src)))
                            .into_iter()
                            .collect(),
                        fields: Vec::new(),
                        span: code_span(node),
                        schema: None,
                    });
                    for child in named(body) {
                        walk(child, src, Some(&name), None, facts, bare);
                    }
                }
                None => {
                    let sym = match cur_sym {
                        Some(_) => cur_sym,
                        None => member_value(node, vec![name], src, cur_type, facts),
                    };
                    if let Some(body) = body {
                        walk(body, src, cur_type, sym, facts, bare);
                    }
                }
            }
            return;
        }
        "function_definition" | "function_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let kind = if cur_type.is_some() {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            };
            let params = node
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src))
                .unwrap_or_default();
            let return_type = node
                .child_by_field_name("return_type")
                .map(|t| TypeRef::from_raw(node_text(t, src)));
            let body = node.child_by_field_name("body");
            let sig = compact_signature(src, node, body.map(|b| b.start_byte()));
            if cur_sym.is_some()
                && let Some(block) = node.parent()
            {
                bare.local_defs.push((name.clone(), node_span(block)));
            }
            let sym_idx = facts.symbols.len();
            facts.symbols.push(SymbolDef {
                name,
                owner_type: cur_type.map(str::to_string),
                trait_name: None,
                kind,
                params,
                return_type,
                signature: sig,
                span: code_span(node),
                locals: Vec::new(),
                decl: Default::default(),
            });
            // `(implicit s: Session)`: not among `params`, which arguments are counted against.
            let mut cursor = node.walk();
            let lists = node.children_by_field_name("parameters", &mut cursor);
            for p in lists.skip(1).flat_map(named) {
                if let (Some(n), Some(t)) =
                    (p.child_by_field_name("name"), p.child_by_field_name("type"))
                {
                    let ty = TypeSource::Explicit(TypeRef::from_raw(node_text(t, src)));
                    let at = (p.start_byte(), code_span(node));
                    bind(n, ty, at, src, Some(sym_idx), facts);
                }
            }
            if let Some(b) = body {
                walk(b, src, cur_type, Some(sym_idx), facts, bare);
            }
            return;
        }
        "val_definition" | "var_definition" | "val_declaration" | "var_declaration" => {
            let Some(pat) =
                (node.child_by_field_name("pattern")).or_else(|| node.child_by_field_name("name"))
            else {
                return;
            };
            let member = cur_sym.is_none()
                && node.parent().is_some_and(|p| {
                    matches!(
                        p.kind(),
                        "template_body" | "with_template_body" | "enum_body" | "compilation_unit"
                    )
                });
            let value = node.child_by_field_name("value");
            let sym = if member {
                let mut names = Vec::new();
                defined_names(pat, src, &mut names);
                member_value(node, names, src, cur_type, facts)
            } else {
                let at = (node.start_byte(), find_enclosing_scope(node));
                if pat.kind() == "identifier" {
                    let source = match node.child_by_field_name("type") {
                        Some(ty) => {
                            Some(TypeSource::Explicit(TypeRef::from_raw(node_text(ty, src))))
                        }
                        None => value.and_then(|v| infer_expr_source(v, src)),
                    };
                    let source = source.unwrap_or(TypeSource::Opaque);
                    bind(pat, source, at, src, cur_sym, facts);
                } else {
                    walk_pattern(pat, src, at, cur_type, cur_sym, facts);
                }
                cur_sym
            };
            if let Some(value) = value {
                walk(value, src, cur_type, sym, facts, bare);
            }
            return;
        }
        "case_clause" => {
            if let Some(pat) = node.child_by_field_name("pattern") {
                let at = (pat.start_byte(), node_span(node));
                walk_pattern(pat, src, at, cur_type, cur_sym, facts);
            }
        }
        "lambda_expression" => {
            for p in node.children_by_field_name("parameters", &mut node.walk()) {
                let binders = if p.kind() == "bindings" {
                    named(p)
                } else {
                    vec![p]
                };
                for b in binders {
                    let source = b
                        .child_by_field_name("type")
                        .map_or(TypeSource::Opaque, |t| {
                            TypeSource::Explicit(TypeRef::from_raw(node_text(t, src)))
                        });
                    let name = b.child_by_field_name("name").unwrap_or(b);
                    let at = (node.start_byte(), node_span(node));
                    bind(name, source, at, src, cur_sym, facts);
                }
            }
        }
        "enumerator" => {
            let kids = named(node);
            if let [pat, value, ..] = kids[..] {
                // The value is read before its name exists: `job <- job.next`.
                let scope = node.parent().and_then(|p| p.parent()).unwrap_or(node);
                let at = (value.end_byte().saturating_sub(1), node_span(scope));
                walk_pattern(pat, src, at, cur_type, cur_sym, facts);
            }
            for kid in kids.into_iter().skip(1) {
                walk(kid, src, cur_type, cur_sym, facts, bare);
            }
            return;
        }
        // `c.total`: a method declared without parentheses is called so, and a `val` read so.
        // shortcut: a member named in upper case is not listed (`Foo.Bar` is mostly an object).
        "field_expression" => {
            let parts = (
                node.child_by_field_name("value"),
                node.child_by_field_name("field"),
            );
            if let (Some(value), Some(field)) = parts {
                if !is_callee(node) && !starts_uppercase(field, src) {
                    let recv = Some(receiver_of(value, src));
                    let read = method_ref(node, field, recv, src, cur_type, cur_sym);
                    facts.calls.push(read);
                }
                walk(value, src, cur_type, cur_sym, facts, bare);
            }
            return;
        }
        // `repo load b` is `repo.load(b)`, `xs toList` is `xs.toList`.
        "infix_expression" | "postfix_expression" => {
            let kids = named(node);
            if let [left, op, ..] = kids[..]
                && op.kind() == "identifier"
            {
                let mut call = method_ref(
                    node,
                    op,
                    Some(receiver_of(left, src)),
                    src,
                    cur_type,
                    cur_sym,
                );
                call.args = infix_args(node, src);
                facts.calls.push(call);
            }
            for (_, kid) in kids.into_iter().enumerate().filter(|(i, _)| *i != 1) {
                walk(kid, src, cur_type, cur_sym, facts, bare);
            }
            return;
        }
        // `count = 1` writes, `copy(cents = 1)` names a parameter.
        "assignment_expression" => {
            for side in named(node) {
                if side.kind() != "identifier" || node.child_by_field_name("left") != Some(side) {
                    walk(side, src, cur_type, cur_sym, facts, bare);
                }
            }
            return;
        }
        "identifier"
            if !is_callee(node)
                && !starts_uppercase(node, src)
                && !matches!(node_text(node, src), "this" | "super") =>
        {
            let recv = cur_type.map(|_| ReceiverExpr::This);
            bare.reads
                .push(method_ref(node, node, recv, src, cur_type, cur_sym));
        }
        "call_expression" => {
            extract_call(node, src, cur_type, cur_sym, facts);
        }
        "instance_expression" => {
            let args = node
                .named_children(&mut node.walk())
                .find(|c| c.kind() == "arguments")
                .map(|a| parse_args(a, src))
                .unwrap_or_default();
            let ty = node.named_child(0);
            facts
                .calls
                .extend(constructor_call(node, ty, args, src, cur_type, cur_sym));
        }
        _ => {}
    }

    let mut cursor = node.walk();
    let mut more = cursor.goto_first_child();
    while more {
        // A declared name, a binder and the `s` of `s"..."` are no reads.
        let binds = matches!(
            cursor.field_name(),
            Some("name" | "pattern" | "parameters" | "interpolator")
        );
        if cursor.node().is_named() && !binds {
            walk(cursor.node(), src, cur_type, cur_sym, facts, bare);
        }
        more = cursor.goto_next_sibling();
    }
}

fn starts_uppercase(name: Node<'_>, src: &[u8]) -> bool {
    node_text(name, src).starts_with(char::is_uppercase)
}

/// The receiver of a member that is surely one: an expression of a form not read is `Unknown`,
/// never none (`_.total`, `"a".total`).
fn receiver_of(value: Node<'_>, src: &[u8]) -> ReceiverExpr {
    parse_receiver(value, src).unwrap_or(ReceiverExpr::Unknown)
}

/// The arguments of `a plus b` and `a plus (b, c)`; none of `a toList`.
fn infix_args(node: Node<'_>, src: &[u8]) -> Vec<ArgExpr> {
    match node.child_by_field_name("right") {
        Some(right) if right.kind() == "tuple_expression" => parse_args(right, src),
        Some(right) => vec![parse_arg(right, src)],
        None => Vec::new(),
    }
}

fn extract_params(params: Node<'_>, src: &[u8]) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = params.walk();
    for child in params.named_children(&mut cursor) {
        if child.kind() == "parameter" {
            let name = child
                .child_by_field_name("name")
                .map(|n| node_text(n, src).to_string())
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

fn extract_call(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let Some(func) = callee_of(node) else {
        return;
    };
    let (callee_name, receiver, line) = match func.kind() {
        "field_expression" => {
            let Some(field) = func.child_by_field_name("field") else {
                return;
            };
            (
                node_text(field, src).to_string(),
                func.child_by_field_name("value")
                    .map(|v| receiver_of(v, src)),
                field.start_position().row + 1,
            )
        }
        "identifier" => (
            node_text(func, src).to_string(),
            cur_type.map(|_| ReceiverExpr::This),
            func.start_position().row + 1,
        ),
        _ => return,
    };
    let args = node
        .child_by_field_name("arguments")
        .map(|a| parse_args(a, src))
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

/// The class of `new A(1) { .. }`; none of `new A with B`, whose members come from both.
fn created_type(new: Node<'_>) -> Option<Node<'_>> {
    let mut types = named(new);
    types.retain(|n| !matches!(n.kind(), "arguments" | "template_body"));
    match types[..] {
        [only] if only.kind() != "compound_type" => Some(only),
        _ => None,
    }
}

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_parens(node);
    match node.kind() {
        "instance_expression" => {
            created_type(node).map(|t| TypeSource::Constructed(written_type(t, src)))
        }
        "call_expression" => {
            let func = callee_of(node)?;
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "field_expression" => Some(TypeSource::CallReturn {
                    receiver: func
                        .child_by_field_name("value")
                        .and_then(|v| parse_receiver(v, src)),
                    method: node_text(func.child_by_field_name("field")?, src).to_string(),
                    arg_count,
                }),
                "identifier" => {
                    let name = node_text(func, src);
                    if name.chars().next().is_some_and(|c| c.is_uppercase()) {
                        Some(TypeSource::Constructed(name.to_string()))
                    } else {
                        Some(TypeSource::CallReturn {
                            receiver: None,
                            method: name.to_string(),
                            arg_count,
                        })
                    }
                }
                _ => None,
            }
        }
        "field_expression" => Some(TypeSource::FieldAccess {
            receiver: parse_receiver(node.child_by_field_name("value")?, src)?,
            field: node_text(node.child_by_field_name("field")?, src).to_string(),
        }),
        "identifier" => Some(TypeSource::Alias(node_text(node, src).to_string())),
        _ => parse_literal(node).map(TypeSource::Literal),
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
        "identifier" => Some(ReceiverExpr::Ident(node_text(node, src).to_string())),
        "instance_expression" => {
            created_type(node).map(|t| ReceiverExpr::Constructed(written_type(t, src)))
        }
        "field_expression" => {
            let mut chain = Vec::new();
            collect_chain(node, src, &mut chain);
            (!chain.is_empty()).then_some(ReceiverExpr::FieldChain(chain))
        }
        "call_expression" => {
            let func = callee_of(node)?;
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "field_expression" => Some(ReceiverExpr::CallChain {
                    receiver: func
                        .child_by_field_name("value")
                        .and_then(|v| parse_receiver(v, src))
                        .map(Arc::new),
                    method: node_text(func.child_by_field_name("field")?, src).to_string(),
                    arg_count,
                }),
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

fn collect_chain(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let node = unwrap_parens(node);
    match node.kind() {
        "this" => out.push("this".to_string()),
        "identifier" => out.push(node_text(node, src).to_string()),
        "field_expression" => {
            if let Some(v) = node.child_by_field_name("value") {
                collect_chain(v, src, out);
            }
            if let Some(f) = node.child_by_field_name("field") {
                out.push(node_text(f, src).to_string());
            }
        }
        _ => {}
    }
}

fn parse_args(args_node: Node<'_>, src: &[u8]) -> Vec<ArgExpr> {
    let mut out = Vec::new();
    let mut cursor = args_node.walk();
    for child in args_node.named_children(&mut cursor) {
        out.push(parse_arg(child, src));
    }
    out
}

fn parse_arg(node: Node<'_>, src: &[u8]) -> ArgExpr {
    let arg = unwrap_parens(node);
    match arg.kind() {
        "identifier" => ArgExpr::Ident(node_text(arg, src).to_string()),
        "instance_expression" => arg
            .named_child(0)
            .map(|t| ArgExpr::Constructed(written_type(t, src)))
            .unwrap_or(ArgExpr::Unknown),
        _ => parse_literal(arg).map_or(ArgExpr::Unknown, ArgExpr::Literal),
    }
}

fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    match node.kind() {
        "integer_literal" => Some(PrimitiveType::Int),
        "floating_point_literal" => Some(PrimitiveType::Float),
        "string" => Some(PrimitiveType::String),
        "boolean_literal" => Some(PrimitiveType::Bool),
        "character_literal" => Some(PrimitiveType::Char),
        "null_literal" => Some(PrimitiveType::Null),
        _ => None,
    }
}
