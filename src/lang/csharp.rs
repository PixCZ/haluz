use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, Decl, FieldDef, FileFacts, Import, LangId, LocalBinding, MOD_EXPLICIT,
    MOD_INTERNAL, MOD_OVERRIDE, MOD_PRIVATE, MOD_PROTECTED, MOD_PUBLIC, MOD_RECEIVER,
    MOD_REF_RESULT, MOD_STATIC, MOD_VIRTUAL, ParamDef, PrimitiveType, ReceiverExpr, Span,
    SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource, cs_delegate_sig,
    normalize_type_name, split_top_level,
};
use crate::lang::java::push_type_use;
use crate::lang::{
    LanguageLayer, bind_typed_params, callback_param_locals, compact_signature, compact_text,
    constructor_call, find_enclosing_scope, memo_receiver, method_ref, named, named_child_count,
    no_ws, node_span, node_text, receiver_link, resolve_bounded_type_ref, unwrap_parens,
    written_params, written_type,
};

pub struct CSharpLayer;

impl LanguageLayer for CSharpLayer {
    fn id(&self) -> LangId {
        LangId::CSharp
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["cs"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_c_sharp::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::CSharp);
        let empty_bounds = HashMap::new();
        walk(
            tree.root_node(),
            source,
            None,
            None,
            &empty_bounds,
            &mut facts,
        );
        if tree.root_node().has_error() {
            let read = spaces_by_text(&String::from_utf8_lossy(source));
            if read.len() != facts.generics.cs_spaces.len() {
                facts.generics.cs_spaces = read;
            }
        }
        keep_only_new(tree.root_node(), source, &mut facts);
        collect_type_uses(tree.root_node(), source, &mut facts);
        facts
    }
}

/// The namespaces of a file the grammar misreads: `#if` branches that share a brace leave no
/// `namespace_declaration`.
// shortcut: braces in strings and comments are counted; skip them if a namespace ends early.
fn spaces_by_text(src: &str) -> Vec<(usize, usize, String)> {
    let mut out: Vec<(usize, usize, String)> = Vec::new();
    let mut open: Vec<(usize, i32)> = Vec::new();
    let (mut depth, mut pos) = (0, 0);
    // A name read whose `{` or `;` is still to come; in an `#else` branch.
    let (mut named, mut other) = (false, false);
    for line in src.split_inclusive('\n') {
        let text = line.trim_start_matches('\u{feff}').trim_start();
        if text.starts_with("#else") || text.starts_with("#elif") {
            other = true;
        } else if text.starts_with("#endif") {
            other = false;
        }
        let name: String = (text
            .strip_prefix("namespace ")
            .unwrap_or("")
            .trim_start()
            .chars())
        .take_while(|&c| c.is_alphanumeric() || matches!(c, '_' | '.'))
        .collect();
        if !name.is_empty() {
            // `namespace A #else namespace B #endif {`: one brace, one namespace.
            if named {
                out.pop();
            }
            out.push((pos, usize::MAX, name));
            named = true;
        }
        for (i, b) in line.bytes().enumerate() {
            match b {
                b';' => named = false,
                // The other branch's brace is the one already counted.
                b'{' if other => {
                    if std::mem::take(&mut named) {
                        out.pop();
                    }
                }
                b'{' => {
                    depth += 1;
                    if std::mem::take(&mut named) {
                        open.push((out.len() - 1, depth));
                    }
                }
                b'}' if !other => {
                    if let Some((space, _)) = open.pop_if(|(_, d)| *d == depth) {
                        out[space].1 = pos + i + 1;
                    }
                    depth -= 1;
                }
                _ => {}
            }
        }
        pos += line.len();
    }
    out
}

/// Every constraint of each type parameter of `node`, written order, with a constraint that is
/// itself a type parameter replaced by that parameter's constraints (`parent`: a class one).
fn csharp_constraints(
    node: Node<'_>,
    src: &[u8],
    parent: &HashMap<String, String>,
) -> Vec<(String, Vec<String>)> {
    let mut out: Vec<(String, Vec<String>)> = Vec::new();
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "type_parameter_constraints_clause" {
            continue;
        }
        let mut param_name = None;
        let mut list = Vec::new();
        let mut ccur = child.walk();
        for sub in child.named_children(&mut ccur) {
            if sub.kind() == "identifier" && param_name.is_none() {
                param_name = Some(node_text(sub, src).trim().to_string());
            } else if sub.kind() == "type_parameter_constraint"
                && let Some(first) = sub.named_child(0)
                && first.kind() != "constructor_constraint"
            {
                let norm = normalize_type_name(node_text(first, src));
                if !norm.is_empty()
                    && !matches!(
                        norm.as_str(),
                        "class" | "struct" | "notnull" | "unmanaged" | "default"
                    )
                {
                    list.push(norm);
                }
            }
        }
        if let Some(p) = param_name {
            out.push((p, list));
        }
    }
    // A cycle is a compile error: eight rounds bound it.
    for _ in 0..8 {
        let snapshot = out.clone();
        let mut changed = false;
        for (tp, list) in &mut out {
            let mut next = Vec::new();
            for c in list.iter() {
                if c == tp {
                    changed = true;
                } else if let Some((_, l)) = snapshot.iter().find(|(k, _)| k == c) {
                    next.extend(l.iter().filter(|x| *x != tp).cloned());
                    changed = true;
                } else if let Some(b) = parent.get(c) {
                    next.push(b.clone());
                    changed = true;
                } else {
                    next.push(c.clone());
                }
            }
            *list = next;
        }
        if !changed {
            break;
        }
    }
    out
}

fn extract_csharp_type_bounds(
    node: Node<'_>,
    src: &[u8],
    parent: &HashMap<String, String>,
) -> HashMap<String, String> {
    let mut bounds = parent.clone();
    for (tp, list) in csharp_constraints(node, src, parent) {
        if let Some(first) = list.into_iter().next() {
            bounds.insert(tp, first);
        }
    }
    bounds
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
        "using_directive" => {
            extract_using(node, src, facts);
            return;
        }
        "namespace_declaration" | "file_scoped_namespace_declaration" => {
            if let Some(name) = node.child_by_field_name("name") {
                // `namespace A.B;` goes to the end of the file.
                let end = match node.kind() {
                    "namespace_declaration" => node.end_byte(),
                    _ => usize::MAX,
                };
                let name = node_text(name, src).split_whitespace().collect();
                facts
                    .generics
                    .cs_spaces
                    .push((node.start_byte(), end, name));
            }
        }
        "class_declaration"
        | "interface_declaration"
        | "struct_declaration"
        | "record_declaration"
        | "enum_declaration"
        | "delegate_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let kind = match node.kind() {
                "interface_declaration" => TypeKind::Interface,
                "struct_declaration" => TypeKind::Struct,
                "enum_declaration" => TypeKind::Enum,
                "delegate_declaration" => TypeKind::TypeAlias,
                _ => TypeKind::Class,
            };

            let class_bounds = extract_csharp_type_bounds(node, src, type_bounds);
            let mut supertypes = Vec::new();
            let mut fields = Vec::new();
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                match child.kind() {
                    "type_parameter_list" => {
                        let names: Vec<String> = named(child)
                            .into_iter()
                            .filter_map(|p| p.child_by_field_name("name"))
                            .map(|n| node_text(n, src).to_string())
                            .collect();
                        facts.generics.params.push((type_name.clone(), names));
                        let modes: Vec<&'static str> = named(child)
                            .into_iter()
                            .map(|p| {
                                let mut c = p.walk();
                                p.children(&mut c)
                                    .find_map(|k| match k.kind() {
                                        "in" => Some("in"),
                                        "out" => Some("out"),
                                        _ => None,
                                    })
                                    .unwrap_or("")
                            })
                            .collect();
                        if modes.iter().any(|m| !m.is_empty()) {
                            facts.generics.variance.push((type_name.clone(), modes));
                        }
                    }
                    "base_list" => {
                        collect_base_list(child, src, &mut supertypes);
                        record_generic_supers(child, src, &type_name, facts);
                    }
                    // Primary constructor / positional record parameters are members.
                    "parameter_list" if kind != TypeKind::TypeAlias => {
                        if node.kind() == "record_declaration" {
                            let at = child.start_byte();
                            facts.declared_from.insert(at, at);
                        }
                        for p in extract_params(child, src, &class_bounds) {
                            fields.push(FieldDef {
                                init: None,
                                name: p.name,
                                type_ref: p.type_ref,
                                span: node_span(child),
                            });
                        }
                    }
                    // `delegate C1 Maker(int x)`: recorded as the `Func<int, C1>` it is shaped
                    // like, so what reads `Func`/`Action` reads a declared delegate too.
                    // shortcut: a generic delegate is left out: its `T` would be read as a type.
                    "parameter_list" if node.child_by_field_name("type_parameters").is_none() => {
                        let types: Option<Vec<String>> = extract_params(child, src, &class_bounds)
                            .into_iter()
                            .map(|p| p.type_ref.map(|t| t.raw))
                            .collect();
                        if let Some(mut parts) = types {
                            let head = match node
                                .child_by_field_name("type")
                                .map(|t| node_text(t, src).trim())
                            {
                                Some("void") | None => "Action",
                                Some(ret) => {
                                    parts.push(ret.to_string());
                                    "Func"
                                }
                            };
                            let text = if parts.is_empty() {
                                head.to_string()
                            } else {
                                format!("{head}<{}>", parts.join(", "))
                            };
                            facts.fn_aliases.push((type_name.clone(), text));
                        }
                    }
                    _ => {}
                }
            }

            if let Some(body) = node.child_by_field_name("body") {
                let mut bcursor = body.walk();
                for member in body.named_children(&mut bcursor) {
                    match member.kind() {
                        "field_declaration" | "event_field_declaration" => {
                            extract_field_decl(member, src, &class_bounds, &mut fields)
                        }
                        "enum_member_declaration" => {
                            if let Some(n) = member.child_by_field_name("name") {
                                fields.push(FieldDef {
                                    init: None,
                                    name: node_text(n, src).to_string(),
                                    type_ref: Some(TypeRef::from_raw(&type_name)),
                                    span: node_span(member),
                                });
                            }
                        }
                        "property_declaration" | "event_declaration" => {
                            if let Some(pname) = member.child_by_field_name("name") {
                                let type_ref = member.child_by_field_name("type").map(|t| {
                                    resolve_bounded_type_ref(
                                        node_text(referent(t), src),
                                        &class_bounds,
                                    )
                                });
                                let mut c = member.walk();
                                let text = (member.named_children(&mut c))
                                    .find(|k| !matches!(k.kind(), "attribute_list" | "comment"));
                                facts.declared_from.insert(
                                    member.start_byte(),
                                    text.map_or(member.start_byte(), |k| k.start_byte()),
                                );
                                fields.push(FieldDef {
                                    init: None,
                                    name: node_text(pname, src).to_string(),
                                    type_ref,
                                    span: node_span(member),
                                });
                            }
                        }
                        _ => {}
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

            if let Some(body) = node.child_by_field_name("body") {
                let mut bcursor = body.walk();
                for child in body.named_children(&mut bcursor) {
                    walk(child, src, Some(&type_name), None, &class_bounds, facts);
                }
            }
            return;
        }
        // `int Done { get => _done; set { _done = value; AddEvent(); } }`, `int X => Y();`:
        // accessor bodies get the property as their symbol.
        "property_declaration"
            if cur_sym.is_none()
                && named(node).iter().any(|c| {
                    c.kind() == "arrow_expression_clause"
                        || (c.kind() == "accessor_list"
                            && named(*c)
                                .iter()
                                .any(|a| a.child_by_field_name("body").is_some()))
                }) =>
        {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let body_start = named(node)
                .into_iter()
                .find(|c| matches!(c.kind(), "accessor_list" | "arrow_expression_clause"))
                .map(|c| c.start_byte());
            let sym_idx = facts.symbols.len();
            facts.symbols.push(SymbolDef {
                name: node_text(name_node, src).to_string(),
                owner_type: cur_type.map(str::to_string),
                kind: SymbolKind::Variable,
                return_type: node
                    .child_by_field_name("type")
                    .map(|t| resolve_bounded_type_ref(node_text(referent(t), src), type_bounds)),
                signature: compact_signature(src, node, body_start),
                span: node_span(node),
                ..Default::default()
            });
            for child in named(node) {
                walk(child, src, cur_type, Some(sym_idx), type_bounds, facts);
            }
            return;
        }
        "method_declaration"
        | "constructor_declaration"
        | "local_function_statement"
        | "indexer_declaration"
        | "operator_declaration"
        | "conversion_operator_declaration" => {
            let name = match node.child_by_field_name("name") {
                Some(n) => node_text(n, src).to_string(),
                // Nameless members: `Owner.this`; operators carry their metadata name
                // (`op_Addition`), `operator` only when the table has none.
                None => match node.kind() {
                    "indexer_declaration" => "this".to_string(),
                    "operator_declaration" | "conversion_operator_declaration" => {
                        declared_operator_name(node)
                    }
                    _ => return,
                },
            };
            let sym_bounds = extract_csharp_type_bounds(node, src, type_bounds);
            let kind = if node.kind() == "constructor_declaration" {
                SymbolKind::Constructor
            } else {
                SymbolKind::Method
            };
            let return_type = if kind == SymbolKind::Constructor {
                cur_type.map(TypeRef::from_raw)
            } else {
                node.child_by_field_name("returns")
                    .or_else(|| node.child_by_field_name("type"))
                    .map(|n| resolve_bounded_type_ref(node_text(referent(n), src), &sym_bounds))
            };
            let mut params = node
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src, &sym_bounds))
                .unwrap_or_default();
            // C# 14 `extension(Target t) { void Bump() {..} }`: a member is stored as the
            // classic extension method the compiler lowers it to, `Bump(this Target t)`.
            // shortcut: properties and operators of an extension block keep the class as owner.
            let block = (node.kind() == "method_declaration")
                .then(|| node.parent())
                .flatten()
                .filter(|b| b.kind() == "extension_body")
                .and_then(|b| b.parent())
                .filter(|d| d.kind() == "extension_declaration");
            let recv = block.and_then(|d| {
                named(d)
                    .into_iter()
                    .find(|c| c.kind() == "receiver_parameter")
            });
            let rtype = recv.and_then(|r| r.child_by_field_name("type"));
            let is_static = named(node)
                .iter()
                .any(|c| c.kind() == "modifier" && node_text(*c, src).trim() == "static");
            // The receiver is a parameter the body can read (`t.Own()`).
            let receiver_param = recv
                .zip(rtype)
                .filter(|_| !is_static)
                .and_then(|(r, t)| Some((r, r.child_by_field_name("name")?, t)));
            if let Some((_, name, t)) = receiver_param {
                params.insert(
                    0,
                    ParamDef {
                        name: node_text(name, src).to_string(),
                        type_ref: Some(resolve_bounded_type_ref(node_text(t, src), &sym_bounds)),
                        ..Default::default()
                    },
                );
            }
            // Extension method `static Storage Touch(this Storage s)`: a member of `Storage`.
            let extended = node
                .child_by_field_name("parameters")
                .and_then(|p| named(p).into_iter().find(|c| c.kind() == "parameter"))
                .filter(|p| {
                    node_text(*p, src)
                        .trim_start()
                        .strip_prefix("this")
                        .is_some_and(|r| r.starts_with(char::is_whitespace))
                })
                .and_then(|p| p.child_by_field_name("type"))
                .or(rtype)
                // `this T x where T : IFoo` extends `IFoo`.
                .map(|t| resolve_bounded_type_ref(node_text(t, src), &sym_bounds).base);
            let body = node
                .child_by_field_name("body")
                .or_else(|| node.child_by_field_name("accessors"))
                .or_else(|| node.child_by_field_name("value"));
            let sig = match block {
                Some(decl) => block_signature(
                    src,
                    node,
                    body.map(|b| b.start_byte()),
                    decl,
                    receiver_param.map(|(r, _, _)| r),
                    params.len() > usize::from(receiver_param.is_some()),
                ),
                None => compact_signature(src, node, body.map(|b| b.start_byte())),
            };
            // A local function sees the enclosing method's parameters and earlier locals.
            let mut locals: Vec<LocalBinding> = cur_sym
                .and_then(|i| facts.symbols.get(i))
                .map(|outer| {
                    let span = outer.span;
                    outer
                        .params
                        .iter()
                        .filter_map(|p| {
                            Some(LocalBinding {
                                name: p.name.clone(),
                                decl_byte: span.start_byte,
                                scope_span: span,
                                source: TypeSource::Explicit(p.type_ref.clone()?),
                            })
                        })
                        .chain(outer.locals.iter().cloned())
                        .collect()
                })
                .unwrap_or_default();
            // A `Func<.., R>` parameter invoked (`make(1).M()`) gives `R`: see `invoked_local`.
            let own = node_span(node);
            locals.extend(params.iter().filter_map(|p| {
                invoked_local(
                    &p.name,
                    &p.type_ref.as_ref()?.raw,
                    own.start_byte,
                    own,
                    &sym_bounds,
                )
            }));
            let sym_idx = facts.symbols.len();
            let written = node
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src, &HashMap::new()))
                .unwrap_or_default();
            let decl = method_decl(node, src, block, rtype, receiver_param.is_some(), &written);
            for (tp, list) in csharp_constraints(node, src, type_bounds) {
                if list.is_empty() {
                    continue;
                }
                if list.len() >= 2 {
                    for (w, p) in written.iter().zip(&params) {
                        if w.type_ref.as_ref().is_some_and(|t| t.base == tp) {
                            facts.generics.cs_constraints.push((
                                sym_idx,
                                p.name.clone(),
                                list.clone(),
                            ));
                        }
                    }
                }
                facts.generics.cs_constraints.push((sym_idx, tp, list));
            }
            // The enclosing types' own, which the method may not redeclare unnoticed (CS0693).
            let own: Vec<&str> = decl.type_params.iter().map(|t| t.0.as_str()).collect();
            for (tp, bound) in type_bounds.iter().filter(|b| !own.contains(&b.0.as_str())) {
                (facts.generics.cs_constraints).push((sym_idx, tp.clone(), vec![bound.clone()]));
            }
            let explicit = (named(node).into_iter())
                .find(|c| c.kind() == "explicit_interface_specifier")
                .and_then(|c| c.named_child(0));
            if let Some(i) = explicit {
                (facts.generics.cs_explicit).push((sym_idx, no_ws(node_text(i, src))));
            }
            facts.symbols.push(SymbolDef {
                name,
                // `StorageExtensions.Touch` still finds it through the declaring class.
                trait_name: extended.as_ref().and(cur_type).map(str::to_string),
                owner_type: extended.or_else(|| cur_type.map(str::to_string)),
                kind,
                params,
                return_type,
                signature: sig,
                span: node_span(node),
                locals,
                decl,
            });
            // `: base(n)` / `: this(n)`: a call of the base or own constructor.
            if let Some(init) = named(node)
                .into_iter()
                .find(|c| c.kind() == "constructor_initializer")
                && let Some(class) = node.parent().and_then(|p| p.parent())
            {
                let mut c = init.walk();
                let target = if init.children(&mut c).any(|k| k.kind() == "base") {
                    named(class)
                        .into_iter()
                        .find(|c| c.kind() == "base_list")
                        .and_then(|b| b.named_child(0))
                } else {
                    class.child_by_field_name("name")
                };
                let args = named(init)
                    .into_iter()
                    .find(|c| c.kind() == "argument_list")
                    .map(|a| parse_args(a, src))
                    .unwrap_or_default();
                facts.calls.extend(constructor_call(
                    init,
                    target,
                    args,
                    src,
                    cur_type,
                    Some(sym_idx),
                ));
                walk(init, src, cur_type, Some(sym_idx), &sym_bounds, facts);
            }
            if let Some(b) = body {
                walk(b, src, cur_type, Some(sym_idx), &sym_bounds, facts);
            }
            return;
        }
        // Top-level statements (`Program.cs`) share one symbol so their locals and lambda
        // parameters resolve like a method body's.
        "global_statement" if cur_sym.is_none() => {
            let sym_idx = match facts.symbols.iter().position(|s| s.name == "<top-level>") {
                Some(i) => i,
                None => {
                    facts.symbols.push(SymbolDef {
                        name: "<top-level>".to_string(),
                        kind: SymbolKind::Function,
                        signature: "top-level statements".to_string(),
                        span: node_span(node.parent().unwrap_or(node)),
                        ..Default::default()
                    });
                    facts.symbols.len() - 1
                }
            };
            walk(node, src, cur_type, Some(sym_idx), type_bounds, facts);
            return;
        }
        "lambda_expression" | "anonymous_method_expression" => {
            if let Some(sym_idx) = cur_sym
                && let Some(params_node) = node.child_by_field_name("parameters")
            {
                let params = extract_params(params_node, src, type_bounds);
                bind_typed_params(node, params, &mut facts.symbols[sym_idx].locals);
            }
            // `Func<A, int> f = x => x.Cnt()`, `return x => ..` of a method returning one: an
            // untyped parameter has the type of the delegate's parameter in its place (§10.7.1),
            // where the code writes the delegate type. `Func`/`Action` are read here, so a
            // bounded `T` becomes its bound as a written parameter type does; a delegate this
            // file declares is read by the resolver.
            if let Some(sym_idx) = cur_sym
                && node.kind() == "lambda_expression"
                && let Some(t) = target_type(node, src)
            {
                let fn_type = node_text(t, src).trim().to_string();
                let (scope_span, decl_byte) = (node_span(node), node.start_byte());
                let known = cs_delegate_sig(&fn_type).map(|(ps, _)| ps);
                for (index, name) in lambda_param_names(node, src).into_iter().enumerate() {
                    let source = match &known {
                        Some(ps) => match ps.get(index) {
                            Some(p) => {
                                TypeSource::Explicit(resolve_bounded_type_ref(p, type_bounds))
                            }
                            None => continue,
                        },
                        None => TypeSource::FnParam {
                            fn_type: fn_type.clone(),
                            index,
                        },
                    };
                    facts.symbols[sym_idx].locals.push(LocalBinding {
                        name,
                        decl_byte,
                        scope_span,
                        source,
                    });
                }
            }
        }
        // §12.20.3: the clauses are calls of `Where`, `Select`, .. on the source; the children
        // are still walked below.
        "query_expression" => query_sites(node, src, cur_type, cur_sym, facts),
        // `from x in repo.Query() ... select x.Total()`: `x` is an element, in the whole query.
        "from_clause" => {
            let ty = node.child_by_field_name("type");
            let source = match ty {
                Some(t) => Some(TypeSource::Explicit(resolve_bounded_type_ref(
                    node_text(t, src),
                    type_bounds,
                ))),
                None => named(node)
                    .last()
                    .and_then(|e| parse_receiver(*e, src))
                    .map(TypeSource::ElementOf),
            };
            if let (Some(sym_idx), Some(name), Some(source)) =
                (cur_sym, node.child_by_field_name("name"), source)
            {
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(name, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: node_span(node.parent().unwrap_or(node)),
                    source,
                });
            }
        }
        // `foreach (Storage s in xs)`, `foreach (var s in xs)`, `o is Storage m`, `catch (E e)`,
        // `Order { Paid: true } o`, `Make(out Storage s)` (`out var s` is typed in
        // `extract_invocation`).
        "foreach_statement"
        | "declaration_pattern"
        | "recursive_pattern"
        | "catch_declaration"
        | "declaration_expression" => {
            let (name, ty) = if node.kind() == "foreach_statement" {
                (
                    node.child_by_field_name("left"),
                    node.child_by_field_name("type"),
                )
            } else {
                (
                    node.child_by_field_name("name"),
                    node.child_by_field_name("type"),
                )
            };
            let source = match ty {
                // `Skip(size * i)` can parse as a pointer declaration `size* i`: no binding.
                Some(t) if t.kind() == "pointer_type" => None,
                Some(t) if t.kind() != "implicit_type" && node_text(t, src) != "var" => Some(
                    TypeSource::Explicit(resolve_bounded_type_ref(node_text(t, src), type_bounds)),
                ),
                // `e is var v`, `e is { X: var v }`: see `var_pattern_source`.
                _ if node.kind() == "declaration_pattern" => var_pattern_source(node, src),
                _ => node
                    .child_by_field_name("right")
                    .and_then(|r| parse_receiver(r, src))
                    .map(TypeSource::ElementOf),
            };
            if let (Some(sym_idx), Some(name), Some(source)) = (cur_sym, name, source)
                && name.kind() == "identifier"
            {
                let scope_span = if node.kind() == "foreach_statement" {
                    node_span(node)
                } else {
                    expr_var_scope(node)
                };
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(name, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span,
                    source,
                });
            } else if let (Some(sym_idx), Some(pattern), Some(right)) = (
                cur_sym,
                node.child_by_field_name("left")
                    .filter(|l| l.kind() == "tuple_pattern"),
                node.child_by_field_name("right")
                    .and_then(|r| parse_receiver(r, src)),
            ) && let [key, value] = named(pattern)[..]
            {
                // `foreach (var (k, v) in dict)`: the pair's `Key` and `Value`, read through a
                // binding named by the pattern text, which no identifier can name.
                let pair = node_text(pattern, src).to_string();
                let scope_span = node_span(node);
                let locals = &mut facts.symbols[sym_idx].locals;
                locals.push(LocalBinding {
                    name: pair.clone(),
                    decl_byte: node.start_byte(),
                    scope_span,
                    source: TypeSource::ElementOf(right),
                });
                for (n, field) in [(key, "Key"), (value, "Value")] {
                    if n.kind() == "identifier" {
                        // Declared after the pair, which their type is read from.
                        locals.push(LocalBinding {
                            name: node_text(n, src).to_string(),
                            decl_byte: n.start_byte(),
                            scope_span,
                            source: TypeSource::FieldAccess {
                                receiver: ReceiverExpr::Ident(pair.clone()),
                                field: field.to_string(),
                            },
                        });
                    }
                }
            }
        }
        // `let nx = c.Next()`: a range variable typed by its initializer, in the whole query.
        "let_clause" => {
            if let (Some(sym_idx), [name, value]) = (cur_sym, &named(node)[..])
                && name.kind() == "identifier"
                && let Some(source) = infer_expr_source(*value, src)
            {
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(*name, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: node_span(node.parent().unwrap_or(node)),
                    source,
                });
            }
        }
        "local_declaration_statement" | "using_statement" | "for_statement" => {
            if let Some(sym_idx) = cur_sym {
                extract_local(node, src, sym_idx, type_bounds, facts);
            }
        }
        "invocation_expression" => {
            // `nameof(C.M)` runs nothing (§12.8.23): no call, only its operand as a method ref
            // that `match_method_refs` lists weakly. shortcut: a method the repo itself names
            // `nameof` is not seen as a call; drop this when one shows up.
            if node
                .child_by_field_name("function")
                .is_none_or(|f| node_text(f, src) != "nameof")
            {
                extract_invocation(node, src, cur_type, cur_sym, facts);
            }
        }
        // `obj[i]`, `obj?[i]`: a call of the receiver type's indexer, queried as `Owner.this`.
        // shortcut: receivers resolve through collections (`IList<Grid> gs; gs[0]` reads as
        // `Grid.this`), upgrade if repo element types with indexers show up as false positives.
        "element_access_expression" | "conditional_access_expression" => {
            if let Some((target, subscript)) = element_parts(node)
                && let Some(receiver) = parse_receiver(target, src)
            {
                facts.calls.push(CallSite {
                    callee_name: "this".to_string(),
                    receiver: Some(receiver),
                    args: subscript.map(|a| parse_args(a, src)).unwrap_or_default(),
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line: node.start_position().row + 1,
                    byte_offset: node.start_byte(),
                    ..Default::default()
                });
            }
        }
        // Method groups: `list.ForEach(s.Save)`, `btn.Click += OnClick`, `Func<int> f = s.Get`.
        "argument" => {
            if let Some(v) = named(node).last() {
                value_ref(*v, src, cur_type, cur_sym, facts);
            }
        }
        "assignment_expression" => {
            if let Some(v) = node.child_by_field_name("right") {
                value_ref(v, src, cur_type, cur_sym, facts);
            }
        }
        "variable_declarator" => {
            if let Some(v) = named(node)
                .last()
                .filter(|v| v.kind() != "identifier" || named(node).len() > 1)
            {
                value_ref(*v, src, cur_type, cur_sym, facts);
            }
            // `C2 a = pt;`: an implicit conversion of the initializer to the declared type.
            if cur_sym.is_some()
                && let Some(decl) = node.parent().filter(|p| p.kind() == "variable_declaration")
                && let Some(ty) = decl.child_by_field_name("type")
                && let Some(init) = declarator_init(node)
            {
                let ty = (ty.kind() != "implicit_type").then(|| written_type(ty, src));
                conversion_sites(init, ty, &["op_Implicit"], src, cur_type, cur_sym, facts);
            }
        }
        // `(C1)pt`: an explicit conversion, which may also run an implicit operator (§10.5.3).
        "cast_expression" => {
            if let (Some(ty), Some(value)) = (
                node.child_by_field_name("type"),
                node.child_by_field_name("value"),
            ) {
                let ty = Some(written_type(ty, src));
                let names = ["op_Explicit", "op_Implicit"];
                conversion_sites(value, ty, &names, src, cur_type, cur_sym, facts);
            }
        }
        // `return pt;`, `=> pt`: an implicit conversion to the declared return type.
        // shortcut: assignments, arguments and `foreach` variables are not conversion sites.
        "return_statement" | "arrow_expression_clause" => {
            if let Some(value) = named(node).last().copied()
                && let Some(sym_idx) = cur_sym
                && returns_of_symbol(node)
            {
                let sym = &facts.symbols[sym_idx];
                let ty = sym.return_type.as_ref().map(|t| {
                    let raw = t.raw.trim();
                    let task = ["Task<", "ValueTask<"]
                        .iter()
                        .find_map(|p| raw.strip_prefix(p).and_then(|r| r.strip_suffix('>')));
                    match task {
                        Some(inner) if sym.signature.contains("async ") => inner.to_string(),
                        _ => raw.to_string(),
                    }
                });
                conversion_sites(value, ty, &["op_Implicit"], src, cur_type, cur_sym, facts);
            }
        }
        "object_creation_expression" | "implicit_object_creation_expression" => {
            let args = named(node)
                .into_iter()
                .find(|c| c.kind() == "argument_list")
                .map(|a| parse_args(a, src))
                .unwrap_or_default();
            let ty = node
                .child_by_field_name("type")
                .or_else(|| target_type(node, src));
            facts
                .calls
                .extend(constructor_call(node, ty, args, src, cur_type, cur_sym));
        }
        // `a + b`, `-a`, `a++`: a call of the user operator of an operand's type (§12.4.4).
        // shortcut: `+=` (event, or C# 14 `op_AdditionAssignment`) and `&&`/`||` give no site.
        "binary_expression" | "prefix_unary_expression" | "postfix_unary_expression" => {
            if let Some((name, token, operands)) = operator_use(node) {
                let args: Vec<ArgExpr> = operands.iter().map(|o| parse_arg(*o, src)).collect();
                for operand in operands {
                    let operand = unwrap_await_and_parens(operand);
                    if parse_literal(operand).is_some()
                        || literal_suffix_type(operand, src).is_some()
                    {
                        continue;
                    }
                    if let Some(receiver) = parse_receiver(operand, src) {
                        facts.calls.push(CallSite {
                            callee_name: name.to_string(),
                            receiver: Some(receiver),
                            args: args.clone(),
                            enclosing_symbol: cur_sym,
                            enclosing_type: cur_type.map(str::to_string),
                            line: token.start_position().row + 1,
                            byte_offset: token.start_byte(),
                            ..Default::default()
                        });
                    }
                }
            }
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, type_bounds, facts);
    }
}

fn extract_using(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let alias = node
        .child_by_field_name("name")
        .map(|n| node_text(n, src).to_string());
    let mut target = None;
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if matches!(child.kind(), "qualified_name" | "identifier")
            && node.child_by_field_name("name").map(|n| n.id()) != Some(child.id())
        {
            target = Some(node_text(child, src).to_string());
        }
    }
    let mut c = node.walk();
    let is_static = node.children(&mut c).any(|k| k.kind() == "static");
    if let Some(path) = target {
        let orig = path.rsplit('.').next().unwrap_or(&path).to_string();
        // `using static Ns.Helpers;`: the class whose static members are called bare.
        let (local, module_path) = match alias {
            Some(local) => (local, path),
            None if is_static => (orig.clone(), format!("{STATIC_USING}{path}")),
            None => return facts.generics.cs_usings.push(path),
        };
        facts.imports.push(Import {
            local_name: local,
            original_name: orig,
            module_path,
        });
    }
}

/// Module path prefix of a `using static` import.
pub const STATIC_USING: &str = "static ";

/// The type node of one `base_list` entry: `Person(Name)` (a record's base with its
/// constructor arguments) is `Person`; a class's argument list is no entry.
fn base_type_node(child: Node<'_>) -> Option<Node<'_>> {
    match child.kind() {
        "argument_list" => None,
        "primary_constructor_base_type" => child.child_by_field_name("type"),
        _ => Some(child),
    }
}

fn collect_base_list(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor).filter_map(base_type_node) {
        let norm = normalize_type_name(node_text(child, src));
        if !norm.is_empty() && !out.contains(&norm) {
            out.push(norm);
        }
    }
}

/// `class UserService : BaseService<User>`: supertypes with their type arguments, so members of
/// `BaseService<T>` typed `T` read as `User` (see `FileFacts::generics`).
fn record_generic_supers(node: Node<'_>, src: &[u8], type_name: &str, facts: &mut FileFacts) {
    for child in named(node) {
        let Some(ty) = base_type_node(child) else {
            continue;
        };
        let text = node_text(ty, src).trim();
        let args = text
            .find('<')
            .zip(text.rfind('>'))
            .and_then(|(a, b)| text.get(a + 1..b))
            .map(|inner| {
                split_top_level(inner, ',')
                    .into_iter()
                    .map(|a| a.trim().to_string())
                    .collect()
            })
            .unwrap_or_default();
        let entry = (type_name.to_string(), normalize_type_name(text), args);
        if !entry.1.is_empty() && !facts.generics.supers.contains(&entry) {
            facts.generics.supers.push(entry);
        }
    }
}

fn extract_field_decl(
    node: Node<'_>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
    fields: &mut Vec<FieldDef>,
) {
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "variable_declaration" {
            continue;
        }
        let type_ref = child
            .child_by_field_name("type")
            .map(|t| resolve_bounded_type_ref(node_text(t, src), type_bounds));
        let mut vcur = child.walk();
        for sub in child.named_children(&mut vcur) {
            if sub.kind() == "variable_declarator"
                && let Some(name_node) = sub.child_by_field_name("name")
            {
                fields.push(FieldDef {
                    init: None,
                    name: node_text(name_node, src).to_string(),
                    type_ref: type_ref.clone(),
                    span: node_span(sub),
                });
            }
        }
    }
}

fn extract_params(
    params: Node<'_>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = params.walk();
    for child in params.children(&mut cursor) {
        // `params T[] rest` is no `parameter` node: its type and name follow the keyword inline.
        let (name, type_node, is_variadic, is_optional, mode) = match child.kind() {
            "parameter" => {
                let mut c = child.walk();
                let is_optional = child.children(&mut c).any(|k| k.kind() == "=");
                let mut c = child.walk();
                let words: Vec<&str> = child
                    .children(&mut c)
                    .flat_map(|k| node_text(k, src).split_whitespace())
                    .collect();
                let has = |w: &str| words.contains(&w);
                // §15.6.2: `ref`/`out` must be written at the call. `in`, `ref readonly` and the
                // receiver of `this ref` also take a plain argument.
                let mode = if has("in")
                    || ((has("ref") || has("out")) && (has("this") || has("readonly")))
                {
                    "in"
                } else if has("ref") {
                    "ref"
                } else if has("out") {
                    "out"
                } else {
                    ""
                };
                (
                    child.child_by_field_name("name"),
                    child.child_by_field_name("type"),
                    false,
                    is_optional,
                    mode,
                )
            }
            "params" => {
                let ty = child.next_named_sibling();
                (ty.and_then(|t| t.next_named_sibling()), ty, true, false, "")
            }
            _ => continue,
        };
        out.push(ParamDef {
            mode,
            name: name
                .map(|n| node_text(n, src).to_string())
                .unwrap_or_default(),
            type_ref: type_node.map(|t| resolve_bounded_type_ref(node_text(t, src), type_bounds)),
            is_variadic,
            is_optional,
        });
    }
    out
}

fn extract_local(
    node: Node<'_>,
    src: &[u8],
    sym_idx: usize,
    type_bounds: &HashMap<String, String>,
    facts: &mut FileFacts,
) {
    // A `for` initializer lives in the statement only (§13.9.4).
    let scope_span = if node.kind() == "for_statement" {
        node_span(node)
    } else {
        find_enclosing_scope(node)
    };
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "variable_declaration" {
            continue;
        }
        let type_node = child.child_by_field_name("type").map(referent);
        let is_var =
            type_node.is_some_and(|t| t.kind() == "implicit_type" || node_text(t, src) == "var");
        let explicit_type = type_node
            .filter(|_| !is_var)
            .map(|t| resolve_bounded_type_ref(node_text(t, src), type_bounds));

        let mut vcur = child.walk();
        for sub in child.named_children(&mut vcur) {
            if sub.kind() != "variable_declarator" {
                continue;
            }
            let Some(name_node) = sub.child_by_field_name("name") else {
                // `var (a, b) = e;` (§12.7): the declarator holds a pattern, not a name.
                if is_var
                    && let [pattern, value] = named(sub)[..]
                    && pattern.kind() == "tuple_pattern"
                {
                    let locals = deconstructed(pattern, value, sub.start_byte(), scope_span, src);
                    facts.symbols[sym_idx].locals.extend(locals);
                }
                continue;
            };
            let name = node_text(name_node, src).to_string();
            let source = if let Some(tr) = &explicit_type {
                TypeSource::Explicit(tr.clone())
            } else if let Some(init) = declarator_init(sub) {
                match infer_expr_source(init, src) {
                    Some(s) => s,
                    None => continue,
                }
            } else {
                continue;
            };
            let invoked = explicit_type.as_ref().and_then(|tr| {
                invoked_local(&name, &tr.raw, sub.start_byte(), scope_span, type_bounds)
            });
            facts.symbols[sym_idx].locals.push(LocalBinding {
                name,
                decl_byte: sub.start_byte(),
                scope_span,
                source,
            });
            facts.symbols[sym_idx].locals.extend(invoked);
            let made = explicit_type.as_ref().and_then(|ty| {
                let new = declarator_init(sub)
                    .filter(|i| i.kind() == "object_creation_expression")?
                    .child_by_field_name("type")
                    .filter(|t| t.kind() == "identifier")?;
                Some(node_text(new, src)).filter(|new| *new != ty.raw)
            });
            if let Some(made) = made {
                (facts.generics.cs_only_new).push((sub.start_byte(), made.to_string()));
            }
        }
    }
}

/// The types named where no field, parameter, local or call records them: a type argument
/// (`AddScoped<IStore, Store>()`), `typeof(T)`, a pattern, `T.Max`.
fn collect_type_uses(root: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let bodies: HashMap<usize, usize> = (facts.symbols.iter().enumerate())
        .map(|(i, s)| (s.span.start_byte, i))
        .collect();
    // With each node whether it stands right in a call: `Node::parent` walks from the root.
    let mut todo: Vec<(Node<'_>, bool, Option<&str>, Option<usize>)> =
        vec![(root, false, None, None)];
    while let Some((node, in_call, mut cur_type, mut cur_sym)) = todo.pop() {
        let field = |f: &str| node.child_by_field_name(f).into_iter().collect::<Vec<_>>();
        let (types, reason) = match node.kind() {
            "using_directive" => continue,
            "class_declaration"
            | "interface_declaration"
            | "struct_declaration"
            | "record_declaration" => {
                (cur_type, cur_sym) = (field("name").first().map(|n| node_text(*n, src)), None);
                (Vec::new(), "")
            }
            k if k.ends_with("_declaration") || k == "local_function_statement" => {
                cur_sym = bodies.get(&node.start_byte()).copied().or(cur_sym);
                (Vec::new(), "")
            }
            "type_argument_list" => (named(node), "type argument"),
            "typeof_expression" => (field("type"), "typeof"),
            "default_expression" => (field("type"), "default"),
            "cast_expression" => (field("type"), "cast"),
            "as_expression" => (field("right"), "as"),
            "is_expression" => (field("right"), "pattern"),
            "declaration_pattern" | "recursive_pattern" | "type_pattern" => {
                (field("type"), "pattern")
            }
            // `o is T`, `case T:`: a type or a constant.
            "constant_pattern" => (named(node), "is"),
            "catch_declaration" => (field("type"), "catch"),
            "tuple_element" => (field("type"), "tuple"),
            "array_creation_expression" => (field("type"), "array"),
            "type_parameter_constraint" => (field("type"), "constraint"),
            "explicit_interface_specifier" => (named(node), "explicit implementation"),
            // (`T.Make()` is a call, recorded with its receiver.)
            "member_access_expression" if !in_call => (field("expression"), "static"),
            "invocation_expression"
                if (field("function").first()).is_some_and(|f| node_text(*f, src) == "nameof") =>
            {
                let args = field("arguments").into_iter().flat_map(named);
                (args.flat_map(named).collect(), "nameof")
            }
            _ => (Vec::new(), ""),
        };
        for t in types {
            // Of an expression only a name, and no local's or parameter's: a type begins with a
            // capital by convention.
            let name = node_text(t, src);
            let is_value = || {
                let sym = cur_sym.and_then(|i| facts.symbols.get(i));
                sym.is_some_and(|s| {
                    s.params.iter().any(|p| p.name == name)
                        || (s.locals.iter()).any(|l| {
                            let scope = l.scope_span.start_byte..=l.scope_span.end_byte;
                            l.name == name && scope.contains(&t.start_byte())
                        })
                })
            };
            let named_like_type = matches!(t.kind(), "identifier" | "generic_name")
                && name.starts_with(char::is_uppercase)
                && !is_value();
            if named_like_type || !matches!(reason, "static" | "nameof" | "is") {
                push_type_use(facts, t, src, cur_sym, cur_type, reason);
            }
        }
        let call = node.kind() == "invocation_expression";
        todo.extend((named(node).into_iter().rev()).map(|c| (c, call, cur_type, cur_sym)));
    }
}

/// Keeps in `cs_only_new` the locals nothing in their scope may write after the declaration.
fn keep_only_new(root: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let mut kept = std::mem::take(&mut facts.generics.cs_only_new);
    if kept.is_empty() {
        return;
    }
    let mut writes = HashMap::new();
    maybe_writes(root, src, &mut writes);
    let locals: HashMap<usize, &LocalBinding> = (facts.symbols.iter().flat_map(|s| &s.locals))
        .filter(|l| !l.name.ends_with("()"))
        .map(|l| (l.decl_byte, l))
        .collect();
    let renamed = |t: &str| {
        facts.imports.iter().any(|i| i.local_name == t)
            || (facts.generics.params.iter()).any(|(_, ps)| ps.iter().any(|p| p == t))
            || (facts.symbols.iter()).any(|s| s.decl.type_params.iter().any(|(p, _)| p == t))
    };
    kept.retain(|(at, made)| {
        locals.get(at).is_some_and(|l| {
            let span = l.scope_span.start_byte..l.scope_span.end_byte;
            let at = writes.get(l.name.trim_start_matches('@'));
            !at.is_some_and(|at| at.iter().any(|b| span.contains(b))) && !renamed(made)
        })
    });
    facts.generics.cs_only_new = kept;
}

/// The bytes of each identifier under `node` that is not surely a read: a receiver, an argument
/// passed by value or the value of a declaration are.
fn maybe_writes<'a>(node: Node<'_>, src: &'a [u8], out: &mut HashMap<&'a str, Vec<usize>>) {
    if node.kind() != "identifier" {
        for c in named(node) {
            maybe_writes(c, src, out);
        }
        return;
    }
    let read = node.parent().is_some_and(|p| match p.kind() {
        "member_access_expression" | "conditional_access_expression" | "variable_declarator" => {
            true
        }
        // (`ref x` and `out x` have the keyword as a child.)
        "argument" => {
            p.child_count() == 1 && p.parent().is_some_and(|l| l.kind() == "argument_list")
        }
        _ => false,
    });
    if !read {
        let name = node_text(node, src).trim_start_matches('@');
        out.entry(name).or_default().push(node.start_byte());
    }
}

fn declarator_init(decl: Node<'_>) -> Option<Node<'_>> {
    let name_id = decl.child_by_field_name("name").map(|n| n.id());
    let mut cursor = decl.walk();
    decl.named_children(&mut cursor)
        .find(|c| Some(c.id()) != name_id)
}

/// §12.7: the variables `var (a, b) = value` declares. A tuple literal gives each its element;
/// any other value is read as `value.Deconstruct(out var a, out var b)`, the form the resolver
/// types an `out var` from (a tuple type and a positional record answer there too).
// shortcut: a nested pattern declares nothing; `(var a, var b) = e` and a `foreach` over tuples
// are not read (the `foreach` arm reads a pair's `Key`/`Value`). Add them when a miss shows up.
fn deconstructed(
    pattern: Node<'_>,
    value: Node<'_>,
    decl_byte: usize,
    scope_span: Span,
    src: &[u8],
) -> Vec<LocalBinding> {
    let mut value = unwrap_await_and_parens(value);
    // `await F().ConfigureAwait(false)`: the awaited task is `F()`.
    if value.kind() == "invocation_expression"
        && let Some((name, Some(task))) =
            value.child_by_field_name("function").and_then(member_parts)
        && node_text(name, src) == "ConfigureAwait"
    {
        value = unwrap_await_and_parens(task);
    }
    let targets = named(pattern);
    let elements = (value.kind() == "tuple_expression").then(|| named(value));
    let receiver = match elements {
        Some(_) => None,
        None => parse_receiver(value, src),
    };
    targets
        .iter()
        .enumerate()
        // A discard and a nested pattern keep their place and declare nothing.
        .filter(|(_, t)| t.kind() == "identifier" && node_text(**t, src) != "_")
        .filter_map(|(i, t)| {
            let source = match &elements {
                // An `argument`: its expression is its last child (`name: e`).
                Some(es) => infer_expr_source(*named(*es.get(i)?).last()?, src)?,
                None => TypeSource::CallbackParam {
                    receiver: Some(receiver.clone()?),
                    method: "Deconstruct".to_string(),
                    arg_count: targets.len(),
                    arg_index: i,
                    param_index: None,
                },
            };
            Some(LocalBinding {
                name: node_text(*t, src).to_string(),
                decl_byte,
                scope_span,
                source,
            })
        })
        .collect()
}

/// What the variable of a `var` pattern `node` is: the matched value (`e is var v`, §11.2.4) or
/// a member of it (`e is { X: var v }`, `e is T { X: var v }`, §11.2.6).
// shortcut: only directly under an `is`; a nested or positional subpattern, an extended name
// (`{ A.B: var v }`) and a `switch` arm give no type.
fn var_pattern_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let parent = node.parent()?;
    if parent.kind() == "is_pattern_expression" {
        return infer_expr_source(parent.child_by_field_name("expression")?, src);
    }
    // `X: var v`: a `subpattern` of a property clause; its name comes first.
    let [name, _] = named(parent)[..] else {
        return None;
    };
    let clause = parent.parent()?;
    let rec = clause.parent()?;
    let is = rec.parent()?;
    if parent.kind() != "subpattern"
        || name.kind() != "identifier"
        || clause.kind() != "property_pattern_clause"
        || rec.kind() != "recursive_pattern"
        || is.kind() != "is_pattern_expression"
    {
        return None;
    }
    let receiver = match rec.child_by_field_name("type") {
        Some(t) => ReceiverExpr::Cast(normalize_type_name(node_text(t, src))),
        None => parse_receiver(is.child_by_field_name("expression")?, src)?,
    };
    Some(TypeSource::FieldAccess {
        receiver,
        field: node_text(name, src).to_string(),
    })
}

/// `out var x` / `o is Foo x` in an `if` condition outlive the `if`:
/// `if (!TryGet(out var x)) return; x.Use();`.
fn expr_var_scope(node: Node<'_>) -> Span {
    let scope = find_enclosing_scope(node);
    std::iter::successors(node.parent(), |p| p.parent())
        .find(|p| p.kind() == "if_statement" && node_span(*p) == scope)
        .map_or(scope, find_enclosing_scope)
}

fn value_ref(
    v: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let site = match v.kind() {
        "member_access_expression" => member_parts(v).map(|(name, expr)| {
            let receiver = expr.and_then(|o| parse_receiver(o, src));
            method_ref(v, name, receiver, src, cur_type, cur_sym)
        }),
        "identifier" => Some(method_ref(
            v,
            v,
            cur_type.map(|_| ReceiverExpr::This),
            src,
            cur_type,
            cur_sym,
        )),
        _ => None,
    };
    // §10.8: the delegate type the group is converted to; `match_method_refs` reads it.
    if let Some(mut site) = site {
        (site.args).extend(group_target(v, src).map(ArgExpr::Constructed));
        facts.method_refs.push(site);
    }
}

/// The delegate type a method group is converted to, where the code writes it:
/// `Func<int, C1> f = h.Make` (the declared type), `new Maker(h.Make)` (the created type).
// shortcut: an argument of a call and an assignment (`x.Evt += h.Make`) need the callee's
// parameter or the left side's type; the resolver lists those as probable under a signature.
fn group_target(v: Node<'_>, src: &[u8]) -> Option<String> {
    let p = v.parent()?;
    let ty = match p.kind() {
        "variable_declarator" => p.parent()?.child_by_field_name("type")?,
        "argument" => {
            let list = p.parent()?;
            let made = list.parent().filter(|n| {
                n.kind() == "object_creation_expression" && list.named_child_count() == 1
            })?;
            made.child_by_field_name("type")?
        }
        _ => return None,
    };
    let text = node_text(ty, src).trim();
    (text != "var").then(|| text.to_string())
}

/// `Func<int, C1> f` invoked as `f(1)` gives a `C1` (§12.8.10.4): the binding `f()` that
/// `resolve_call_return_type` looks up for a bare call, as TS records a local arrow function.
// shortcut: a `Func` local or parameter only; a field, a property and a delegate type the repo
// declares are not followed (the call's result stays untyped). Follow them in
// `resolve_call_return_type` when misses show up.
fn invoked_local(
    name: &str,
    ty: &str,
    decl_byte: usize,
    scope_span: Span,
    bounds: &HashMap<String, String>,
) -> Option<LocalBinding> {
    let (_, ret) = cs_delegate_sig(ty)?;
    Some(LocalBinding {
        name: format!("{name}()"),
        decl_byte,
        scope_span,
        source: TypeSource::Explicit(resolve_bounded_type_ref(ret?, bounds)),
    })
}

fn extract_invocation(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let Some(func) = node.child_by_field_name("function") else {
        return;
    };
    let func = unwrap_parens(func);
    let (callee_name, receiver, line) = match member_parts(func) {
        Some((name_node, expr)) => (
            node_text(name_node, src).to_string(),
            expr.and_then(|o| parse_receiver(o, src)),
            name_node.start_position().row + 1,
        ),
        None if matches!(func.kind(), "identifier" | "generic_name") => (
            node_text(plain_name(func), src).to_string(),
            cur_type.map(|_| ReceiverExpr::This),
            func.start_position().row + 1,
        ),
        None => return,
    };
    // Untyped lambda parameters: collection elements (`xs.Where(s => ...)`), else typed from the
    // callee's delegate parameter (`services.AddLib(cfg => ...)`).
    if let (Some(sym_idx), Some(r), Some(args)) =
        (cur_sym, &receiver, node.child_by_field_name("arguments"))
    {
        let args = named(args);
        for (arg_index, lambda) in args.iter().enumerate().filter_map(|(i, a)| {
            a.named_child(0)
                .filter(|l| l.kind() == "lambda_expression")
                .map(|l| (i, l))
        }) {
            let params = lambda_param_names(lambda, src);
            let mut locals = Vec::new();
            // `services.Configure<MailOptions>(o => ..)`: the options type the lambda fills in.
            let options = func
                .child_by_field_name("name")
                .filter(|n| n.kind() == "generic_name")
                .and_then(|n| {
                    named(n)
                        .into_iter()
                        .find(|c| c.kind() == "type_argument_list")
                })
                .map(named)
                .filter(|_| {
                    matches!(
                        callee_name.as_str(),
                        "Configure" | "PostConfigure" | "ConfigureAll"
                    )
                });
            if locals.is_empty()
                && let Some([ty]) = options.as_deref()
                && let [p] = params.as_slice()
            {
                locals.push(LocalBinding {
                    name: p.clone(),
                    decl_byte: lambda.start_byte(),
                    scope_span: node_span(lambda),
                    source: TypeSource::Explicit(TypeRef::from_raw(node_text(*ty, src))),
                });
            }
            if locals.is_empty() {
                locals = callback_param_locals(
                    Some(r),
                    &callee_name,
                    args.len(),
                    arg_index,
                    lambda,
                    &params,
                );
            }
            facts.symbols[sym_idx].locals.extend(locals);
        }
        // `Make(out var f)`: `f` has the type of the callee's `out` parameter.
        for (arg_index, decl) in args.iter().enumerate().filter_map(|(i, a)| {
            a.named_child(0)
                .filter(|d| d.kind() == "declaration_expression")
                .map(|d| (i, d))
        }) {
            if let (Some(ty), Some(name)) = (
                decl.child_by_field_name("type"),
                decl.child_by_field_name("name"),
            ) && (ty.kind() == "implicit_type" || node_text(ty, src) == "var")
            {
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(name, src).to_string(),
                    decl_byte: decl.start_byte(),
                    scope_span: expr_var_scope(decl),
                    source: TypeSource::CallbackParam {
                        receiver: Some(r.clone()),
                        method: callee_name.clone(),
                        arg_count: args.len(),
                        arg_index,
                        param_index: None,
                    },
                });
            }
        }
    }

    let args = node
        .child_by_field_name("arguments")
        .map(|a| parse_args(a, src))
        .unwrap_or_default();

    facts.calls.push(CallSite {
        type_args: written_type_args(func, src),
        ref_args: node
            .child_by_field_name("arguments")
            .map_or(0, ref_arg_mask),
        callee_name,
        receiver,
        args,
        enclosing_symbol: cur_sym,
        enclosing_type: cur_type.map(str::to_string),
        line,
        byte_offset: node.start_byte(),
    });
}

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_await_and_parens(node);
    match node.kind() {
        "object_creation_expression" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Constructed(node_text(t, src).trim().to_string())),
        "invocation_expression" => {
            if let Some(lookup @ ReceiverExpr::Lookup { .. }) = parse_receiver(node, src) {
                return Some(TypeSource::Receiver(lookup));
            }
            let func = unwrap_parens(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match member_parts(func) {
                Some((name, expr)) => Some(TypeSource::CallReturn {
                    receiver: expr.and_then(|e| parse_receiver(e, src)),
                    method: node_text(name, src).to_string(),
                    arg_count,
                }),
                None if func.kind() == "identifier" => Some(TypeSource::CallReturn {
                    receiver: None,
                    method: node_text(func, src).to_string(),
                    arg_count,
                }),
                None => None,
            }
        }
        // `var u = m["k"]`, `var u = m?["k"]`: the element, as the receiver form reads it.
        "element_access_expression" | "conditional_access_expression"
            if element_parts(node).is_some() =>
        {
            parse_receiver(node, src).map(TypeSource::Receiver)
        }
        "member_access_expression" | "conditional_access_expression" => {
            let (name, expr) = member_parts(node)?;
            Some(TypeSource::FieldAccess {
                receiver: parse_receiver(expr?, src)?,
                field: node_text(name, src).to_string(),
            })
        }
        "identifier" => Some(TypeSource::Alias(node_text(node, src).to_string())),
        "cast_expression" | "as_expression" => {
            cast_type(node).map(|t| TypeSource::Explicit(TypeRef::from_raw(node_text(t, src))))
        }
        // `new C1[2, 3]`, `new C1[] { a }`: an array of the written element type.
        "array_creation_expression" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Constructed(array_type_text(t, src))),
        "implicit_array_creation_expression" => {
            implicit_array_type(node, src).map(TypeSource::Constructed)
        }
        // `var x = c ? a : b`, `a ?? b`, `e with {..}`, `e switch {..}`: see `either_operands`
        // and `switch_value`.
        "conditional_expression" | "with_expression" | "switch_expression" => {
            parse_receiver(node, src).map(TypeSource::Receiver)
        }
        "binary_expression" if coalesce(node) => {
            parse_receiver(node, src).map(TypeSource::Receiver)
        }
        // `var sum = a + b`, `-a`, `a++`: the return type of the operator.
        // shortcut: the type comes from the left operand's operator only (`1 + n` stays untyped).
        "binary_expression" | "prefix_unary_expression" | "postfix_unary_expression" => {
            let (method, _, operands) = operator_use(node)?;
            Some(TypeSource::CallReturn {
                receiver: parse_receiver(operands[0], src),
                method: method.to_string(),
                arg_count: operands.len(),
            })
        }
        // `(First: new C1(), Second: x)`: a tuple, written as its type (§8.3.11).
        // shortcut: an element is typed only where its expression writes the type (`new T()`,
        // a cast); any other is `var`, which the resolver reads as unknown, and a name inferred
        // from the expression (`(a.X, b)`) is not read. Type the elements lazily on a real miss.
        "tuple_expression" => {
            let elems: Vec<String> = named(node)
                .into_iter()
                .map(|arg| {
                    let ty = named(arg)
                        .last()
                        .map_or_else(|| "var".to_string(), |e| written_elem_type(*e, src));
                    match arg.child_by_field_name("name") {
                        Some(n) => format!("{ty} {}", node_text(n, src)),
                        None => ty,
                    }
                })
                .collect();
            Some(TypeSource::Constructed(format!("({})", elems.join(", "))))
        }
        // `new { Who = new C1(), What = c.X }` (§12.8.17.7).
        // shortcut: spelled as a tuple, so `.Item1` and tuple conversions also apply to it; give
        // it its own spelling when an overload or `ItemN` read shows up.
        "anonymous_object_creation_expression" => {
            let mut cursor = node.walk();
            let mut members = Vec::new();
            for group in node
                .children(&mut cursor)
                .collect::<Vec<_>>()
                .split(|c| c.kind() == ",")
            {
                let parts: Vec<Node<'_>> = group.iter().copied().filter(|c| c.is_named()).collect();
                let (name, value) = match parts[..] {
                    [n, v] if n.kind() == "identifier" => (node_text(n, src), v),
                    [v] if v.kind() == "identifier" => (node_text(v, src), v),
                    [v] if v.kind() == "member_access_expression" => {
                        (node_text(v.child_by_field_name("name")?, src), v)
                    }
                    _ => continue,
                };
                members.push(format!("{} {name}", written_elem_type(value, src)));
            }
            // `cs_tuple_elems` needs two elements; `(C1 Only)` reads as a parenthesised type.
            (members.len() >= 2)
                .then(|| TypeSource::Constructed(format!("({})", members.join(", "))))
        }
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
    let node = unwrap_await_and_parens(node);
    match node.kind() {
        "this" => Some(ReceiverExpr::This),
        // `base.M()`: resolved to the base class declaring `M`.
        "identifier" | "base" => Some(ReceiverExpr::Ident(node_text(node, src).to_string())),
        // Type arguments kept: `new List<Invoice> { inv }.Total()` needs the element type.
        "object_creation_expression" => node
            .child_by_field_name("type")
            .map(|t| ReceiverExpr::Constructed(node_text(t, src).trim().to_string())),
        // `arr[0].Save()`, `arr?[0].Save()`: the element type of the indexed collection.
        "element_access_expression" | "conditional_access_expression"
            if let Some((target, _)) = element_parts(node) =>
        {
            parse_receiver(target, src).map(|r| ReceiverExpr::Element(Arc::new(r)))
        }
        "member_access_expression" | "conditional_access_expression" => {
            let mut names = Vec::new();
            let base = member_chain_base(node, src, &mut names);
            match base.kind() {
                "this" | "base" | "identifier" => {
                    // `base.Helper` is a field of this instance, inherited.
                    let first = if base.kind() == "base" {
                        "this"
                    } else {
                        node_text(base, src)
                    };
                    let mut chain = vec![first.to_string()];
                    chain.extend(names);
                    Some(ReceiverExpr::FieldChain(chain))
                }
                // A member without a base (`?.Child` binding) would parse itself again.
                "member_access_expression" | "conditional_access_expression"
                    if element_parts(base).is_none() =>
                {
                    None
                }
                // `arr[0].Child`, `Get().Child`: the base resolves on its own, the fields follow.
                _ => parse_receiver(base, src).map(|r| {
                    names
                        .into_iter()
                        .fold(r, |r, n| ReceiverExpr::Field(Arc::new(r), n))
                }),
            }
        }
        "invocation_expression" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            let (name, receiver) = match member_parts(func) {
                Some((name, expr)) => (
                    name,
                    expr.and_then(|e| parse_receiver(e, src)).map(Arc::new),
                ),
                None if matches!(func.kind(), "identifier" | "generic_name") => {
                    (plain_name(func), None)
                }
                None => return None,
            };
            let method = node_text(name, src).to_string();
            // `sp.GetRequiredService<IRepo>()`: the resolver decides what the type argument means.
            Some(match type_args(func, src) {
                Some(class) => ReceiverExpr::Lookup {
                    receiver,
                    method,
                    arg_count,
                    class,
                },
                None => ReceiverExpr::CallChain {
                    receiver,
                    method,
                    arg_count,
                },
            })
        }
        "cast_expression" | "as_expression" => {
            cast_type(node).map(|t| ReceiverExpr::Cast(normalize_type_name(node_text(t, src))))
        }
        // `e with { .. }` has the type of `e`; the initializers come after it.
        "with_expression" => parse_receiver(node.named_child(0)?, src),
        "switch_expression" => switch_value(node, src),
        // `(c ? x : y).M()`, `(x ?? y).M()`: see `either_operands`.
        "conditional_expression" => either_operands(
            node.child_by_field_name("consequence")?,
            node.child_by_field_name("alternative")?,
            src,
        ),
        "binary_expression" if coalesce(node) => either_operands(
            node.child_by_field_name("left")?,
            node.child_by_field_name("right")?,
            src,
        ),
        // `5.Prim()`, `"s".OnObj()`: a literal receiver has its literal's type. `null` has none;
        // `uint`/`ulong` are left out: `BUILTIN_RECEIVER_TYPES` does not list them.
        _ => literal_suffix_type(node, src)
            .or_else(|| match parse_literal(node)? {
                PrimitiveType::Null => None,
                // An unsuffixed real literal is a `double`.
                PrimitiveType::Float => Some("double"),
                p => Some(p.canonical_name()),
            })
            .filter(|t| !matches!(*t, "uint" | "ulong"))
            .map(|t| ReceiverExpr::Constructed(t.to_string())),
    }
}

const OPERATORS: [(&str, usize, &str); 25] = [
    ("+", 2, "op_Addition"),
    ("-", 2, "op_Subtraction"),
    ("*", 2, "op_Multiply"),
    ("/", 2, "op_Division"),
    ("%", 2, "op_Modulus"),
    ("&", 2, "op_BitwiseAnd"),
    ("|", 2, "op_BitwiseOr"),
    ("^", 2, "op_ExclusiveOr"),
    ("<<", 2, "op_LeftShift"),
    (">>", 2, "op_RightShift"),
    (">>>", 2, "op_UnsignedRightShift"),
    ("==", 2, "op_Equality"),
    ("!=", 2, "op_Inequality"),
    ("<", 2, "op_LessThan"),
    (">", 2, "op_GreaterThan"),
    ("<=", 2, "op_LessThanOrEqual"),
    (">=", 2, "op_GreaterThanOrEqual"),
    ("+", 1, "op_UnaryPlus"),
    ("-", 1, "op_UnaryNegation"),
    ("!", 1, "op_LogicalNot"),
    ("~", 1, "op_OnesComplement"),
    ("++", 1, "op_Increment"),
    ("--", 1, "op_Decrement"),
    ("true", 1, "op_True"),
    ("false", 1, "op_False"),
];

/// ECMA-335 metadata name of `operator <token>` with `params` parameters.
pub fn operator_name(token: &str, params: usize) -> Option<&'static str> {
    OPERATORS
        .iter()
        .find(|(t, n, _)| *t == token && *n == params)
        .map(|(_, _, name)| *name)
}

/// `op_Implicit`, `op_Explicit` or a name of the operator table.
pub fn is_operator_name(name: &str) -> bool {
    matches!(name, "op_Implicit" | "op_Explicit") || OPERATORS.iter().any(|(_, _, n)| *n == name)
}

/// Symbol name of an operator or conversion declaration.
// shortcut: `checked` operators (`op_CheckedAddition`) stay `operator`; uses never bind them.
fn declared_operator_name(node: Node<'_>) -> String {
    let mut cursor = node.walk();
    let kinds: Vec<&str> = node.children(&mut cursor).map(|c| c.kind()).collect();
    if kinds.contains(&"checked") {
        return "operator".to_string();
    }
    if node.kind() == "conversion_operator_declaration" {
        return if kinds.contains(&"implicit") {
            "op_Implicit"
        } else if kinds.contains(&"explicit") {
            "op_Explicit"
        } else {
            "operator"
        }
        .to_string();
    }
    let params = node.child_by_field_name("parameters").map_or(0, |p| {
        named(p).iter().filter(|c| c.kind() == "parameter").count()
    });
    node.child_by_field_name("operator")
        .and_then(|o| operator_name(o.kind(), params))
        .unwrap_or("operator")
        .to_string()
}

/// Whether the return value of `node` (a `return` or `=> expr`) is the declared result of the
/// current symbol: not a lambda's, a local function's or an accessor's.
fn returns_of_symbol(node: Node<'_>) -> bool {
    let mut up = node.parent();
    while let Some(p) = up {
        match p.kind() {
            "method_declaration"
            | "operator_declaration"
            | "conversion_operator_declaration"
            | "property_declaration"
            | "indexer_declaration" => return true,
            "lambda_expression"
            | "anonymous_method_expression"
            | "local_function_statement"
            | "accessor_declaration" => return false,
            _ => up = p.parent(),
        }
    }
    false
}

/// A plain named type (`C2`, `Res<C1>`, `Ns.C2`), not an array, tuple, `T?`, pointer or keyword.
fn plain_type(text: &str) -> bool {
    !text.contains(['[', '(', '?', '*', '&'])
        && !text.starts_with("ref ")
        && !matches!(
            text,
            "var"
                | "void"
                | "dynamic"
                | "object"
                | "string"
                | "bool"
                | "byte"
                | "sbyte"
                | "char"
                | "decimal"
                | "double"
                | "float"
                | "int"
                | "uint"
                | "long"
                | "ulong"
                | "short"
                | "ushort"
        )
}

/// A call of each conversion operator `names` for converting `source` to the type `target`
/// (§10.5): the site's receiver is the source, its one argument the target type.
fn conversion_sites(
    source: Node<'_>,
    target: Option<String>,
    names: &[&str],
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let source = unwrap_await_and_parens(source);
    let Some(target) = target
        .map(|t| t.trim().to_string())
        .filter(|t| plain_type(t))
    else {
        return;
    };
    let Some(receiver) = parse_receiver(source, src) else {
        return;
    };
    for name in names {
        facts.calls.push(CallSite {
            callee_name: (*name).to_string(),
            receiver: Some(receiver.clone()),
            args: vec![ArgExpr::Constructed(target.clone())],
            enclosing_symbol: cur_sym,
            enclosing_type: cur_type.map(str::to_string),
            line: source.start_position().row + 1,
            byte_offset: source.start_byte(),
            ..Default::default()
        });
    }
}

fn cs_type_param_names(list: Node<'_>, src: &[u8]) -> Vec<(String, Option<String>)> {
    named(list)
        .into_iter()
        .filter(|c| c.kind() == "type_parameter")
        .filter_map(|tp| {
            let name = tp
                .child_by_field_name("name")
                .or_else(|| named(tp).into_iter().rfind(|c| c.kind() == "identifier"))?;
            Some((node_text(name, src).trim().to_string(), None))
        })
        .collect()
}

/// What the method `node` writes: modifiers, own type parameters (an extension block's first),
/// written parameter and result types.
fn method_decl(
    node: Node<'_>,
    src: &[u8],
    block: Option<Node<'_>>,
    rtype: Option<Node<'_>>,
    has_receiver_param: bool,
    written: &[ParamDef],
) -> Decl {
    let mut modifiers = 0;
    for m in named(node).into_iter().filter(|c| c.kind() == "modifier") {
        modifiers |= match node_text(m, src).trim() {
            "public" => MOD_PUBLIC,
            "protected" => MOD_PROTECTED,
            "internal" => MOD_INTERNAL,
            "private" => MOD_PRIVATE,
            "static" => MOD_STATIC,
            "override" => MOD_OVERRIDE,
            "virtual" | "abstract" => MOD_VIRTUAL,
            _ => 0,
        };
    }
    if named(node)
        .iter()
        .any(|c| c.kind() == "explicit_interface_specifier")
    {
        modifiers |= MOD_EXPLICIT;
    }
    let result = (node.child_by_field_name("returns")).or_else(|| node.child_by_field_name("type"));
    if result.is_some_and(|r| r.kind() == "ref_type") {
        modifiers |= MOD_REF_RESULT;
    }
    // The first parameter, after its attribute lists, starts with `this`.
    let this_param = node
        .child_by_field_name("parameters")
        .and_then(|p| named(p).into_iter().find(|c| c.kind() == "parameter"))
        .is_some_and(|p| {
            let mut t = node_text(p, src).trim_start();
            while t.starts_with('[') {
                let mut depth = 0;
                let end = t.char_indices().find(|&(_, c)| {
                    depth += i32::from(c == '[') - i32::from(c == ']');
                    depth == 0
                });
                t = end.map_or("", |(i, _)| t[i + 1..].trim_start());
            }
            t.strip_prefix("this")
                .is_some_and(|r| r.starts_with(char::is_whitespace))
        });
    if this_param || has_receiver_param {
        modifiers |= MOD_RECEIVER;
    }
    fn list_of(n: Node<'_>) -> Option<Node<'_>> {
        named(n)
            .into_iter()
            .find(|c| c.kind() == "type_parameter_list")
    }
    let type_params = block
        .and_then(list_of)
        .into_iter()
        .chain(list_of(node))
        .flat_map(|l| cs_type_param_names(l, src))
        .collect();
    let mut written_params = written_params(written);
    if has_receiver_param && let Some(t) = rtype {
        written_params.insert(0, no_ws(node_text(t, src)));
    }
    let written_return = result.map(|n| {
        let t = node_text(n, src).trim();
        let t = t.strip_prefix("ref ").map_or(t, str::trim_start);
        let t = t.strip_prefix("readonly ").map_or(t, str::trim_start);
        no_ws(t)
    });
    Decl {
        modifiers,
        type_params,
        written_params,
        written_return,
        on_field: false,
    }
}

/// The signature of a member of an extension block as the lowered classic method writes it:
/// `this <receiver>` opens its parameter list (`receiver`: none for a static member), and the
/// block's type parameters become the method's own.
// shortcut: constraints of the extension declaration are not bounds of its members.
fn block_signature(
    src: &[u8],
    node: Node<'_>,
    body_start: Option<usize>,
    decl: Node<'_>,
    receiver: Option<Node<'_>>,
    has_params: bool,
) -> String {
    let end = body_start
        .filter(|&b| b > node.start_byte() && b <= node.end_byte())
        .unwrap_or(node.end_byte());
    let mut inserts: Vec<(usize, String)> = Vec::new();
    if let (Some(r), Some(list)) = (receiver, node.child_by_field_name("parameters")) {
        let sep = if has_params { ", " } else { "" };
        inserts.push((
            list.start_byte() + 1,
            format!("this {}{sep}", node_text(r, src)),
        ));
    }
    let block_tps = named(decl)
        .into_iter()
        .find(|c| c.kind() == "type_parameter_list")
        .map(|l| {
            node_text(l, src)
                .trim()
                .trim_matches(['<', '>'])
                .to_string()
        });
    if let Some(tps) = block_tps {
        match named(node)
            .into_iter()
            .find(|c| c.kind() == "type_parameter_list")
        {
            Some(own) => inserts.push((own.start_byte() + 1, format!("{tps}, "))),
            None => {
                if let Some(name) = node.child_by_field_name("name") {
                    inserts.push((name.end_byte(), format!("<{tps}>")));
                }
            }
        }
    }
    inserts.sort_by_key(|(at, _)| *at);
    let (mut raw, mut from) = (String::new(), node.start_byte());
    for (at, text) in inserts {
        raw.push_str(std::str::from_utf8(src.get(from..at).unwrap_or(b"")).unwrap_or(""));
        raw.push_str(&text);
        from = at;
    }
    raw.push_str(std::str::from_utf8(src.get(from..end).unwrap_or(b"")).unwrap_or(""));
    compact_text(&raw)
}

/// C# §12.20.3: `from x in e where f select x` is `e.Where(x => f)`: one call site per clause,
/// each on the chain of the ones before; a degenerate `select x` after a `where` or `orderby`
/// is dropped (§12.20.3.4).
// shortcut: continuations (`into`) and transparent identifiers are not followed.
fn query_sites(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let clauses = named(node);
    let Some((first, rest)) = clauses
        .split_first()
        .filter(|(f, _)| f.kind() == "from_clause")
    else {
        return;
    };
    let range = (first.child_by_field_name("name")).map(|n| node_text(n, src));
    let Some(mut cur) = named(*first).last().and_then(|e| parse_receiver(*e, src)) else {
        return;
    };
    let kinds = |ks: &[&str]| rest.iter().any(|c| ks.contains(&c.kind()));
    let plain = !kinds(&["let_clause", "from_clause", "join_clause"]);
    let filtered = kinds(&["where_clause", "order_by_clause"]);
    let mut site = |cur: &mut ReceiverExpr, clause: Node<'_>, method: &str, args: Vec<ArgExpr>| {
        facts.calls.push(CallSite {
            callee_name: method.to_string(),
            receiver: Some(cur.clone()),
            enclosing_symbol: cur_sym,
            enclosing_type: cur_type.map(str::to_string),
            line: clause.start_position().row + 1,
            byte_offset: clause.start_byte(),
            args: args.clone(),
            ..Default::default()
        });
        *cur = ReceiverExpr::CallChain {
            receiver: Some(Arc::new(cur.clone())),
            method: method.to_string(),
            arg_count: args.len(),
        };
    };
    for clause in rest {
        let lambda = |at: Node<'_>| ArgExpr::Lambda {
            params: 1,
            value: Some(true),
            at: at.start_byte(),
            body: None,
        };
        let first_expr = named(*clause).into_iter().next();
        match clause.kind() {
            "where_clause" => site(&mut cur, *clause, "Where", vec![lambda(*clause)]),
            "let_clause" => site(&mut cur, *clause, "Select", vec![lambda(*clause)]),
            "from_clause" => site(
                &mut cur,
                *clause,
                "SelectMany",
                vec![lambda(*clause), lambda(*clause)],
            ),
            "join_clause" => {
                let method = match named(*clause)
                    .iter()
                    .any(|c| c.kind() == "join_into_clause")
                {
                    true => "GroupJoin",
                    false => "Join",
                };
                let args = vec![
                    ArgExpr::Unknown,
                    lambda(*clause),
                    lambda(*clause),
                    lambda(*clause),
                ];
                site(&mut cur, *clause, method, args)
            }
            "order_by_clause" => {
                let mut kids = Vec::new();
                let mut walker = clause.walk();
                kids.extend(clause.children(&mut walker));
                let mut first_key = true;
                for (i, _) in kids.iter().enumerate().filter(|(_, k)| k.is_named()) {
                    let desc = kids.get(i + 1).is_some_and(|n| n.kind() == "descending");
                    let method = format!(
                        "{}{}",
                        if first_key { "OrderBy" } else { "ThenBy" },
                        if desc { "Descending" } else { "" }
                    );
                    first_key = false;
                    site(&mut cur, *clause, &method, vec![lambda(*clause)]);
                }
            }
            "select_clause" => {
                let degenerate = first_expr
                    .is_some_and(|e| e.kind() == "identifier" && Some(node_text(e, src)) == range);
                if !(degenerate && filtered && plain) {
                    site(&mut cur, *clause, "Select", vec![lambda(*clause)]);
                }
            }
            "group_clause" => {
                let keys = named(*clause);
                let by_range = keys
                    .first()
                    .is_some_and(|e| Some(node_text(*e, src)) == range);
                let args = match by_range {
                    true => vec![lambda(*clause)],
                    false => vec![lambda(*clause), lambda(*clause)],
                };
                site(&mut cur, *clause, "GroupBy", args);
            }
            // An `into` continuation.
            _ => break,
        }
    }
}

/// The operator name, its token and its operands of a user-operator use (`a + b`, `-a`, `a++`).
fn operator_use(node: Node<'_>) -> Option<(&'static str, Node<'_>, Vec<Node<'_>>)> {
    let (token, operands) = match node.kind() {
        "binary_expression" => (
            node.child_by_field_name("operator")?,
            vec![
                node.child_by_field_name("left")?,
                node.child_by_field_name("right")?,
            ],
        ),
        "prefix_unary_expression" => (node.child(0)?, vec![node.named_child(0)?]),
        // A postfix `!` is the null-forgiving operator.
        _ => (
            node.child(node.child_count().checked_sub(1)?)?,
            vec![node.named_child(0)?],
        ),
    };
    if node.kind() == "postfix_unary_expression" && !matches!(token.kind(), "++" | "--") {
        return None;
    }
    let name = operator_name(token.kind(), operands.len())?;
    Some((name, token, operands))
}

/// `x ?? y`, not another binary operator.
fn coalesce(node: Node<'_>) -> bool {
    node.child_by_field_name("operator")
        .is_some_and(|o| o.kind() == "??")
}

/// The value of `c ? x : y` and `x ?? y` as a receiver. An operand with no type of its own
/// (`null`, `default`, `throw ..`, `new()`) takes the other's, so the other stands alone.
fn either_operands(x: Node<'_>, y: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    match (typeless(x), typeless(y)) {
        (true, true) => None,
        // The lone operand still goes through `Either`, which refuses a type name as a value.
        (true, false) | (false, true) => {
            let r = Arc::new(parse_receiver(if typeless(x) { y } else { x }, src)?);
            Some(ReceiverExpr::Either(r.clone(), r))
        }
        (false, false) => Some(ReceiverExpr::Either(
            Arc::new(parse_receiver(x, src).unwrap_or(ReceiverExpr::Unknown)),
            Arc::new(parse_receiver(y, src).unwrap_or(ReceiverExpr::Unknown)),
        )),
    }
}

/// The type an expression writes (`new T()`, a cast), else `var`, which reads as unknown.
fn written_elem_type(e: Node<'_>, src: &[u8]) -> String {
    match infer_expr_source(e, src) {
        Some(TypeSource::Constructed(t)) => t,
        Some(TypeSource::Explicit(tr)) => tr.raw,
        _ => "var".to_string(),
    }
}

/// An expression with no type of its own: it takes the type of its siblings.
fn typeless(n: Node<'_>) -> bool {
    let n = unwrap_await_and_parens(n);
    matches!(
        n.kind(),
        "null_literal" | "throw_expression" | "implicit_object_creation_expression"
    ) || (n.kind() == "default_expression" && n.child_by_field_name("type").is_none())
}

/// A switch expression's type: the best common type of its typed arm values (§12.11), read
/// as nested `Either`, which the resolver refuses for unrelated types.
fn switch_value(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let mut arms = named(node)
        .into_iter()
        .filter(|a| a.kind() == "switch_expression_arm")
        .filter_map(|a| {
            let value = *named(a).last()?;
            (!typeless(value)).then(|| arm_value(a, value, src))
        });
    let first = arms.next()?;
    Some(match arms.next() {
        None => ReceiverExpr::Either(Arc::new(first.clone()), Arc::new(first)),
        Some(second) => arms.fold(
            ReceiverExpr::Either(Arc::new(first), Arc::new(second)),
            |acc, r| ReceiverExpr::Either(Arc::new(acc), Arc::new(r)),
        ),
    })
}

/// An arm value as a receiver. A pattern variable lives only in its arm: `B s => s` is `B`,
/// `H h => h.Inner` reads through `H`, any other use of one is unknown (a same-named field
/// must not answer).
fn arm_value(arm: Node<'_>, value: Node<'_>, src: &[u8]) -> ReceiverExpr {
    fn declared(n: Node<'_>, src: &[u8], out: &mut Vec<String>) {
        if matches!(
            n.kind(),
            "declaration_pattern"
                | "recursive_pattern"
                | "var_pattern"
                | "parenthesized_variable_designation"
        ) && let Some(d) = n.child_by_field_name("name")
        {
            out.push(node_text(d, src).to_string());
        }
        for c in named(n) {
            declared(c, src, out);
        }
    }
    fn mentions(n: Node<'_>, src: &[u8], names: &[String]) -> bool {
        (n.kind() == "identifier" && names.iter().any(|d| d == node_text(n, src)))
            || named(n).into_iter().any(|c| mentions(c, src, names))
    }
    let Some(pattern) = named(arm).into_iter().next() else {
        return ReceiverExpr::Unknown;
    };
    let mut names = Vec::new();
    declared(pattern, src, &mut names);
    let typed = matches!(pattern.kind(), "declaration_pattern" | "recursive_pattern")
        .then(|| {
            Some((
                pattern.child_by_field_name("type")?,
                pattern.child_by_field_name("name")?,
            ))
        })
        .flatten()
        .filter(|(t, _)| t.kind() != "implicit_type" && node_text(*t, src) != "var");
    if let Some((t, d)) = typed {
        let base = ReceiverExpr::Cast(normalize_type_name(node_text(t, src)));
        match parse_receiver(value, src) {
            Some(ReceiverExpr::Ident(i)) if i == node_text(d, src) => return base,
            Some(ReceiverExpr::FieldChain(parts)) if parts[0] == node_text(d, src) => {
                return parts[1..]
                    .iter()
                    .fold(base, |r, f| ReceiverExpr::Field(Arc::new(r), f.clone()));
            }
            _ => {}
        }
    }
    if mentions(value, src, &names) {
        return ReceiverExpr::Unknown;
    }
    parse_receiver(value, src).unwrap_or(ReceiverExpr::Unknown)
}

/// The innermost non-member expression of `a.b.c`; the member names after it go to `names`.
fn member_chain_base<'t>(node: Node<'t>, src: &[u8], names: &mut Vec<String>) -> Node<'t> {
    let node = unwrap_parens(node);
    match (node.kind(), member_parts(node)) {
        (
            "member_access_expression" | "conditional_access_expression",
            Some((name, Some(expr))),
        ) => {
            let base = member_chain_base(expr, src, names);
            names.push(node_text(name, src).to_string());
            base
        }
        _ => node,
    }
}

/// Target and subscript of `a[i]` or `a?[i]` (§12.8.12, §12.8.13); `None` for anything else,
/// `a?.b` included.
fn element_parts(node: Node<'_>) -> Option<(Node<'_>, Option<Node<'_>>)> {
    match node.kind() {
        "element_access_expression" => Some((
            node.child_by_field_name("expression")?,
            node.child_by_field_name("subscript"),
        )),
        "conditional_access_expression" => {
            let binding = named(node)
                .into_iter()
                .find(|c| c.kind() == "element_binding_expression")?;
            Some((node.child_by_field_name("condition")?, Some(binding)))
        }
        _ => None,
    }
}

/// Member name and target of `a.B` or `a?.B`.
fn member_parts(node: Node<'_>) -> Option<(Node<'_>, Option<Node<'_>>)> {
    match node.kind() {
        "member_access_expression" => Some((
            plain_name(node.child_by_field_name("name")?),
            node.child_by_field_name("expression"),
        )),
        "conditional_access_expression" => {
            let binding = named(node)
                .into_iter()
                .find(|c| c.kind() == "member_binding_expression")?;
            Some((
                plain_name(binding.child_by_field_name("name")?),
                node.child_by_field_name("condition"),
            ))
        }
        _ => None,
    }
}

/// `Get` of `Get<Storage>`: calls and queries use the bare method name.
fn plain_name(name: Node<'_>) -> Node<'_> {
    if name.kind() == "generic_name" {
        name.named_child(0).unwrap_or(name)
    } else {
        name
    }
}

/// Type arguments of a called generic method (`Get<IRepo, int>` -> `IRepo, int`). Read from the
/// callee, not by `parent()`, which costs a walk from the root: per link of a long chain.
fn type_args(func: Node<'_>, src: &[u8]) -> Option<String> {
    let generic = match func.kind() {
        "member_access_expression" => func.child_by_field_name("name"),
        "conditional_access_expression" => named(func)
            .into_iter()
            .find(|c| c.kind() == "member_binding_expression")
            .and_then(|b| b.child_by_field_name("name")),
        _ => Some(func),
    }
    .filter(|g| g.kind() == "generic_name")?;
    let list = named(generic)
        .into_iter()
        .find(|c| c.kind() == "type_argument_list")?;
    let args: Vec<&str> = named(list)
        .into_iter()
        .map(|t| node_text(t, src).trim())
        .collect();
    (!args.is_empty()).then(|| args.join(", "))
}

/// `int[n]` -> `int[]`, `int[2, 3]` -> `int[,]`, `int[2][]` -> `int[][]`: an array type as a
/// parameter spells it, sizes left out.
fn array_type_text(t: Node<'_>, src: &[u8]) -> String {
    match (t.child_by_field_name("type"), t.child_by_field_name("rank")) {
        (Some(elem), Some(rank)) if t.kind() == "array_type" => {
            let mut c = rank.walk();
            let commas = rank.children(&mut c).filter(|k| k.kind() == ",").count();
            format!("{}[{}]", array_type_text(elem, src), ",".repeat(commas))
        }
        _ => written_type(t, src),
    }
}

/// `new[] { new C2(), new C2() }` -> `C2[]`: the best common type of the elements (§12.8.17.4).
// shortcut: only when every element is `new T(..)` of one written type (`null` aside); any
// other element needs the resolver, so the variable gets no binding, as before.
fn implicit_array_type(node: Node<'_>, src: &[u8]) -> Option<String> {
    let init = named(node)
        .into_iter()
        .find(|c| c.kind() == "initializer_expression")?;
    let mut elem: Option<String> = None;
    for e in named(init) {
        let e = unwrap_parens(e);
        if e.kind() == "null_literal" {
            continue;
        }
        if e.kind() != "object_creation_expression" {
            return None;
        }
        let t = node_text(e.child_by_field_name("type")?, src)
            .trim()
            .to_string();
        if elem.as_ref().is_some_and(|x| *x != t) {
            return None;
        }
        elem = Some(t);
    }
    elem.map(|t| format!("{t}[]"))
}

/// How many type arguments the call writes (`G<int, string>()`: 2).
fn written_type_args(func: Node<'_>, src: &[u8]) -> Vec<String> {
    type_args(func, src).map_or_else(Vec::new, |a| {
        split_top_level(&a, ',').iter().map(|t| no_ws(t)).collect()
    })
}

/// Bit `i`: argument `i` is written `ref x` or `out x` (anonymous `ref`/`out` tokens of the
/// `argument` node). Indexed as `parse_args` indexes.
fn ref_arg_mask(args: Node<'_>) -> u32 {
    let mut cursor = args.walk();
    args.named_children(&mut cursor)
        .enumerate()
        .filter(|(i, a)| {
            let mut c = a.walk();
            *i < 32
                && a.children(&mut c)
                    .any(|k| matches!(k.kind(), "ref" | "out"))
        })
        .fold(0, |m, (i, _)| m | (1 << i))
}

/// The type a target-typed `new(...)` builds: `Foo x = new()`, `Foo P { get; } = new()`,
/// `return new()` (unwrapping `Task<Foo>`).
fn target_type<'a>(node: Node<'a>, src: &[u8]) -> Option<Node<'a>> {
    let p = node.parent()?;
    let ty = match p.kind() {
        "variable_declarator" => p.parent()?.child_by_field_name("type")?,
        "property_declaration" => p.child_by_field_name("type")?,
        "return_statement" | "arrow_expression_clause" => {
            let decl = std::iter::successors(p.parent(), |n| n.parent()).find(|n| {
                matches!(
                    n.kind(),
                    "method_declaration"
                        | "local_function_statement"
                        | "property_declaration"
                        | "lambda_expression"
                        | "anonymous_method_expression"
                )
            })?;
            let ty = decl
                .child_by_field_name("returns")
                .or_else(|| decl.child_by_field_name("type"))?;
            match ty.named_child(1).and_then(|a| a.named_child(0)) {
                Some(inner)
                    if ty.kind() == "generic_name"
                        && ty
                            .named_child(0)
                            .is_some_and(|n| matches!(node_text(n, src), "Task" | "ValueTask")) =>
                {
                    inner
                }
                _ => ty,
            }
        }
        _ => return None,
    };
    (ty.kind() != "implicit_type").then_some(ty)
}

/// Target type of `(Storage)o` or `o as Storage`.
fn cast_type(node: Node<'_>) -> Option<Node<'_>> {
    node.child_by_field_name(if node.kind() == "as_expression" {
        "right"
    } else {
        "type"
    })
}

/// Untyped parameter names of `s => ...` or `(a, b) => ...`.
fn lambda_param_names(lambda: Node<'_>, src: &[u8]) -> Vec<String> {
    match lambda.child_by_field_name("parameters") {
        Some(p) if p.kind() == "implicit_parameter" || p.kind() == "identifier" => {
            vec![node_text(p, src).to_string()]
        }
        Some(p) => named(p)
            .into_iter()
            .filter(|c| c.kind() == "parameter" && c.child_by_field_name("type").is_none())
            .filter_map(|c| c.child_by_field_name("name"))
            .map(|n| node_text(n, src).to_string())
            .collect(),
        None => Vec::new(),
    }
}

/// Whether a lambda's body gives a value: `() => 1` yes, `() => { }` no. `None` where the
/// syntax does not say: `async` (a `Task` result either way), an expression that is also a
/// statement (`() => F()`: `F` may be `void`), a block that throws and returns no value (it
/// converts to both kinds of delegate).
fn lambda_value(lambda: Node<'_>, src: &[u8]) -> Option<bool> {
    let mut c = lambda.walk();
    if lambda
        .children(&mut c)
        .any(|k| node_text(k, src) == "async")
    {
        return None;
    }
    let body = lambda.child_by_field_name("body")?;
    if body.kind() != "block" {
        // §13.7: the expressions a statement may consist of.
        let statement = matches!(
            body.kind(),
            "invocation_expression"
                | "assignment_expression"
                | "prefix_unary_expression"
                | "postfix_unary_expression"
                | "await_expression"
                | "object_creation_expression"
                | "implicit_object_creation_expression"
                | "conditional_access_expression"
                | "parenthesized_expression"
                | "throw_expression"
        );
        return (!statement).then_some(true);
    }
    let (mut value, mut throws) = (false, false);
    returns_in(body, &mut value, &mut throws);
    match (value, throws) {
        (true, _) => Some(true),
        (false, false) => Some(false),
        (false, true) => None,
    }
}

/// The value of an expression-bodied lambda as a receiver expression, with the byte it starts
/// at: the rules read the delegate's result type from it (§12.6.3.14). Only the forms the
/// receiver form holds as the expression itself: a name, `new T(..)`, a member chain on a name or
/// `this`, and one call on such a value (or a bare call) that takes no lambda. `None`: a block
/// body, an `async` lambda (its result is a task of the value), any other expression.
// shortcut: a call on a call's result (`x.A().B()`) and a call taking a lambda are left out: the
// receiver form reads `xs.Select(x => x.Child)` as the element's member, not as the sequence.
fn lambda_body(lambda: Node<'_>, src: &[u8]) -> Option<(usize, Arc<ReceiverExpr>)> {
    fn value(n: Node<'_>) -> bool {
        match n.kind() {
            "identifier" | "this" | "object_creation_expression" | "invocation_expression" => true,
            "member_access_expression" => n.child_by_field_name("expression").is_some_and(value),
            _ => false,
        }
    }
    let mut c = lambda.walk();
    if lambda
        .children(&mut c)
        .any(|k| node_text(k, src) == "async")
    {
        return None;
    }
    let body = lambda.child_by_field_name("body")?;
    if !value(body) {
        return None;
    }
    let expr = parse_receiver(body, src)?;
    (!matches!(expr, ReceiverExpr::Unknown)).then(|| (body.start_byte(), Arc::new(expr)))
}

/// Whether `node` writes a `return e;` (`value`) or a `throw` (`throws`), nested functions
/// left out.
fn returns_in(node: Node<'_>, value: &mut bool, throws: &mut bool) {
    for c in named(node) {
        match c.kind() {
            "lambda_expression" | "anonymous_method_expression" | "local_function_statement" => {}
            "return_statement" => *value |= c.named_child_count() > 0,
            "throw_statement" | "throw_expression" => *throws = true,
            _ => returns_in(c, value, throws),
        }
    }
}

fn parse_args(args_node: Node<'_>, src: &[u8]) -> Vec<ArgExpr> {
    let mut out = Vec::new();
    let mut cursor = args_node.walk();
    for child in args_node.named_children(&mut cursor) {
        // `M(b: x)` binds by name, not position; its first named child is the parameter name.
        let name = child
            .child_by_field_name("name")
            .map(|n| node_text(n, src).to_string());
        let inner = if child.kind() == "argument" {
            child
                .named_child(u32::from(name.is_some()))
                .unwrap_or(child)
        } else {
            child
        };
        let parsed = parse_arg(inner, src);
        out.push(match name {
            Some(name) => ArgExpr::Named {
                name,
                value: Box::new(parsed),
            },
            None => parsed,
        });
    }
    out
}

/// One argument or operand expression as the resolver reads it.
fn parse_arg(inner: Node<'_>, src: &[u8]) -> ArgExpr {
    let arg = unwrap_await_and_parens(inner);
    match arg.kind() {
        "identifier" => ArgExpr::Ident(node_text(arg, src).to_string()),
        // `(IRequest<T>) x` has the cast type, as `new T()` has `T`.
        "cast_expression" => arg
            .child_by_field_name("type")
            .map(|t| ArgExpr::Constructed(written_type(t, src)))
            .unwrap_or(ArgExpr::Unknown),
        // Type arguments kept: `First(new List<C1>())` infers `T` from them (§12.6.3.10).
        "object_creation_expression" => arg
            .child_by_field_name("type")
            .map(|t| ArgExpr::Constructed(node_text(t, src).trim().to_string()))
            .unwrap_or(ArgExpr::Unknown),
        // `new int[n]`, `new C1[] { a }`: an array of the written element type.
        "array_creation_expression" => arg
            .child_by_field_name("type")
            .map(|t| ArgExpr::Constructed(array_type_text(t, src)))
            .unwrap_or(ArgExpr::Unknown),
        // `() => 1`, `x => { .. }`: what its shape says picks the delegate overload (§10.7).
        "lambda_expression" => ArgExpr::Lambda {
            params: match arg.child_by_field_name("parameters") {
                Some(p) if p.kind() == "parameter_list" => named(p)
                    .into_iter()
                    .filter(|c| c.kind() == "parameter")
                    .count(),
                Some(_) => 1,
                None => 0,
            },
            value: lambda_value(arg, src),
            at: arg.start_byte(),
            body: lambda_body(arg, src),
        },
        // `Inf.Conv`, `this.Handler`: a member read as a value; a method group where the
        // parameter is a delegate (§12.6.3.15). `Inf.Conv<int>` and a longer chain: not read.
        "member_access_expression"
            if arg
                .child_by_field_name("name")
                .is_some_and(|n| n.kind() == "identifier") =>
        {
            match member_parts(arg) {
                Some((name, Some(expr))) if matches!(expr.kind(), "identifier" | "this") => {
                    parse_receiver(expr, src).map_or(ArgExpr::Unknown, |r| ArgExpr::Member {
                        receiver: Arc::new(r),
                        name: node_text(name, src).to_string(),
                    })
                }
                _ => ArgExpr::Unknown,
            }
        }
        "invocation_expression" => {
            if let Some(func) = arg.child_by_field_name("function") {
                let func = unwrap_parens(func);
                let arg_count = named_child_count(arg.child_by_field_name("arguments"));
                match member_parts(func) {
                    Some((n, expr)) => ArgExpr::Call {
                        receiver: expr.and_then(|e| parse_receiver(e, src)).map(Arc::new),
                        method: node_text(n, src).to_string(),
                        arg_count,
                    },
                    None if func.kind() == "identifier" => ArgExpr::Call {
                        receiver: None,
                        method: node_text(func, src).to_string(),
                        arg_count,
                    },
                    None => ArgExpr::Unknown,
                }
            } else {
                ArgExpr::Unknown
            }
        }
        // `1L` has the type its suffix names, as `(long) x` has the cast's.
        _ => match literal_suffix_type(arg, src) {
            Some(t) => ArgExpr::Constructed(t.to_string()),
            None => parse_literal(arg).map_or(ArgExpr::Unknown, ArgExpr::Literal),
        },
    }
}

/// `ref A`, `ref readonly A`, `scoped ref A`: the referent type `A` (§9.7.1).
fn referent(mut t: Node<'_>) -> Node<'_> {
    while matches!(t.kind(), "ref_type" | "scoped_type")
        && let Some(inner) = t.child_by_field_name("type")
    {
        t = inner;
    }
    t
}

fn unwrap_await_and_parens(mut node: Node<'_>) -> Node<'_> {
    loop {
        node = unwrap_parens(node);
        // `await x`, `x!` (null-forgiving), `ref x`: the operand's type.
        if (node.kind() == "await_expression"
            || node.kind() == "ref_expression"
            || (node.kind() == "postfix_unary_expression"
                && node
                    .child(node.child_count().saturating_sub(1))
                    .map(|c| c.kind())
                    == Some("!")))
            && let Some(inner) = node.named_child(0)
        {
            node = inner;
            continue;
        }
        break;
    }
    node
}

/// `1L`, `1.5f`, `1.5m`: the type the suffix gives the literal.
fn literal_suffix_type(node: Node<'_>, src: &[u8]) -> Option<&'static str> {
    let text = node_text(node, src).to_ascii_lowercase();
    match node.kind() {
        "integer_literal" if text.ends_with("ul") || text.ends_with("lu") => Some("ulong"),
        "integer_literal" if text.ends_with('l') => Some("long"),
        "integer_literal" if text.ends_with('u') => Some("uint"),
        "real_literal" if text.ends_with('f') => Some("float"),
        "real_literal" if text.ends_with('m') => Some("decimal"),
        _ => None,
    }
}

fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    match node.kind() {
        "integer_literal" => Some(PrimitiveType::Int),
        "real_literal" => Some(PrimitiveType::Float),
        "string_literal"
        | "verbatim_string_literal"
        | "interpolated_string_expression"
        | "raw_string_literal" => Some(PrimitiveType::String),
        "boolean_literal" => Some(PrimitiveType::Bool),
        "character_literal" => Some(PrimitiveType::Char),
        "null_literal" => Some(PrimitiveType::Null),
        _ => None,
    }
}
