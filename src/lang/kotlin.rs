use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, Decl, FieldDef, FileFacts, Import, LangId, LocalBinding, ParamDef,
    PrimitiveType, ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    TypeUse, normalize_type_name,
};
use crate::lang::{
    LanguageLayer, compact_signature, find_enclosing_scope, memo_receiver, method_ref, named,
    named_child_count, node_span, node_text, past_prefix, receiver_link, resolve_bounded_type_ref,
    type_alias_import, unwrap_parens,
};

pub struct KotlinLayer;

impl LanguageLayer for KotlinLayer {
    fn id(&self) -> LangId {
        LangId::Kotlin
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["kt", "kts"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_kotlin_ng::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::Kotlin);
        let empty_bounds = HashMap::new();
        let patched = if tree.root_node().has_error() {
            reparse_with_member_semis(source)
        } else {
            None
        };
        walk(
            patched.as_ref().unwrap_or(tree).root_node(),
            source,
            None,
            None,
            &empty_bounds,
            None,
            &mut facts,
        );
        facts
    }
}

/// tree-sitter-kotlin-ng can wrap a whole file in one ERROR node when a one-line body ends
/// without a member separator (`{ fun a(): Int }`). Rewriting `" }"` as `";}"` keeps every
/// byte offset valid, so facts still slice the original source; used only if it parses cleanly.
fn reparse_with_member_semis(source: &[u8]) -> Option<Tree> {
    let mut patched = source.to_vec();
    for i in 1..patched.len() {
        if patched[i] == b'}' && patched[i - 1] == b' ' {
            patched[i - 1] = b';';
        }
    }
    let mut parser = tree_sitter::Parser::new();
    parser
        .set_language(&tree_sitter_kotlin_ng::LANGUAGE.into())
        .ok()?;
    let tree = parser.parse(&patched, None)?;
    (!tree.root_node().has_error()).then_some(tree)
}

fn extract_kotlin_type_bounds(
    node: Node<'_>,
    src: &[u8],
    parent: &HashMap<String, String>,
) -> HashMap<String, String> {
    let mut bounds = parent.clone();
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "type_parameters" {
            continue;
        }
        let mut tcur = child.walk();
        for tp in child.named_children(&mut tcur) {
            if tp.kind() != "type_parameter" {
                continue;
            }
            let mut param_name = None;
            let mut bound_type = None;
            let mut pcur = tp.walk();
            for sub in tp.named_children(&mut pcur) {
                match sub.kind() {
                    "identifier" | "type_identifier" if param_name.is_none() => {
                        param_name = Some(node_text(sub, src).trim().to_string());
                    }
                    "user_type" | "nullable_type" if bound_type.is_none() => {
                        let norm = normalize_type_name(node_text(sub, src));
                        if !norm.is_empty() {
                            bound_type = Some(norm);
                        }
                    }
                    _ => {}
                }
            }
            if let (Some(p), Some(b)) = (param_name, bound_type) {
                bounds.insert(p, b);
            }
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
    // Inside a lambda or an extension function: what an unqualified call may be made on.
    scope: Option<&Arc<ReceiverExpr>>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        // The grammar names the alias through the `type` field; the target is the last child.
        "type_alias" => {
            let target = named(node).into_iter().next_back();
            if let (Some(n), Some(t)) = (node.child_by_field_name("type"), target) {
                let name = node_text(n, src);
                type_alias_import(facts, name, node_text(t, src));
                // `typealias Client = shop.Client` would be a rival of the type it names.
                if name != normalize_type_name(node_text(t, src)) {
                    facts.types.push(TypeDef {
                        name: name.to_string(),
                        kind: TypeKind::TypeAlias,
                        supertypes: Vec::new(),
                        fields: Vec::new(),
                        span: node_span(node),
                        schema: None,
                    });
                }
                walk(t, src, cur_type, cur_sym, type_bounds, scope, facts);
            }
            return;
        }
        // The name declared is no use of it.
        "type_parameter" | "variable_declaration" => {
            for child in named(node) {
                if child.kind() != "identifier" {
                    walk(child, src, cur_type, cur_sym, type_bounds, scope, facts);
                }
            }
            return;
        }
        "import" => {
            let mut qname = String::new();
            let mut alias = None;
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                match child.kind() {
                    "qualified_identifier" => qname = node_text(child, src).to_string(),
                    "identifier" => alias = Some(node_text(child, src).to_string()),
                    _ => {}
                }
            }
            let orig = normalize_type_name(&qname);
            if !orig.is_empty() {
                facts.imports.push(Import {
                    local_name: alias.unwrap_or_else(|| orig.clone()),
                    original_name: orig,
                    module_path: qname,
                });
            }
            return;
        }
        "class_declaration" | "object_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let mut kw = node.walk();
            let is_interface = node.children(&mut kw).any(|c| c.kind() == "interface");
            let kind = if is_interface {
                TypeKind::Interface
            } else {
                TypeKind::Class
            };
            let class_bounds = extract_kotlin_type_bounds(node, src, type_bounds);
            let mut supertypes = Vec::new();
            let mut fields = Vec::new();
            let mut body_node = None;

            for child in named(node) {
                match child.kind() {
                    "delegation_specifiers" => {
                        for spec in named(child) {
                            let (ty, body) = delegation(spec);
                            let norm = normalize_type_name(node_text(ty, src));
                            if !norm.is_empty() && !supertypes.contains(&norm) {
                                supertypes.push(norm);
                            }
                            body_node = body_node.or(body);
                        }
                    }
                    "primary_constructor" => {
                        extract_ctor_fields(child, src, &class_bounds, &mut fields);
                    }
                    "class_body" | "enum_class_body" => body_node = Some(child),
                    _ => {}
                }
            }
            if let Some(body) = body_node {
                member_fields(body, src, &class_bounds, &type_name, &mut fields);
            }

            facts.types.push(TypeDef {
                name: type_name.clone(),
                kind,
                supertypes,
                fields,
                span: node_span(node),
                schema: None,
            });

            let ty = Some(type_name.as_str());
            for child in named(node) {
                match child.kind() {
                    "modifiers" => walk(child, src, ty, None, &class_bounds, None, facts),
                    "primary_constructor" => {
                        walk_ctor_params(child, src, &type_name, &class_bounds, facts);
                    }
                    "delegation_specifiers" => {
                        for spec in named(child) {
                            walk_delegation(spec, src, ty, &class_bounds, facts);
                        }
                    }
                    _ => {}
                }
            }
            if let Some(body) = body_node {
                walk_members(body, src, &type_name, &class_bounds, facts);
            }
            return;
        }
        "function_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let sym_bounds = extract_kotlin_type_bounds(node, src, type_bounds);
            let kind = if cur_type.is_some() {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            };
            let mut params = Vec::new();
            let mut return_type = None;
            let mut extended = None;
            let mut body = None;

            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                match child.kind() {
                    "function_value_parameters" => params = extract_params(child, src, &sym_bounds),
                    // `fun Ref.short()`: the receiver, not the result.
                    "user_type" | "nullable_type"
                        if child.start_byte() < name_node.start_byte() =>
                    {
                        extended = Some(child);
                    }
                    "user_type" | "nullable_type" | "function_type" => {
                        return_type =
                            Some(resolve_bounded_type_ref(node_text(child, src), &sym_bounds));
                    }
                    "function_body" => body = Some(child),
                    _ => {}
                }
            }

            let sig = compact_signature(src, node, body.map(|b| b.start_byte()));
            let sym_idx = facts.symbols.len();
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
                decl: Default::default(),
            });
            let mut inner = scope.cloned();
            if let Some(t) = extended {
                push_type_use(t, src, cur_type, Some(sym_idx), "receiver", facts);
                for args in named(t)
                    .into_iter()
                    .flat_map(|n| [vec![n], named(n)].concat())
                {
                    if args.kind() == "type_arguments" {
                        walk(args, src, cur_type, Some(sym_idx), type_bounds, None, facts);
                    }
                }
                let ty = ReceiverExpr::Cast(node_text(t, src).trim_end_matches('?').to_string());
                inner = Some(implicit_receiver(ty, scope));
            }
            for child in named(node) {
                match child.kind() {
                    // The types are recorded with the symbol; a default value is an expression.
                    "function_value_parameters" => {
                        for value in named(child) {
                            if value.kind() != "parameter" {
                                walk(
                                    value,
                                    src,
                                    cur_type,
                                    Some(sym_idx),
                                    type_bounds,
                                    scope,
                                    facts,
                                );
                            }
                        }
                    }
                    "modifiers" | "type_parameters" => {
                        walk(
                            child,
                            src,
                            cur_type,
                            Some(sym_idx),
                            type_bounds,
                            scope,
                            facts,
                        );
                    }
                    "function_body" => {
                        let scope = inner.as_ref();
                        walk(
                            child,
                            src,
                            cur_type,
                            Some(sym_idx),
                            &sym_bounds,
                            scope,
                            facts,
                        );
                    }
                    _ => {}
                }
            }
            return;
        }
        "property_declaration" => {
            if let Some(sym_idx) = cur_sym
                && let Some((name, tr, val_node)) = parse_property_decl(node, src, type_bounds)
            {
                let source = if let Some(t) = tr {
                    Some(TypeSource::Explicit(t))
                } else {
                    val_node.and_then(|v| infer_expr_source(v, src))
                };
                if let Some(src_val) = source {
                    facts.symbols[sym_idx].locals.push(LocalBinding {
                        name,
                        decl_byte: node.start_byte(),
                        scope_span: find_enclosing_scope(node),
                        source: src_val,
                    });
                }
            }
        }
        "catch_block" | "lambda_parameters" | "for_statement" | "multi_variable_declaration" => {
            bind_names(node, src, cur_sym, facts);
        }
        "call_expression" => {
            extract_call(node, src, cur_type, cur_sym, scope, facts);
            let children = named(node);
            let inner = match children.last().map(Node::kind) {
                Some("annotated_lambda") => lambda_scope(node, src, cur_type, scope, None),
                _ => scope.cloned(),
            };
            for child in children {
                let scope = match child.kind() {
                    "annotated_lambda" => inner.as_ref(),
                    _ => scope,
                };
                if child.kind() != "value_arguments" {
                    walk(child, src, cur_type, cur_sym, type_bounds, scope, facts);
                    continue;
                }
                for (i, arg) in named(child).into_iter().enumerate() {
                    let lambda = named(arg)
                        .last()
                        .is_some_and(|v| v.kind() == "lambda_literal");
                    let inner = match lambda {
                        true => lambda_scope(node, src, cur_type, scope, Some((i, arg))),
                        false => scope.cloned(),
                    };
                    walk(
                        arg,
                        src,
                        cur_type,
                        cur_sym,
                        type_bounds,
                        inner.as_ref(),
                        facts,
                    );
                }
            }
            return;
        }
        // `Order::ship`: the grammar parses a callable reference as a navigation, `::` included.
        "navigation_expression" => {
            if let (Some(obj), Some(name)) = (node.named_child(0), node.named_child(1))
                && src
                    .get(obj.end_byte()..name.start_byte())
                    .is_some_and(|gap| gap.windows(2).any(|w| w == b"::"))
                && let Some(receiver) = parse_receiver(obj, src)
            {
                facts.method_refs.push(method_ref(
                    node,
                    name,
                    Some(receiver),
                    src,
                    cur_type,
                    cur_sym,
                ));
            }
            // `Outer.Inner.CONST`, `Ref::class`: the types named on the way.
            if let Some((raw, class)) = type_chain(node, src) {
                let reason = if class { "class literal" } else { "static" };
                push_type_name(raw, node, cur_type, cur_sym, reason, facts);
                // The links of the chain are plain names: nothing further is in them.
                return;
            }
        }
        // An object or an enum entry read by its own name: `state = Loading`.
        "identifier" => {
            let name = node_text(node, src);
            if name.starts_with(char::is_uppercase) {
                push_type_name(name, node, cur_type, cur_sym, "value", facts);
            }
            return;
        }
        "user_type" => {
            push_type_use(node, src, cur_type, cur_sym, type_use_reason(node), facts);
            for child in named(node) {
                if child.kind() == "type_arguments" {
                    walk(child, src, cur_type, cur_sym, type_bounds, scope, facts);
                }
            }
            return;
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, type_bounds, scope, facts);
    }
}

/// The names a `catch`, a lambda, a `for` or `val (a, b)` binds: they hide a property.
fn bind_names(node: Node<'_>, src: &[u8], cur_sym: Option<usize>, facts: &mut FileFacts) {
    let Some(sym) = cur_sym.and_then(|i| facts.symbols.get_mut(i)) else {
        return;
    };
    let scope_span = match (node.kind(), node.parent()) {
        ("lambda_parameters", Some(lambda)) => node_span(lambda),
        ("multi_variable_declaration", Some(p)) if p.kind() == "property_declaration" => {
            find_enclosing_scope(node)
        }
        ("multi_variable_declaration", Some(p)) => node_span(p.parent().unwrap_or(p)),
        _ => node_span(node),
    };
    let catch = node.kind() == "catch_block";
    for child in named(node) {
        let name = match child.kind() {
            "variable_declaration" => child.named_child(0),
            "identifier" if catch => Some(child),
            _ => None,
        };
        let Some(name) = name else { continue };
        let ty = (child
            .named_child(1)
            .or(child.next_named_sibling().filter(|_| catch)))
        .filter(|t| matches!(t.kind(), "user_type" | "nullable_type"));
        sym.locals.push(LocalBinding {
            name: node_text(name, src).to_string(),
            // Before the name, which is no read of the property either.
            decl_byte: match node.kind() {
                "lambda_parameters" => scope_span.start_byte,
                _ => node.start_byte(),
            },
            scope_span,
            source: ty.map_or(TypeSource::Opaque, |t| {
                TypeSource::Explicit(TypeRef::from_raw(node_text(t, src)))
            }),
        });
        if catch {
            break;
        }
    }
}

/// The type a delegation specifier names and, for `: Shape by s { .. }`, the class body: the
/// grammar reads it as a lambda passed to `s`.
fn delegation(spec: Node<'_>) -> (Node<'_>, Option<Node<'_>>) {
    let Some(first) = spec.named_child(0) else {
        return (spec, None);
    };
    let body = (first.kind() == "explicit_delegation")
        .then(|| first.named_child(1))
        .flatten()
        .filter(|e| e.kind() == "call_expression")
        .and_then(|e| named(e).pop())
        .filter(|l| l.kind() == "annotated_lambda")
        .and_then(|l| named(l).pop());
    match first.kind() {
        "constructor_invocation" | "explicit_delegation" => {
            (first.named_child(0).unwrap_or(first), body)
        }
        _ => (first, body),
    }
}

/// The arguments of `: Base(make())`, the delegate of `: Shape by s` and the type arguments of
/// a supertype, which is itself recorded with the class.
fn walk_delegation(
    spec: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    type_bounds: &HashMap<String, String>,
    facts: &mut FileFacts,
) {
    let (ty, body) = delegation(spec);
    for child in named(ty) {
        if child.kind() == "type_arguments" {
            walk(child, src, cur_type, None, type_bounds, None, facts);
        }
    }
    if let Some(first) = spec.named_child(0).filter(|f| f.id() != ty.id()) {
        for child in named(first).into_iter().skip(1) {
            let delegate = body.and_then(|_| child.named_child(0)).unwrap_or(child);
            walk(delegate, src, cur_type, None, type_bounds, None, facts);
        }
    }
}

/// The properties and enum entries `body` declares; a companion object's belong to its class
/// (`Home.EXTRA_REF`), as its functions do.
fn member_fields(
    body: Node<'_>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
    type_name: &str,
    fields: &mut Vec<FieldDef>,
) {
    for member in named(body) {
        let (name, type_ref) = match member.kind() {
            "property_declaration" => match parse_property_decl(member, src, type_bounds) {
                Some((name, type_ref, _)) => (name, type_ref),
                None => continue,
            },
            "enum_entry" => match entry_name(member, src) {
                Some(name) => (name, Some(TypeRef::from_raw(type_name))),
                None => continue,
            },
            "companion_object" => {
                for inner in named(member) {
                    if inner.kind() == "class_body" {
                        member_fields(inner, src, type_bounds, type_name, fields);
                    }
                }
                continue;
            }
            _ => continue,
        };
        fields.push(FieldDef {
            init: None,
            name,
            type_ref,
            span: node_span(member),
        });
    }
}

fn entry_name(entry: Node<'_>, src: &[u8]) -> Option<String> {
    (named(entry).into_iter())
        .find(|n| n.kind() == "identifier")
        .map(|n| node_text(n, src).to_string())
}

/// Walks a class body: its properties and enum entries are symbols too, so a bare name finds
/// them, an outline lists them and the calls in them have a place.
fn walk_members(
    body: Node<'_>,
    src: &[u8],
    type_name: &str,
    type_bounds: &HashMap<String, String>,
    facts: &mut FileFacts,
) {
    let ty = Some(type_name);
    for member in named(body) {
        let (name, type_ref, end) = match member.kind() {
            "property_declaration" => {
                let accessor = (named(member).into_iter())
                    .find(|c| matches!(c.kind(), "getter" | "setter"))
                    .map(|c| c.start_byte());
                let Some((name, tr, _)) = parse_property_decl(member, src, type_bounds) else {
                    continue;
                };
                (name, tr, accessor)
            }
            "enum_entry" => {
                let Some(name) = entry_name(member, src) else {
                    continue;
                };
                (name, Some(TypeRef::from_raw(type_name)), None)
            }
            "companion_object" => {
                for inner in named(member) {
                    match inner.kind() {
                        "class_body" => walk_members(inner, src, type_name, type_bounds, facts),
                        "identifier" => {}
                        _ => walk(inner, src, ty, None, type_bounds, None, facts),
                    }
                }
                continue;
            }
            _ => {
                walk(member, src, ty, None, type_bounds, None, facts);
                continue;
            }
        };
        let idx = facts.symbols.len();
        facts
            .symbols
            .push(member_symbol(name, type_name, type_ref, member, end, src));
        let scope = extended_property(member, src, None);
        for child in named(member) {
            // The name, and a type the symbol already records.
            if !matches!(child.kind(), "variable_declaration" | "identifier") {
                walk(
                    child,
                    src,
                    ty,
                    Some(idx),
                    type_bounds,
                    scope.as_ref(),
                    facts,
                );
            }
        }
    }
}

/// The scope of the accessors of `val Conf.size get() = ..`: its receiver in front of `scope`.
fn extended_property(
    decl: Node<'_>,
    src: &[u8],
    scope: Option<&Arc<ReceiverExpr>>,
) -> Option<Arc<ReceiverExpr>> {
    let on = (named(decl).into_iter())
        .take_while(|c| c.kind() != "variable_declaration")
        .find(|c| matches!(c.kind(), "user_type" | "nullable_type"))
        .filter(|_| decl.kind() == "property_declaration");
    match on {
        Some(t) => {
            let ty = node_text(t, src).trim_end_matches('?').to_string();
            Some(implicit_receiver(ReceiverExpr::Cast(ty), scope))
        }
        None => scope.cloned(),
    }
}

fn member_symbol(
    name: String,
    owner: &str,
    return_type: Option<TypeRef>,
    decl: Node<'_>,
    signature_end: Option<usize>,
    src: &[u8],
) -> SymbolDef {
    SymbolDef {
        name,
        owner_type: Some(owner.to_string()),
        trait_name: None,
        kind: SymbolKind::Variable,
        params: Vec::new(),
        return_type,
        signature: compact_signature(src, decl, signature_end),
        span: node_span(decl),
        locals: Vec::new(),
        decl: Decl {
            on_field: true,
            ..Default::default()
        },
    }
}

/// The `val` / `var` parameters of a primary constructor are properties of the class; any
/// parameter's default value is an expression.
fn walk_ctor_params(
    ctor: Node<'_>,
    src: &[u8],
    type_name: &str,
    type_bounds: &HashMap<String, String>,
    facts: &mut FileFacts,
) {
    let params = named(ctor)
        .into_iter()
        .filter(|c| c.kind() == "class_parameters")
        .flat_map(named);
    for param in params.filter(|p| p.kind() == "class_parameter") {
        let (name, tr, default) = ctor_param(param, src, type_bounds);
        let mut cursor = param.walk();
        let property = (param.children(&mut cursor)).any(|c| matches!(c.kind(), "val" | "var"));
        if let Some(name) = name.filter(|_| property) {
            let symbol = member_symbol(name, type_name, tr, param, None, src);
            facts.symbols.push(symbol);
        }
        if let Some(value) = default {
            walk(value, src, Some(type_name), None, type_bounds, None, facts);
        }
    }
}

type CtorParam<'a> = (Option<String>, Option<TypeRef>, Option<Node<'a>>);

/// Name, type and default value of a primary constructor's parameter. The grammar reads the
/// defaults `null`, `true` and `false` as identifiers: only the first one is the name.
fn ctor_param<'a>(
    param: Node<'a>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
) -> CtorParam<'a> {
    let (mut name, mut tr, mut default) = (None, None, None);
    for sub in named(param) {
        match sub.kind() {
            "modifiers" => {}
            "identifier" if name.is_none() => name = Some(node_text(sub, src).to_string()),
            "user_type" | "nullable_type" | "function_type" if tr.is_none() => {
                tr = Some(resolve_bounded_type_ref(node_text(sub, src), type_bounds));
            }
            _ => default = Some(sub),
        }
    }
    (name, tr, default)
}

/// An implicit receiver `inner` in front of those of `scope` (the enclosing class at last).
fn implicit_receiver(inner: ReceiverExpr, scope: Option<&Arc<ReceiverExpr>>) -> Arc<ReceiverExpr> {
    let outer = scope.map_or_else(|| Arc::new(ReceiverExpr::This), Arc::clone);
    Arc::new(ReceiverExpr::Either(Arc::new(inner), outer))
}

/// Library functions whose lambda has no receiver, or one (a coroutine scope) whose few members
/// no class shares by accident.
pub(crate) const PLAIN_LAMBDA: &[&str] = &[
    "also",
    "let",
    "takeIf",
    "takeUnless",
    "repeat",
    "lazy",
    "require",
    "requireNotNull",
    "check",
    "checkNotNull",
    "synchronized",
    "use",
    "useLines",
    "runCatching",
    "getOrElse",
    "getOrPut",
    "getOrDefault",
    "onSuccess",
    "onFailure",
    "recover",
    "fold",
    "foldIndexed",
    "reduce",
    "forEach",
    "forEachIndexed",
    "onEach",
    "map",
    "mapIndexed",
    "mapNotNull",
    "mapTo",
    "mapValues",
    "mapKeys",
    "flatMap",
    "filter",
    "filterNot",
    "filterIsInstance",
    "filterKeys",
    "filterValues",
    "any",
    "all",
    "none",
    "count",
    "first",
    "firstOrNull",
    "last",
    "lastOrNull",
    "find",
    "findLast",
    "single",
    "singleOrNull",
    "indexOfFirst",
    "indexOfLast",
    "sortedBy",
    "sortedByDescending",
    "sortBy",
    "sortByDescending",
    "sortedWith",
    "groupBy",
    "associate",
    "associateBy",
    "associateWith",
    "partition",
    "sumOf",
    "maxOf",
    "minOf",
    "maxBy",
    "minBy",
    "maxByOrNull",
    "minByOrNull",
    "distinctBy",
    "joinToString",
    "takeWhile",
    "dropWhile",
    "zip",
    "ifEmpty",
    "ifBlank",
    "removeAll",
    "removeIf",
    "retainAll",
    "computeIfAbsent",
    "launch",
    "async",
    "runBlocking",
    "withContext",
    "withTimeout",
    "withTimeoutOrNull",
    "coroutineScope",
    "supervisorScope",
    "runTest",
    "collect",
    "collectLatest",
    "combine",
    "catch",
    "update",
    "invokeOnCompletion",
    "remember",
    "derivedStateOf",
    "LaunchedEffect",
    "SideEffect",
    "Thread",
    "thread",
    "assertThrows",
    "assertFailsWith",
    "test",
];

/// The implicit receivers inside the lambda passed to `call`: behind it, or as `arg`, its
/// `value_argument` of that index.
fn lambda_scope(
    call: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    scope: Option<&Arc<ReceiverExpr>>,
    arg: Option<(usize, Node<'_>)>,
) -> Option<Arc<ReceiverExpr>> {
    let mut callee = operand(call.named_child(0)?);
    // `with(conf) { .. }`: the call without its lambda is the callee.
    let args = if callee.kind() == "call_expression" {
        let args = find_value_args(callee);
        callee = operand(callee.named_child(0)?);
        args
    } else {
        find_value_args(call)
    };
    let (name, on) = match callee.kind() {
        "navigation_expression" => (callee.named_child(1)?, callee.named_child(0)),
        "identifier" => (callee, None),
        _ => return Some(implicit_receiver(ReceiverExpr::Unknown, scope)),
    };
    let name = node_text(name, src);
    let read = |n: Node<'_>| match operand(n) {
        // The scope itself would double with each level.
        this if this.kind() == "this_expression" => {
            Some(this_receiver(Some(this), src, cur_type, scope))
                .filter(|r| !matches!(r, ReceiverExpr::Either(..)))
        }
        n => parse_receiver(n, src),
    };
    let known = |of: Option<Node<'_>>| of.and_then(read).unwrap_or(ReceiverExpr::Unknown);
    let made = |t: &str| ReceiverExpr::Constructed(t.to_string());
    let same_this =
        |n: Node<'_>| operand(n).kind() == "this_expression" && named(operand(n)).is_empty();
    let inner = match (name, on) {
        ("apply" | "run" | "runCatching", Some(n)) if same_this(n) => return scope.cloned(),
        ("apply" | "run" | "runCatching", Some(_)) => known(on),
        ("with", None) => known(
            args.and_then(|a| a.named_child(0))
                .map(|a| a.named_child(0).unwrap_or(a)),
        ),
        ("buildString", None) => made("StringBuilder"),
        ("buildList", None) => made("MutableList"),
        ("buildSet", None) => made("MutableSet"),
        ("buildMap", None) => made("MutableMap"),
        ("run" | "apply", None) => return scope.cloned(),
        // What the callee's declaration says, when the query reads it, of the parameter of that
        // name (`class`), of that place (`arg_count` - 1) or else of the last one.
        _ => ReceiverExpr::Lookup {
            receiver: (on.filter(|n| !same_this(*n))).map(|n| Arc::new(known(Some(n)))),
            method: name.to_string(),
            arg_count: arg.map_or(0, |(i, _)| i + 1),
            class: (arg.map(|(_, a)| a).filter(|a| a.named_child_count() > 1))
                .and_then(|a| a.named_child(0))
                .map_or_else(String::new, |n| node_text(n, src).to_string()),
        },
    };
    // A builder in a builder of the same name says nothing new.
    if let (Some(s), ReceiverExpr::Lookup { .. }) = (scope, &inner)
        && matches!(&**s, ReceiverExpr::Either(first, _) if **first == inner)
    {
        return scope.cloned();
    }
    Some(implicit_receiver(inner, scope))
}

/// The receiver of an unqualified call, or of one on a written `this`.
fn this_receiver(
    this: Option<Node<'_>>,
    src: &[u8],
    cur_type: Option<&str>,
    scope: Option<&Arc<ReceiverExpr>>,
) -> ReceiverExpr {
    // `this@Screen`: the class of that name, whatever lambda it is written in.
    let label = this
        .and_then(|t| t.named_child(0))
        .map(|l| node_text(l, src));
    match (label, scope.map(|s| &**s)) {
        (Some(l), _) if cur_type == Some(l) => ReceiverExpr::This,
        (Some(l), _) if l.starts_with(char::is_uppercase) => ReceiverExpr::Cast(l.to_string()),
        (_, None) => ReceiverExpr::This,
        // `this@run`: which of several receivers has the label is not read.
        (Some(_), Some(ReceiverExpr::Either(_, around)))
            if !matches!(**around, ReceiverExpr::This) =>
        {
            ReceiverExpr::Unknown
        }
        (_, Some(ReceiverExpr::Either(inner, _)))
            if this.is_some() && !matches!(**inner, ReceiverExpr::Lookup { .. }) =>
        {
            (**inner).clone()
        }
        (_, Some(s)) => s.clone(),
    }
}

/// The part of a member chain that names types (`a.Outer.Inner` of `a.Outer.Inner.make`), and
/// whether the chain is a class literal; `None` for a chain that names none.
fn type_chain<'a>(node: Node<'_>, src: &'a [u8]) -> Option<(&'a str, bool)> {
    let mut links = Vec::new();
    let mut head = node;
    while head.kind() == "navigation_expression" {
        links.push(head.named_child(1)?);
        head = head.named_child(0)?;
    }
    if head.kind() != "identifier" {
        return None;
    }
    links.push(head);
    let last = (links.iter()).find(|l| node_text(**l, src).starts_with(char::is_uppercase))?;
    let raw = src.get(head.start_byte()..last.end_byte())?;
    let class = links.first().is_some_and(|l| node_text(*l, src) == "class");
    Some((std::str::from_utf8(raw).ok()?, class))
}

fn type_use_reason(node: Node<'_>) -> &'static str {
    let mut up = node.parent();
    while let Some(p) = up {
        return match p.kind() {
            "nullable_type"
            | "parenthesized_type"
            | "constructor_invocation"
            | "delegation_specifier"
            | "explicit_delegation" => {
                up = p.parent();
                continue;
            }
            "is_expression" | "type_test" => "is",
            "as_expression" => "cast",
            "catch_block" => "catch",
            "type_projection" | "type_arguments" => "type argument",
            "type_parameter" | "type_constraint" => "bound",
            "delegation_specifiers" => "implements",
            "type_alias" => "typealias",
            "annotation" => "annotation",
            _ => "type",
        };
    }
    "type"
}

fn push_type_use(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    reason: &'static str,
    facts: &mut FileFacts,
) {
    let raw = node_text(node, src);
    let raw = raw.split(['<', '?']).next().unwrap_or(raw).trim();
    push_type_name(raw, node, cur_type, cur_sym, reason, facts);
}

fn push_type_name(
    raw: &str,
    node: Node<'_>,
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    reason: &'static str,
    facts: &mut FileFacts,
) {
    let enclosing = cur_sym
        .and_then(|i| facts.symbols.get(i))
        .map(SymbolDef::qualified_name)
        .or_else(|| cur_type.map(str::to_string))
        .unwrap_or_else(|| "<top-level>".to_string());
    facts.type_uses.push(TypeUse {
        raw: raw.to_string(),
        line: node.start_position().row + 1,
        enclosing,
        reason,
    });
}

fn extract_ctor_fields(
    ctor: Node<'_>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
    fields: &mut Vec<FieldDef>,
) {
    let params = named(ctor)
        .into_iter()
        .filter(|c| c.kind() == "class_parameters")
        .flat_map(named);
    for param in params.filter(|p| p.kind() == "class_parameter") {
        let (name, type_ref, _) = ctor_param(param, src, type_bounds);
        if let Some(name) = name {
            fields.push(FieldDef {
                init: None,
                name,
                type_ref,
                span: node_span(param),
            });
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
    for child in params.named_children(&mut cursor) {
        if child.kind() != "parameter" {
            continue;
        }
        let mut name = String::new();
        let mut tr = None;
        let mut pcur = child.walk();
        for sub in child.named_children(&mut pcur) {
            match sub.kind() {
                "identifier" if name.is_empty() => name = node_text(sub, src).to_string(),
                "user_type" | "nullable_type" | "function_type" => {
                    tr = Some(resolve_bounded_type_ref(node_text(sub, src), type_bounds))
                }
                _ => {}
            }
        }
        out.push(ParamDef {
            mode: "",
            name,
            type_ref: tr,
            is_variadic: false,
            is_optional: false,
        });
    }
    out
}

fn parse_property_decl<'a>(
    node: Node<'a>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
) -> Option<(String, Option<TypeRef>, Option<Node<'a>>)> {
    let mut name = None;
    let mut tr = None;
    let mut val = None;
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "variable_declaration" {
            let mut vc = child.walk();
            for sub in child.named_children(&mut vc) {
                match sub.kind() {
                    "identifier" if name.is_none() => name = Some(node_text(sub, src).to_string()),
                    "user_type" | "nullable_type" | "function_type" => {
                        tr = Some(resolve_bounded_type_ref(node_text(sub, src), type_bounds))
                    }
                    _ => {}
                }
            }
        } else if child.kind() != "modifiers" {
            val = Some(child);
        }
    }
    Some((name?, tr, val))
}

fn extract_call(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    scope: Option<&Arc<ReceiverExpr>>,
    facts: &mut FileFacts,
) {
    let Some(callee) = node.named_child(0) else {
        return;
    };
    let callee = operand(callee);
    let (callee_name, receiver, line) = match callee.kind() {
        "navigation_expression" => {
            let obj = callee.named_child(0);
            let prop = callee.named_child(1);
            let Some(prop_node) = prop else { return };
            let receiver = match obj.map(operand).filter(|o| o.kind() == "this_expression") {
                Some(this) => Some(this_receiver(Some(this), src, cur_type, scope)),
                None => obj.and_then(|o| parse_receiver(o, src)),
            };
            (
                node_text(prop_node, src)
                    .trim_start_matches('.')
                    .to_string(),
                receiver,
                prop_node.start_position().row + 1,
            )
        }
        "identifier" => (
            node_text(callee, src).to_string(),
            cur_type.map(|_| this_receiver(None, src, cur_type, scope)),
            callee.start_position().row + 1,
        ),
        _ => return,
    };

    let args = find_value_args(node)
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

/// What a call or a member access applies to.
fn operand(node: Node<'_>) -> Node<'_> {
    unwrap_parens(past_prefix(node))
}

fn find_value_args(call: Node<'_>) -> Option<Node<'_>> {
    let mut cursor = call.walk();
    call.named_children(&mut cursor)
        .find(|c| c.kind() == "value_arguments")
}

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_parens(node);
    match node.kind() {
        "call_expression" => {
            let callee = unwrap_parens(node.named_child(0)?);
            let arg_count = named_child_count(find_value_args(node));
            match callee.kind() {
                "navigation_expression" => Some(TypeSource::CallReturn {
                    receiver: callee.named_child(0).and_then(|o| parse_receiver(o, src)),
                    method: node_text(callee.named_child(1)?, src)
                        .trim_start_matches('.')
                        .to_string(),
                    arg_count,
                }),
                "identifier" => {
                    let name = node_text(callee, src);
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
        "navigation_expression" => Some(TypeSource::FieldAccess {
            receiver: parse_receiver(node.named_child(0)?, src)?,
            field: node_text(node.named_child(1)?, src)
                .trim_start_matches('.')
                .to_string(),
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
    let node = operand(node);
    match node.kind() {
        "this_expression" => Some(ReceiverExpr::This),
        "identifier" => Some(ReceiverExpr::Ident(node_text(node, src).to_string())),
        "navigation_expression" => {
            let mut chain = Vec::new();
            collect_chain(node, src, &mut chain);
            (!chain.is_empty()).then_some(ReceiverExpr::FieldChain(chain))
        }
        "call_expression" => {
            let callee = operand(node.named_child(0)?);
            let arg_count = named_child_count(find_value_args(node));
            match callee.kind() {
                "navigation_expression" => Some(ReceiverExpr::CallChain {
                    receiver: callee
                        .named_child(0)
                        .and_then(|o| parse_receiver(o, src))
                        .map(Arc::new),
                    method: node_text(callee.named_child(1)?, src)
                        .trim_start_matches('.')
                        .to_string(),
                    arg_count,
                }),
                "identifier" => {
                    let name = node_text(callee, src);
                    if name.chars().next().is_some_and(|c| c.is_uppercase()) {
                        Some(ReceiverExpr::Constructed(name.to_string()))
                    } else {
                        Some(ReceiverExpr::CallChain {
                            receiver: None,
                            method: name.to_string(),
                            arg_count,
                        })
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn collect_chain(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let node = operand(node);
    match node.kind() {
        "this_expression" => out.push("this".to_string()),
        "identifier" => out.push(node_text(node, src).to_string()),
        "navigation_expression" => {
            if let Some(a) = node.named_child(0) {
                collect_chain(a, src, out);
            }
            if let Some(b) = node.named_child(1) {
                out.push(node_text(b, src).trim_start_matches('.').to_string());
            }
        }
        _ => {}
    }
}

fn parse_args(args_node: Node<'_>, src: &[u8]) -> Vec<ArgExpr> {
    let mut out = Vec::new();
    let mut cursor = args_node.walk();
    for child in args_node.named_children(&mut cursor) {
        let inner = if child.kind() == "value_argument" {
            child.named_child(0).unwrap_or(child)
        } else {
            child
        };
        let arg = unwrap_parens(inner);
        let parsed = match arg.kind() {
            "identifier" => ArgExpr::Ident(node_text(arg, src).to_string()),
            "call_expression" => arg
                .named_child(0)
                .and_then(|c| {
                    if c.kind() == "identifier" {
                        let name = node_text(c, src);
                        if name.chars().next().is_some_and(|ch| ch.is_uppercase()) {
                            return Some(ArgExpr::Constructed(name.to_string()));
                        }
                    }
                    None
                })
                .unwrap_or(ArgExpr::Unknown),
            _ => parse_literal(arg).map_or(ArgExpr::Unknown, ArgExpr::Literal),
        };
        out.push(parsed);
    }
    out
}

fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    match node.kind() {
        "integer_literal" | "long_literal" => Some(PrimitiveType::Int),
        "real_literal" => Some(PrimitiveType::Float),
        "string_literal" => Some(PrimitiveType::String),
        "boolean_literal" => Some(PrimitiveType::Bool),
        "character_literal" => Some(PrimitiveType::Char),
        "null_literal" => Some(PrimitiveType::Null),
        _ => None,
    }
}
