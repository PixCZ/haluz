use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use tree_sitter::{Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, Decl, FieldDef, FileFacts, Import, LangId, LocalBinding, MOD_NO_BODY,
    MOD_PRIVATE, MOD_PROTECTED, MOD_PUBLIC, MOD_STATIC, MODULE_VALUE, ParamDef, PrimitiveType,
    RETURN_LOCAL, ReceiverExpr, Span, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef,
    TypeSource, normalize_type_name, ts_union_members,
};
use crate::lang::web::{
    compact_ws, extract_angular_decorator, extract_class_values, extract_returned_locals,
    is_component, is_test_hook_attr, pascal_case,
};
use crate::lang::{
    NESTED_FN_KINDS, bind_typed_params, body_returns, bound_in, branch_region, call_at,
    callback_param_locals, compact_signature, constructor_call, decl_type_params,
    element_lambda_locals, field_chain, find_enclosing_scope, memo_receiver, method_ref, named,
    named_child_count, node_span, node_text, parse_literal, project_element, read_args, reassign,
    top_level_scope, unwrap_parens, written_params, written_type, written_type_args,
};
use crate::text::is_ident_dollar;

/// Marks an [`Import`] made by `import X = N.m`: the rest of `module_path` is the namespace `N`.
pub const TS_NAMESPACE: &str = "namespace ";

pub(super) fn extract(tree: &Tree, source: &[u8], facts: &mut FileFacts) {
    walk(tree.root_node(), source, None, None, facts);
    drop_bound_refs(tree.root_node(), source, facts);
    late_values(tree.root_node(), source, facts);
    name_computed_calls(tree.root_node(), source, facts);
    extract_returned_locals(tree.root_node(), source, facts);
}

pub(super) fn walk(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    // Closure params hide same-named module-level variables. Registered one byte early so a
    // typed binding for the same param (callback/element) at the closure start wins.
    if matches!(node.kind(), "arrow_function" | "function_expression") {
        let mut names = Vec::new();
        if let Some(p) = node.child_by_field_name("parameter") {
            pattern_names(p, src, &mut names);
        }
        if let Some(params) = node.child_by_field_name("parameters") {
            for p in named(params) {
                pattern_names(
                    p.child_by_field_name("pattern").unwrap_or(p),
                    src,
                    &mut names,
                );
            }
        }
        for name in names {
            let binding = LocalBinding::new(
                name,
                node.start_byte().saturating_sub(1),
                node_span(node),
                TypeSource::Opaque,
            );
            match cur_sym {
                Some(sym_idx) => facts.symbols[sym_idx].locals.push(binding),
                None => facts.top_locals.push(binding),
            }
        }
    }
    // `export default new UserApi()`: what a default import (`import api from './userApi'`)
    // reads, under the name `default`.
    if node.kind() == "export_statement"
        && cur_sym.is_none()
        && let Some(val) = node.child_by_field_name("value")
        && let Some(source) = infer_expr_source(val, src)
    {
        facts.top_locals.push(LocalBinding::new(
            "default",
            node.start_byte(),
            node_span(node.parent().unwrap_or(node)),
            source,
        ));
    }
    module_value(node, src, cur_sym, facts);
    extract_class_values(node, src, cur_type, cur_sym, facts);
    // `export default X` / `export default class X`: `default` names the local declaration;
    // an anonymous value (`export default { .. }`) is exported under `default` itself, which
    // says that the module has a default export.
    if node.kind() == "export_statement"
        && (0..node.child_count()).any(|i| node.child(i).is_some_and(|c| c.kind() == "default"))
    {
        let local = node
            .child_by_field_name("declaration")
            .and_then(|d| d.child_by_field_name("name"))
            .or_else(|| {
                node.child_by_field_name("value")
                    .filter(|v| v.kind() == "identifier")
            });
        let local = local.map_or("default", |l| node_text(l, src));
        (facts.generics.ts_exports).push(("default".to_string(), local.to_string()));
    }
    // `export function g`, `export const a = ..`: the module exports the name it declares; inside
    // a namespace the file exports nothing by it.
    if node.kind() == "export_statement"
        && node.parent().is_none_or(|p| p.kind() != "statement_block")
        && !(0..node.child_count()).any(|i| node.child(i).is_some_and(|c| c.kind() == "default"))
        && let Some(mut d) = node.child_by_field_name("declaration")
    {
        if d.kind() == "ambient_declaration"
            && let Some(inner) = d.named_child(0)
        {
            d = inner;
        }
        let mut names = Vec::new();
        if let Some(n) = d.child_by_field_name("name") {
            names.push(node_text(n, src).to_string());
        } else {
            for i in 0..d.named_child_count() as u32 {
                if let Some(v) = d.named_child(i)
                    && v.kind() == "variable_declarator"
                    && let Some(n) = v.child_by_field_name("name")
                    && n.kind() == "identifier"
                {
                    names.push(node_text(n, src).to_string());
                }
            }
        }
        for n in names {
            let pair = (n.clone(), n);
            if !facts.generics.ts_exports.contains(&pair) {
                facts.generics.ts_exports.push(pair);
            }
        }
    }
    // TS `declare module "./m" { .. }`: record the specifier and block byte range.
    if facts.lang == LangId::TypeScript
        && node.kind() == "module"
        && let Some(name) = node
            .child_by_field_name("name")
            .filter(|n| n.kind() == "string")
        && let Some(body) = node.child_by_field_name("body")
    {
        let spec = node_text(name, src)
            .trim()
            .trim_matches(|c| c == '"' || c == '\'')
            .to_string();
        facts
            .generics
            .ts_augments
            .push((spec, body.start_byte(), body.end_byte()));
    }
    if node.kind() == "ambient_declaration"
        && (0..node.child_count()).any(|i| node.child(i).is_some_and(|c| c.kind() == "global"))
    {
        (facts.generics.ts_augments).push((
            "global".to_string(),
            node.start_byte(),
            node.end_byte(),
        ));
    }
    // `parent()` descends from the root: asked last, of the few literals it matters for.
    if cur_sym.is_none()
        && node.kind() == "object"
        && (has_fn_member(node, src) || is_component(&facts.path))
        && let Some(wrapped) = default_object(node, src)
        && let Some(name) = file_type(node, src, facts)
    {
        // As `const api = { .. }; export default api`.
        let mut root = node;
        while let Some(p) = root.parent() {
            root = p;
        }
        facts.top_locals.push(LocalBinding::new(
            name.clone(),
            node.start_byte(),
            node_span(root),
            TypeSource::Constructed(name.clone()),
        ));
        for (_, l) in (facts.generics.ts_exports.iter_mut()).filter(|(e, _)| e == "default") {
            l.clone_from(&name);
        }
        let options =
            wrapped || is_component(&facts.path) || option(node, "methods", src).is_some();
        match options {
            true => walk_component(node, &name, src, facts),
            false => walk_const_object(node, &name, src, None, facts),
        }
        return;
    }
    match node.kind() {
        "import_statement" => {
            whole_imports(node, src, facts);
            extract_imports(
                node,
                src,
                &mut facts.imports,
                facts.lang == LangId::TypeScript,
            );
            return;
        }
        // `import X = N.Inner`: an alias of a namespace member, bound like an import.
        "import_alias" if facts.lang == LangId::TypeScript => {
            if let [local, target] = named(node)[..]
                && let (Some(of), Some(name)) = (
                    target.child_by_field_name("object"),
                    target.child_by_field_name("property"),
                )
            {
                facts.imports.push(Import::new(
                    node_text(local, src),
                    node_text(name, src),
                    format!("{TS_NAMESPACE}{}", node_text(of, src)),
                ));
            }
            return;
        }
        // `export { Hono as HonoBase }`: importers see `HonoBase`, an alias of the local class.
        "export_specifier" => {
            let name = node.child_by_field_name("name").map(|n| node_text(n, src));
            if let Some(name) = name {
                let exported = node
                    .child_by_field_name("alias")
                    .map_or(name, |a| node_text(a, src));
                facts
                    .generics
                    .ts_exports
                    .push((exported.to_string(), name.to_string()));
            }
            if let (Some(name), Some(alias)) = (name, node.child_by_field_name("alias"))
                && name.starts_with(char::is_uppercase)
            {
                facts.types.push(TypeDef {
                    name: node_text(alias, src).to_string(),
                    kind: TypeKind::TypeAlias,
                    supertypes: vec![name.to_string()],
                    span: node_span(node),
                    ..Default::default()
                });
            }
            return;
        }
        // `export { RATE } from './calc'`, `export * from './calc'`: the module passes them on.
        "export_statement" if node.child_by_field_name("source").is_some() => {
            let before = facts.imports.len();
            extract_imports(
                node,
                src,
                &mut facts.imports,
                facts.lang == LangId::TypeScript,
            );
            let passed = facts.imports[before..].iter().map(|i| &i.local_name);
            (facts.generics.ts_exports)
                .extend(passed.filter(|n| *n != "*").map(|n| (n.clone(), n.clone())));
            return;
        }
        "class_declaration"
        | "abstract_class_declaration"
        | "interface_declaration"
        | "type_alias_declaration"
        | "enum_declaration"
        | "class"
            if node.kind() != "class" || class_expr_name(node, src).is_some() =>
        {
            let named_type = (node.child_by_field_name("name"))
                .filter(|_| node.kind() != "class")
                .map(|n| node_text(n, src).to_string());
            let Some(type_name) = named_type.or_else(|| class_expr_name(node, src)) else {
                return;
            };
            // `type Handler = (c: Context) => void`: remembered for callback parameter typing,
            // as are aliases of aliases (`type H = Handler<E> | Middleware<E>`) that lead to one.
            if node.kind() == "type_alias_declaration"
                && let Some(value) = node.child_by_field_name("value")
                && (value.kind() != "object_type"
                    || named(value).into_iter().any(|c| {
                        c.kind() == "mapped_type_clause"
                            || (c.kind() == "index_signature"
                                && (named(c).iter()).any(|g| g.kind() == "mapped_type_clause"))
                    }))
            {
                facts
                    .fn_aliases
                    .push((type_name.clone(), node_text(value, src).to_string()));
            }
            let kind = match node.kind() {
                "interface_declaration" => TypeKind::Interface,
                "type_alias_declaration" => TypeKind::TypeAlias,
                "enum_declaration" => TypeKind::Enum,
                _ => TypeKind::Class,
            };

            // `class Svc<T>`: positions of its parameters, for `Svc<Logger>`'s `dep: T`.
            let tps = node
                .child_by_field_name("type_parameters")
                .map(named)
                .unwrap_or_default();
            let mut params = Vec::new();
            for p in tps {
                let Some(n) = p.child_by_field_name("name") else {
                    continue;
                };
                let pname = node_text(n, src).to_string();
                let text = |f: &str| {
                    let v = p.child_by_field_name(f)?;
                    Some(node_text(v.named_child(0).unwrap_or(v), src).to_string())
                };
                facts.generics.ts_params.push((
                    node.start_byte(),
                    pname.clone(),
                    text("constraint"),
                    text("value"),
                ));
                params.push(pname);
            }
            if !params.is_empty() {
                facts.generics.params.push((type_name.clone(), params));
            }
            let mut supertypes = Vec::new();
            let mut fields = Vec::new();
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if matches!(
                    child.kind(),
                    "class_heritage"
                        | "extends_clause"
                        | "extends_type_clause"
                        | "implements_clause"
                ) {
                    collect_heritage(child, src, &mut supertypes);
                    let mut texts = Vec::new();
                    heritage_texts(child, src, &mut texts);
                    let at = node.start_byte();
                    (facts.generics.ts_heritage).extend(texts.into_iter().map(|t| (at, t)));
                }
            }

            // `type T = { m(): void }` keeps its members under `value`, not `body`.
            let body = node.child_by_field_name("body").or_else(|| {
                node.child_by_field_name("value")
                    .filter(|v| v.kind() == "object_type")
            });
            if let Some(body) = body {
                let mut bcursor = body.walk();
                for member in body.named_children(&mut bcursor) {
                    match member.kind() {
                        "public_field_definition" | "field_definition" | "property_signature" => {
                            // JavaScript's `field_definition` names it `property`.
                            let fname = member.child_by_field_name("name");
                            if let Some(fname) =
                                fname.or_else(|| member.child_by_field_name("property"))
                            {
                                let value = member.child_by_field_name("value");
                                let ann = member.child_by_field_name("type");
                                // `scene: App["scene"]`: the type of `App`'s field.
                                if let Some(init) = ann.and_then(|t| indexed_access(t, src)) {
                                    fields.push(FieldDef {
                                        written: None,
                                        init: Some(init),
                                        name: node_text(fname, src).to_string(),
                                        type_ref: None,
                                        span: node_span(member),
                                    });
                                    continue;
                                }
                                let type_ref = ann
                                    .map(|t| TypeRef::from_raw(strip_type_colon(node_text(t, src))))
                                    .or_else(|| value.and_then(|v| constructed_type(v, src)));
                                fields.push(FieldDef {
                                    written: None,
                                    // Kept with an inferred `type_ref` too: a later assignment of
                                    // another value makes the field's type unknown.
                                    init: value
                                        .filter(|_| ann.is_none())
                                        .and_then(|v| infer_expr_source(v, src)),
                                    name: node_text(fname, src).to_string(),
                                    type_ref,
                                    span: node_span(member),
                                });
                            }
                        }
                        // `Red = "r"` / `Green` enum members.
                        "enum_assignment" | "property_identifier" => {
                            let n = member.child_by_field_name("name").unwrap_or(member);
                            fields.push(FieldDef::new(
                                node_text(n, src),
                                Some(TypeRef::from_raw(&type_name)),
                                node_span(member),
                            ));
                        }
                        // `get self(): Storage`: read like a field.
                        "method_definition" if is_accessor(member, "get") => {
                            if let Some(n) = member.child_by_field_name("name") {
                                fields.push(FieldDef {
                                    written: None,
                                    // `get log() { return this.s.get(); }`: typed by its return.
                                    init: member
                                        .child_by_field_name("body")
                                        .and_then(|b| body_return(b, src))
                                        .map(|(_, s)| s),
                                    name: node_text(n, src).to_string(),
                                    type_ref: member.child_by_field_name("return_type").map(|t| {
                                        TypeRef::from_raw(strip_type_colon(node_text(t, src)))
                                    }),
                                    span: node_span(member),
                                });
                            }
                        }
                        "method_definition" => {
                            let is_ctor = member
                                .child_by_field_name("name")
                                .is_some_and(|n| node_text(n, src) == "constructor");
                            if is_ctor
                                && let Some(params) = member.child_by_field_name("parameters")
                            {
                                collect_ctor_prop_fields(params, src, &mut fields);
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
                ..Default::default()
            });

            if let Some(body) = body {
                let mut bcursor = body.walk();
                for child in body.named_children(&mut bcursor) {
                    walk(child, src, Some(&type_name), None, facts);
                }
            }
            return;
        }
        "method_definition"
        | "function_declaration"
        | "generator_function_declaration"
        | "function_signature"
        | "method_signature"
        | "abstract_method_signature"
        | "call_signature"
        | "construct_signature" => {
            // `interface Handler { (path: string, h: H): void }`: a call of a value of the
            // interface, named after it.
            let name = match node.child_by_field_name("name") {
                Some(n) => node_text(n, src),
                None if node.kind() == "call_signature" => match cur_type {
                    Some(t) => t,
                    None => return,
                },
                None if node.kind() == "construct_signature"
                    && facts.lang == LangId::TypeScript
                    && cur_type.is_some() =>
                {
                    "new"
                }
                None => return,
            }
            .to_string();
            let kind = if name == "constructor" {
                SymbolKind::Constructor
            } else if is_accessor(node, "get")
                || (facts.lang == LangId::TypeScript && is_accessor(node, "set"))
            {
                // A getter (or TS setter) is read like a field (see the type's `fields`).
                SymbolKind::Variable
            } else if matches!(
                node.kind(),
                "function_declaration" | "generator_function_declaration" | "function_signature"
            ) {
                SymbolKind::Function
            } else {
                SymbolKind::Method
            };
            let return_type = if kind == SymbolKind::Constructor {
                cur_type.map(TypeRef::from_raw)
            } else {
                let field = if node.kind() == "construct_signature" {
                    "type"
                } else {
                    "return_type"
                };
                node.child_by_field_name(field)
                    .map(|t| TypeRef::from_raw(strip_type_colon(node_text(t, src))))
            };
            let params = node
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src))
                .unwrap_or_default();
            let body = node.child_by_field_name("body");
            let sig = compact_signature(src, node, body.map(|b| b.start_byte()));
            let bodiless = if body.is_none() { MOD_NO_BODY } else { 0 };
            let decl = Decl {
                modifiers: exported(node, src) | bodiless | member_modifiers(node, src),
                type_params: decl_type_params(node.child_by_field_name("type_parameters"), src),
                written_params: written_ts_params(node, src),
                ..Decl::default()
            };
            let sym_idx = facts.symbols.len();
            let mut locals = node
                .child_by_field_name("parameters")
                .map_or_else(Vec::new, |p| {
                    destructured_param_locals(p, src, node.start_byte(), node_span(node))
                });
            locals.extend(return_local(return_type.is_none(), body, node, src));
            locals.extend(given_params(node, src));
            facts.symbols.push(SymbolDef {
                name,
                owner_type: cur_type.map(str::to_string),
                trait_name: None,
                kind,
                params,
                return_type,
                signature: sig,
                span: node_span(node),
                locals,
                decl,
            });
            if let Some(p) = node.child_by_field_name("parameters") {
                walk_defaults(p, src, cur_type, Some(sym_idx), facts);
            }
            if let Some(b) = body {
                walk(b, src, cur_type, Some(sym_idx), facts);
            }
            return;
        }
        // `private open = (x: X) => {...}` in a class, `{ perform: (a) => {...} }` at top level:
        // a named function whose calls should not count as `<top-level>`.
        "public_field_definition" | "field_definition" | "pair"
            if cur_sym.is_none()
                && (cur_type.is_some() || node.kind() == "pair")
                && node.child_by_field_name("value").is_some_and(is_fn_value) =>
        {
            let (Some(name_node), Some(val)) = (
                // JavaScript's `field_definition` names it `property`.
                (["key", "name", "property"].iter()).find_map(|f| node.child_by_field_name(f)),
                node.child_by_field_name("value"),
            ) else {
                return;
            };
            let owner =
                cur_type.filter(|_| node.kind() != "pair" || is_const_object_member(node, src));
            let name = node_text(name_node, src).trim_matches(['\'', '"']);
            function_member(node, name, val, src, (owner, cur_type), facts);
            return;
        }
        // Decorators on a class: `@Injectable()` is attributed to the decorated class.
        "decorator" if cur_type.is_none() => {
            let class = node.parent().and_then(|p| match p.kind() {
                "export_statement" => p.child_by_field_name("declaration"),
                _ => Some(p),
            });
            let name = class
                .filter(|c| c.kind().contains("class"))
                .and_then(|c| c.child_by_field_name("name"))
                .map(|n| node_text(n, src).to_string());
            bare_decorator_call(node, src, name.as_deref(), cur_sym, facts);
            if let Some(class) = name.as_deref() {
                extract_angular_decorator(node, src, class, facts);
            }
            for child in named(node) {
                walk(child, src, name.as_deref(), cur_sym, facts);
            }
            return;
        }
        "decorator" => {
            bare_decorator_call(node, src, cur_type, cur_sym, facts);
        }
        "assignment_expression" => {
            if let Some(left) = node.child_by_field_name("left")
                && let Some(right) = node.child_by_field_name("right")
                && let Some(proto_owner) = extract_prototype_owner(left, src)
            {
                let function = is_fn_value(right);
                if let Some(name) = left.child_by_field_name("property").filter(|_| function) {
                    let (name, owner) = (node_text(name, src), Some(proto_owner.as_str()));
                    function_member(node, name, right, src, (owner, owner), facts);
                    return;
                }
                walk(right, src, Some(&proto_owner), cur_sym, facts);
                return;
            }
            // `exports.f = function`, `app.use = function`, `module.exports = function f`.
            if let (None, Some(left), Some(right)) = (
                cur_sym,
                node.child_by_field_name("left"),
                node.child_by_field_name("right")
                    .filter(|r| is_fn_value(*r)),
            ) {
                let object = left.child_by_field_name("object");
                let member = (left.child_by_field_name("property"))
                    .zip(object)
                    .filter(|_| {
                        left.kind() == "member_expression" && !is_module_exports(left, src)
                    });
                if let Some((name, object)) = member {
                    let name = node_text(name, src);
                    if is_module_exports(object, src) {
                        function_member(node, name, right, src, (None, cur_type), facts);
                        return;
                    }
                    if object.kind() == "identifier" {
                        let owner = Some(node_text(object, src));
                        let idx = facts.symbols.len();
                        function_member(node, name, right, src, (owner, owner), facts);
                        if let Some(s) = facts.symbols.get_mut(idx) {
                            s.decl.modifiers |= MOD_STATIC;
                        }
                        return;
                    }
                } else if is_module_exports(left, src)
                    && let Some(name) = right.child_by_field_name("name")
                {
                    let name = node_text(name, src);
                    function_member(node, name, right, src, (None, cur_type), facts);
                    return;
                }
            }
            if let Some(v) = node.child_by_field_name("right") {
                let export = node.child_by_field_name("left").is_some_and(|l| {
                    is_module_exports(l, src)
                        || (l.child_by_field_name("object"))
                            .is_some_and(|o| is_module_exports(o, src))
                });
                value_ref(v, !export, src, cur_type, cur_sym, facts);
            }
            if let (Some(sym_idx), Some(left), Some(right)) = (
                cur_sym,
                node.child_by_field_name("left"),
                node.child_by_field_name("right"),
            ) && left.kind() == "identifier"
            {
                let name = node_text(left, src);
                if facts.lang != LangId::TypeScript
                    || !narrow_union_assignment(facts, sym_idx, node, name, right, src)
                {
                    let source = infer_expr_source(right, src).unwrap_or(TypeSource::Opaque);
                    reassign(facts, sym_idx, node, name, source);
                }
            }
            // `this.store = new Storage()`, `this.svc = svc` (a typed parameter), `this.svc =
            // inject(Svc)`: an untyped field gets the assigned type. Other initializers are read
            // in the class, so only those that do not name a local of this method count.
            if let (Some(owner), Some(left), Some(right)) = (
                cur_type,
                node.child_by_field_name("left"),
                node.child_by_field_name("right"),
            ) && left.kind() == "member_expression"
                && left.child_by_field_name("object").map(|o| o.kind()) == Some("this")
                && let Some(prop) = left.child_by_field_name("property")
            {
                let param = (right.kind() == "identifier")
                    .then(|| cur_sym.and_then(|i| facts.symbols.get(i)))
                    .flatten()
                    .and_then(|s| s.params.iter().find(|p| p.name == node_text(right, src)))
                    .and_then(|p| p.type_ref.clone());
                let constructed = constructed_type(right, src);
                let source = match (&constructed, &param) {
                    (Some(tr), _) => TypeSource::Constructed(tr.raw.clone()),
                    (None, Some(tr)) => TypeSource::Explicit(tr.clone()),
                    _ => infer_expr_source(right, src)
                        .filter(class_scoped)
                        .unwrap_or(TypeSource::Opaque),
                };
                let type_ref = constructed.or(param);
                let name = node_text(prop, src);
                // Every value an unannotated field is given counts (`init` keeps them, besides
                // the `type_ref` of a single created one); an annotated field keeps its type.
                if !source.is_null()
                    && let Some(td) = facts.types.iter_mut().rev().find(|t| t.name == owner)
                {
                    match td.fields.iter_mut().find(|f| f.name == name) {
                        Some(f) if f.type_ref.is_some() && f.init.is_none() => {}
                        // TypeScript: a declared field is of its initializer's type.
                        Some(f)
                            if facts.lang == LangId::TypeScript
                                && f.init.as_ref().is_some_and(|i| {
                                    !i.is_null() && !matches!(i, TypeSource::Opaque)
                                })
                                && !src[f.span.start_byte..].starts_with(b"this") => {}
                        Some(f) => {
                            let first = f.init.as_ref().is_none_or(TypeSource::is_null);
                            let all = TypeSource::either(
                                f.init
                                    .take()
                                    .unwrap_or(TypeSource::Literal(PrimitiveType::Null)),
                                source,
                            );
                            if first {
                                f.type_ref = type_ref;
                            } else if matches!(all, TypeSource::OneOf(_)) {
                                f.type_ref = None;
                            }
                            f.init = Some(all);
                        }
                        None => td.fields.push(FieldDef {
                            written: None,
                            init: Some(source),
                            name: name.to_string(),
                            type_ref,
                            span: node_span(node),
                        }),
                    }
                }
            }
        }
        "arrow_function" | "function_expression" => {
            let given = given_params(node, src);
            match cur_sym {
                Some(i) => facts.symbols[i].locals.extend(given),
                None => facts.top_locals.extend(given),
            }
            if let Some(sym_idx) = cur_sym {
                let scope_span = node_span(node);
                let decl_byte = node.start_byte();
                if let Some(params_node) = node.child_by_field_name("parameters") {
                    let destructured =
                        destructured_param_locals(params_node, src, decl_byte, scope_span);
                    facts.symbols[sym_idx].locals.extend(destructured);
                    let params = extract_params(params_node, src);
                    bind_typed_params(node, params, &mut facts.symbols[sym_idx].locals);
                }
            }
        }
        "lexical_declaration" | "variable_declaration" => {
            extract_var_decls(node, src, cur_type, cur_sym, facts);
            if cur_sym.is_none() {
                extract_requires(node, src, facts);
            }
            // Function bodies were walked as their own symbols above; walking them again here
            // would list each call twice, once in the function around.
            for d in named(node) {
                if d.child_by_field_name("value").is_some_and(is_fn_value) {
                    continue;
                }
                if cur_sym.is_none()
                    && let Some((name, obj)) = const_object_literal(node, d, src)
                {
                    walk_const_object(obj, &name, src, cur_type, facts);
                } else {
                    walk(d, src, cur_type, cur_sym, facts);
                }
            }
            return;
        }
        // `for (const s of xs)`: `s` is an element of `xs` (`for ... in` yields keys).
        "for_in_statement" => {
            if let (Some(left), Some(right)) = (
                node.child_by_field_name("left"),
                node.child_by_field_name("right"),
            ) {
                let is_of = (0..node.child_count())
                    .any(|i| node.child(i).is_some_and(|c| c.kind() == "of"));
                let mut push = |name: String, source: TypeSource| {
                    let binding = bound_in(node, name, source);
                    match cur_sym {
                        Some(sym_idx) => facts.symbols[sym_idx].locals.push(binding),
                        None => facts.top_locals.push(binding),
                    }
                };
                if left.kind() == "identifier" {
                    if is_of && let Some(recv) = parse_receiver(right, src) {
                        push(
                            node_text(left, src).to_string(),
                            TypeSource::ElementOf(recv),
                        );
                    }
                } else {
                    // TS `for (const [k, v] of m)`: each non-rest slot reads position `i` of the
                    // iterated value (ECMA-262 §14.7.5.7; `Map` yields `[K, V]` entries).
                    let slots: Vec<(String, TypeSource)> = if facts.lang == LangId::TypeScript
                        && is_of
                        && left.kind() == "array_pattern"
                        && let Some(recv) = parse_receiver(right, src)
                    {
                        array_slots(left, src)
                            .into_iter()
                            .filter(|(_, _, is_rest)| !is_rest)
                            .map(|(i, name, _)| {
                                (
                                    name,
                                    TypeSource::Receiver(ReceiverExpr::Field(
                                        Arc::new(ReceiverExpr::Element(Arc::new(recv.clone()))),
                                        i.to_string(),
                                    )),
                                )
                            })
                            .collect()
                    } else {
                        Vec::new()
                    };
                    let mut names = Vec::new();
                    pattern_names(left, src, &mut names);
                    for name in names {
                        let source = slots
                            .iter()
                            .find(|(n, _)| *n == name)
                            .map_or(TypeSource::Opaque, |(_, s)| s.clone());
                        push(name, source);
                    }
                }
            }
        }
        // `catch (o)` binds `o` with an unknown type.
        "catch_clause" => {
            if let Some(param) = node.child_by_field_name("parameter") {
                let mut names = Vec::new();
                pattern_names(param, src, &mut names);
                for name in names {
                    let binding = bound_in(node, name, TypeSource::Opaque);
                    match cur_sym {
                        Some(sym_idx) => facts.symbols[sym_idx].locals.push(binding),
                        None => facts.top_locals.push(binding),
                    }
                }
            }
        }
        // `if (o instanceof Storage) o.save()`: narrowed inside the consequence.
        "if_statement" => {
            if let (Some(sym_idx), Some(cond), Some(then)) = (
                cur_sym,
                node.child_by_field_name("condition"),
                node.child_by_field_name("consequence"),
            ) && let bin = unwrap_parens(cond)
                && bin.kind() == "binary_expression"
                && bin
                    .child_by_field_name("operator")
                    .is_some_and(|o| o.kind() == "instanceof")
                && let (Some(l), Some(r)) = (
                    bin.child_by_field_name("left"),
                    bin.child_by_field_name("right"),
                )
                && l.kind() == "identifier"
                && matches!(r.kind(), "identifier" | "member_expression")
            {
                facts.symbols[sym_idx].locals.push(LocalBinding::new(
                    node_text(l, src),
                    bin.start_byte(),
                    node_span(then),
                    TypeSource::Explicit(TypeRef::from_raw(node_text(r, src))),
                ));
                // Handbook "instanceof narrowing": the else branch of a declared union loses
                // the tested class. shortcut: no early-return, `typeof` or `!(x instanceof A)`
                // narrowing; upgrade if flow typing matters.
                let (name, tested) = (node_text(l, src), node_text(r, src));
                if facts.lang == LangId::TypeScript
                    && let Some(alt) = node.child_by_field_name("alternative")
                    && let Some((raw, _)) =
                        ts_declared_union(&facts.symbols[sym_idx], name, bin.start_byte())
                {
                    let rest: Vec<String> = ts_union_members(&raw)
                        .into_iter()
                        .filter(|p| normalize_type_name(p) != normalize_type_name(tested))
                        .collect();
                    if !rest.is_empty() {
                        facts.symbols[sym_idx].locals.push(bound_in(
                            alt,
                            name,
                            TypeSource::Explicit(TypeRef::from_raw(&rest.join(" | "))),
                        ));
                    }
                }
            }
        }
        "call_expression" => {
            // TS `(await import("./lib/b")).g()`: the receiver text names a namespace import.
            if facts.lang == LangId::TypeScript
                && let Some(module_path) = dynamic_import_path(node, src)
            {
                facts
                    .imports
                    .push(Import::new(node_text(node, src), "*", module_path));
            }
            extract_call(node, src, cur_type, cur_sym, facts);
            // `xs.forEach(s => s.save())`: `s` is an element of `xs`. Other untyped callback
            // params take the callee's declared type: `withSink(0, s => s.write())`.
            let callee = node
                .child_by_field_name("function")
                .map(call_function)
                .and_then(|f| match f.kind() {
                    "identifier" => Some((node_text(f, src), None)),
                    "member_expression" => f
                        .child_by_field_name("property")
                        .zip(
                            f.child_by_field_name("object")
                                .and_then(|o| parse_receiver(o, src)),
                        )
                        .map(|(p, r)| (node_text(p, src), Some(r))),
                    _ => None,
                });
            if let (Some((method, recv)), Some(args)) =
                (callee, node.child_by_field_name("arguments"))
            {
                let args = named(args);
                for (arg_index, &lambda) in args
                    .iter()
                    .enumerate()
                    .filter(|(_, a)| matches!(a.kind(), "arrow_function" | "function_expression"))
                {
                    let mut typed_locals = Vec::new();
                    let params: Vec<String> = match lambda.child_by_field_name("parameter") {
                        Some(p) => vec![node_text(p, src).to_string()],
                        None => {
                            let extracted = lambda
                                .child_by_field_name("parameters")
                                .map(|p| extract_params(p, src))
                                .unwrap_or_default();
                            for p in &extracted {
                                if let Some(tr) = &p.type_ref
                                    && p.name
                                        .chars()
                                        .next()
                                        .is_some_and(|c| c.is_alphabetic() || c == '_' || c == '$')
                                    && p.name
                                        .chars()
                                        .all(|c| c.is_alphanumeric() || c == '_' || c == '$')
                                {
                                    typed_locals.push(bound_in(
                                        lambda,
                                        p.name.clone(),
                                        TypeSource::Explicit(tr.clone()),
                                    ));
                                }
                            }
                            extracted
                                .into_iter()
                                .map(|p| {
                                    if p.type_ref.is_some() {
                                        String::new()
                                    } else {
                                        p.name
                                    }
                                })
                                .collect()
                        }
                    };
                    let mut locals = if facts.lang == LangId::TypeScript {
                        Vec::new()
                    } else {
                        recv.as_ref().map_or_else(Vec::new, |r| {
                            element_lambda_locals(method, r, lambda, &params)
                        })
                    };
                    if locals.is_empty() {
                        locals = callback_param_locals(
                            recv.as_ref(),
                            method,
                            args.len(),
                            arg_index,
                            lambda,
                            &params,
                        );
                    }
                    locals.extend(typed_locals);
                    // A module-level `app.get('/', (c) => ..)` has no enclosing symbol.
                    match cur_sym {
                        Some(sym_idx) => facts.symbols[sym_idx].locals.extend(locals),
                        None => facts.top_locals.extend(locals),
                    }
                }
            }
            // Callbacks: `arr.map(parseLine)`, `el.on('x', this.onClick)`.
            if let Some(args) = node.child_by_field_name("arguments") {
                for a in named(args) {
                    value_ref(a, true, src, cur_type, cur_sym, facts);
                }
            }
            // `el.on('x', this.onClick.bind(this))`, `save.call(null, x)`.
            if let Some(f) = node.child_by_field_name("function")
                && f.kind() == "member_expression"
                && f.child_by_field_name("property")
                    .is_some_and(|p| matches!(node_text(p, src), "bind" | "call" | "apply"))
                && let Some(of) = f.child_by_field_name("object")
            {
                value_ref(of, true, src, cur_type, cur_sym, facts);
            }
            // `describe(...)`/`test(...)` blocks, also the `it(...)` nested in one, become a test
            // scope so their locals resolve and their calls count as tests.
            let in_test_scope = cur_sym.is_none()
                || cur_sym
                    .and_then(|i| facts.symbols.get(i))
                    .is_some_and(|s| s.kind == SymbolKind::Test);
            if in_test_scope
                && let Some(func) = node.child_by_field_name("function")
                && let Some(base) = match func.kind() {
                    "identifier" => Some(func),
                    // `it.only(...)`, not `test.end(...)` on some object named `test`.
                    "member_expression" => func
                        .child_by_field_name("property")
                        .filter(|p| {
                            matches!(
                                node_text(*p, src),
                                "only" | "skip" | "each" | "todo" | "concurrent" | "fails" | "failing"
                            )
                        })
                        .and_then(|_| func.child_by_field_name("object")),
                    // `describe.each(table)(...)`
                    "call_expression" => func
                        .child_by_field_name("function")
                        .filter(|f| f.kind() == "member_expression")
                        .and_then(|f| f.child_by_field_name("object")),
                    _ => None,
                }
                && matches!(
                    node_text(base, src),
                    "describe" | "suite" | "context" | "it" | "test" | "beforeEach" | "beforeAll"
                )
                // A real block has a callback; `test(app)` is a call of a helper named `test`.
                && node
                    .child_by_field_name("arguments")
                    .is_some_and(|a| {
                        named(a)
                            .into_iter()
                            .any(|n| matches!(n.kind(), "arrow_function" | "function_expression"))
                    })
            {
                let idx = facts.symbols.len();
                let args = node.child_by_field_name("arguments");
                // Signature stops at the callback body: `describe('storage', () =>`.
                let body_start = args.and_then(|a| {
                    let mut c = a.walk();
                    a.named_children(&mut c)
                        .find(|n| matches!(n.kind(), "arrow_function" | "function_expression"))
                        .and_then(|f| f.child_by_field_name("body"))
                        .map(|b| b.start_byte())
                });
                // Named by the title (`saves profile`), so a query for `test` or `context`
                // does not list every test block as a definition.
                let title = args
                    .and_then(|a| a.named_child(0))
                    .filter(|t| matches!(t.kind(), "string" | "template_string"))
                    .map(|t| node_text(t, src).trim_matches(['\'', '"', '`']).to_string())
                    .filter(|t| !t.is_empty());
                facts.symbols.push(SymbolDef {
                    name: title.unwrap_or_else(|| node_text(base, src).to_string()),
                    kind: SymbolKind::Test,
                    signature: compact_signature(src, node, body_start),
                    span: node_span(node),
                    locals: cur_sym
                        .and_then(|i| facts.symbols.get(i))
                        .map(|s| s.locals.clone())
                        .unwrap_or_default(),
                    ..Default::default()
                });
                if let Some(a) = args {
                    walk(a, src, cur_type, Some(idx), facts);
                }
                return;
            }
        }
        // `const f = s.save`, `{ onClick: this.handle }`; what a bare identifier there is, the
        // rules tell.
        "variable_declarator" | "pair" => {
            if let Some(v) = node.child_by_field_name("value") {
                let export = v.kind() == "identifier"
                    && node.parent().is_some_and(|o| is_exported_object(o, src));
                value_ref(v, !export, src, cur_type, cur_sym, facts);
            }
        }
        "shorthand_property_identifier" => {
            if !node.parent().is_some_and(|o| is_exported_object(o, src)) {
                value_ref(node, true, src, cur_type, cur_sym, facts);
            }
        }
        // JSX `onClick={this.handle}`, `[auth, log]`, `return Page`.
        "jsx_expression" | "array" | "return_statement" => {
            for v in named(node) {
                value_ref(v, true, src, cur_type, cur_sym, facts);
            }
        }
        "ternary_expression" => {
            for v in ["consequence", "alternative"] {
                if let Some(v) = node.child_by_field_name(v) {
                    value_ref(v, true, src, cur_type, cur_sym, facts);
                }
            }
        }
        // `e instanceof NotFound`, `given || fallback`.
        "binary_expression" => {
            if let (Some(op), Some(v)) = (
                node.child_by_field_name("operator"),
                node.child_by_field_name("right"),
            ) && matches!(op.kind(), "instanceof" | "||" | "??" | "&&")
            {
                value_ref(v, true, src, cur_type, cur_sym, facts);
            }
        }
        // `Model.table`: a static member read; a call of one is a call site.
        "member_expression" => {
            let called = (node.parent())
                .is_some_and(|p| matches!(p.kind(), "call_expression" | "new_expression"));
            if !called
                && let Some(of) = node.child_by_field_name("object")
                && of.kind() == "identifier"
                && node_text(of, src).starts_with(char::is_uppercase)
            {
                value_ref(of, true, src, cur_type, cur_sym, facts);
            }
        }
        // `<Button />`, `<Ui.Card>` use a component; lowercase `<div>` is an intrinsic element.
        "jsx_opening_element" | "jsx_self_closing_element" => {
            if let Some(name) = node.child_by_field_name("name").filter(|n| {
                n.kind() == "member_expression"
                    || node_text(*n, src).starts_with(char::is_uppercase)
            }) {
                value_ref(name, true, src, cur_type, cur_sym, facts);
            }
            // `data-testid="login"` defines a test hook, as in HTML.
            let mut c = node.walk();
            for attr in node
                .named_children(&mut c)
                .filter(|a| a.kind() == "jsx_attribute")
            {
                let (Some(key), Some(val)) = (attr.named_child(0), attr.named_child(1)) else {
                    continue;
                };
                let hook = node_text(val, src).trim_matches(['\'', '"']);
                if is_test_hook_attr(node_text(key, src))
                    && val.kind() == "string"
                    && !hook.is_empty()
                {
                    facts.symbols.push(SymbolDef {
                        name: hook.to_string(),
                        kind: SymbolKind::Function,
                        signature: node_text(attr, src).to_string(),
                        span: node_span(attr),
                        ..Default::default()
                    });
                }
            }
        }
        "new_expression" => {
            let args = node
                .child_by_field_name("arguments")
                .map(|a| parse_args(a, src, facts.lang == LangId::TypeScript))
                .unwrap_or_default();
            let ty = node.child_by_field_name("constructor");
            facts
                .calls
                .extend(constructor_call(node, ty, args, src, cur_type, cur_sym));
            for a in (node.child_by_field_name("arguments").map(named)).unwrap_or_default() {
                value_ref(a, true, src, cur_type, cur_sym, facts);
            }
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, facts);
    }
}

fn value_ref(
    v: Node<'_>,
    allow_ident: bool,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    // TS 4.7 instantiation expression: `inst<string>` is a function reference.
    let (v, allow_ident) =
        if facts.lang == LangId::TypeScript && v.kind() == "instantiation_expression" {
            match v
                .child_by_field_name("function")
                .or_else(|| v.named_child(0))
            {
                Some(f) => (f, true),
                None => (v, allow_ident),
            }
        } else {
            (v, allow_ident)
        };
    let site = match v.kind() {
        "member_expression" => v.child_by_field_name("property").map(|name| {
            let receiver = v
                .child_by_field_name("object")
                .and_then(|o| parse_receiver(o, src));
            method_ref(v, name, receiver, src, cur_type, cur_sym)
        }),
        "identifier" | "shorthand_property_identifier" if allow_ident => {
            Some(method_ref(v, v, None, src, cur_type, cur_sym))
        }
        _ => None,
    };
    facts.method_refs.extend(site);
}

/// Drops the names used as values in module-level code that a function or a block around them
/// declares: such code has no symbol to keep its locals. One pass down to the uses, as `parent()`
/// descends from the root each time.
fn drop_bound_refs(root: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let loose = |r: &CallSite| {
        r.receiver.is_none()
            && r.enclosing_symbol.is_none()
            && (src.get(r.byte_offset..)).is_some_and(|s| s.starts_with(r.callee_name.as_bytes()))
    };
    let mut uses: Vec<(usize, &str)> = (facts.method_refs.iter())
        .filter(|r| loose(r))
        .map(|r| (r.byte_offset, r.callee_name.as_str()))
        .collect();
    uses.sort_unstable();
    let mut bound: HashSet<usize> = HashSet::new();
    let mut todo = vec![(root, &uses[..])];
    while let Some((n, mut inside)) = todo.pop() {
        let names = declared_by(n, src);
        if !names.is_empty() {
            let of = inside.iter().filter(|(_, u)| names.contains(*u));
            bound.extend(of.map(|(at, _)| at));
        }
        let mut c = n.walk();
        for child in n.named_children(&mut c) {
            inside = &inside[inside.partition_point(|u| u.0 < child.start_byte())..];
            let (of, rest) = inside.split_at(inside.partition_point(|u| u.0 < child.end_byte()));
            if !of.is_empty() {
                todo.push((child, of));
            }
            inside = rest;
            if inside.is_empty() {
                break;
            }
        }
    }
    if !bound.is_empty() {
        (facts.method_refs).retain(|r| !(loose(r) && bound.contains(&r.byte_offset)));
    }
}

/// The names a block's declarations or a function's parameters declare.
fn declared_by(n: Node<'_>, src: &[u8]) -> HashSet<String> {
    let patterns = match n.kind() {
        "statement_block" => (named(n).into_iter())
            .filter(|d| d.kind().ends_with("_declaration"))
            .flat_map(|d| match d.child_by_field_name("name") {
                Some(own) => vec![own],
                None => (named(d).into_iter())
                    .filter_map(|v| v.child_by_field_name("name"))
                    .collect(),
            })
            .collect(),
        k if NESTED_FN_KINDS.contains(&k) => (n.child_by_field_name("parameters"))
            .map(named)
            .into_iter()
            .flatten()
            .map(|p| p.child_by_field_name("pattern").unwrap_or(p))
            .chain(n.child_by_field_name("parameter"))
            .collect(),
        _ => Vec::new(),
    };
    let mut names = Vec::new();
    for p in patterns {
        pattern_names(p, src, &mut names);
    }
    names.into_iter().collect()
}

fn is_fn_value(v: Node<'_>) -> bool {
    matches!(
        v.kind(),
        "arrow_function" | "function_expression" | "generator_function"
    )
}

/// `module.exports` or `exports`.
fn is_module_exports(n: Node<'_>, src: &[u8]) -> bool {
    matches!(node_text(n, src), "module.exports" | "exports")
}

/// The object of `module.exports = { .. }`.
fn is_exported_object(obj: Node<'_>, src: &[u8]) -> bool {
    obj.kind() == "object"
        && obj.parent().is_some_and(|p| {
            p.kind() == "assignment_expression"
                && (p.child_by_field_name("left")).is_some_and(|l| is_module_exports(l, src))
        })
}

/// Walks the default values of parameters: `f(a = this.label(), { b = make() } = {})`.
fn walk_defaults(
    pattern: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let value = match pattern.kind() {
        "required_parameter" | "optional_parameter" => pattern.child_by_field_name("value"),
        "assignment_pattern" | "object_assignment_pattern" => pattern.child_by_field_name("right"),
        _ => None,
    };
    for c in named(pattern) {
        if Some(c) == value {
            walk(c, src, cur_type, cur_sym, facts);
        } else if c.kind().ends_with("_pattern") || c.kind().ends_with("_parameter") {
            walk_defaults(c, src, cur_type, cur_sym, facts);
        }
    }
}

/// `let svc; beforeEach(() => { svc = new Svc() })`: a variable declared without a value holds
/// what the functions in its scope give it, each of them maybe.
fn late_values(root: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let empty: HashSet<String> = (facts.symbols.iter().flat_map(|s| &s.locals))
        .chain(&facts.top_locals)
        .filter(|b| b.source.is_null())
        .map(|b| b.name.clone())
        .collect();
    if empty.is_empty() {
        return;
    }
    // What each name is given: the assignment, the function around it, the value.
    let mut given: HashMap<String, Vec<(Span, Span, TypeSource)>> = HashMap::new();
    let mut todo = vec![(root, node_span(root))];
    while let Some((n, func)) = todo.pop() {
        let func = match NESTED_FN_KINDS.contains(&n.kind()) {
            true => node_span(n),
            false => func,
        };
        let assigned = matches!(
            n.kind(),
            "assignment_expression" | "augmented_assignment_expression" | "for_in_statement"
        );
        if let Some(left) = n.child_by_field_name("left").filter(|_| assigned) {
            let mut names = Vec::new();
            pattern_names(left, src, &mut names);
            names.retain(|n| empty.contains(n));
            for name in names {
                // Read at the declaration: only a value that names no local means the same there.
                let source = n
                    .child_by_field_name("right")
                    .filter(|_| left.kind() == "identifier" && n.kind() == "assignment_expression")
                    .and_then(|r| infer_expr_source(r, src))
                    .filter(|s| matches!(s, TypeSource::Constructed(_)) || class_scoped(s))
                    .unwrap_or(TypeSource::Opaque);
                given
                    .entry(name)
                    .or_default()
                    .push((node_span(n), func, source));
            }
        }
        let mut c = n.walk();
        todo.extend(n.named_children(&mut c).map(|c| (c, func)));
    }
    if given.is_empty() {
        return;
    }
    // By offset, to bisect: minified code gives one name thousands of values.
    for v in given.values_mut() {
        v.sort_by_key(|(at, _, _)| at.start_byte);
    }
    let holds = |s: &Span, at: usize| s.start_byte <= at && at < s.end_byte;
    // Every binding of each name: its scope and, but for a parameter, where it is declared.
    let mut all: HashMap<String, Vec<(Span, Option<usize>)>> = HashMap::new();
    let bound = (facts.symbols.iter().flat_map(|s| &s.locals))
        .chain(&facts.top_locals)
        .map(|b| (&b.name, b.scope_span, Some(b.decl_byte)))
        .chain(
            (facts.symbols.iter()).flat_map(|s| s.params.iter().map(|p| (&p.name, s.span, None))),
        )
        .filter(|(n, ..)| given.contains_key(*n));
    for (name, scope, decl) in bound {
        all.entry(name.clone()).or_default().push((scope, decl));
    }
    for v in all.values_mut() {
        v.sort_by_key(|(scope, _)| scope.start_byte);
    }
    // In a function, `reassign` follows the assignments beside the declaration.
    let bindings = (facts.symbols.iter_mut().flat_map(|s| &mut s.locals))
        .map(|b| (b, false))
        .chain(facts.top_locals.iter_mut().map(|b| (b, true)))
        .filter(|(b, _)| b.source.is_null());
    for (b, top) in bindings {
        let Some(given) = given.get(&b.name) else {
            continue;
        };
        let all = all.get(&b.name).map_or(&[][..], Vec::as_slice);
        let inner = all.partition_point(|(s, _)| s.start_byte <= b.scope_span.start_byte);
        let hidden = |at: usize| {
            (all[inner..].iter().take_while(|(s, _)| s.start_byte <= at)).any(|(s, decl)| {
                holds(s, at)
                    && decl.is_none_or(|d| {
                        // An earlier assignment is no declaration.
                        d < at && !given.iter().any(|(a, _, _)| a.end_byte == d)
                    })
            })
        };
        let from = given.partition_point(|(at, _, _)| at.start_byte < b.scope_span.start_byte);
        let inside = (given[from..].iter()).take_while(|g| holds(&b.scope_span, g.0.start_byte));
        for (at, func, source) in inside {
            if (top || !holds(func, b.decl_byte)) && !hidden(at.start_byte) {
                b.source = TypeSource::either(b.source.clone(), source.clone());
            }
        }
    }
}

fn extract_imports(node: Node<'_>, src: &[u8], out: &mut Vec<Import>, ts: bool) {
    let module_path = node
        .child_by_field_name("source")
        .map(|s| node_text(s, src).trim_matches(&['"', '\''][..]).to_string())
        .unwrap_or_default();
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        match child.kind() {
            "import_clause" | "export_clause" | "namespace_export" => {
                collect_import_clause(child, src, &module_path, out, ts)
            }
            _ => {}
        }
    }
    // `export * from './calc'`: every name of the module, none bound here.
    let glob = node.kind() == "export_statement"
        && (0..node.child_count()).any(|i| node.child(i).is_some_and(|c| c.kind() == "*"))
        && !named(node).iter().any(|c| c.kind() == "namespace_export");
    if glob {
        out.push(Import::new("*", "*", module_path));
    }
}

/// `import a from './m'`, `import * as b from './m'`, `import c = require('./m')`.
fn whole_imports(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    for c in named(node) {
        let name = |n: Node<'_>| node_text(n, src).to_string();
        match c.kind() {
            "import_clause" => {
                for part in named(c) {
                    match part.kind() {
                        "identifier" => facts.generics.ts_whole.push((name(part), "default")),
                        "namespace_import" => {
                            if let Some(id) = part.named_child(0) {
                                facts.generics.ts_whole.push((name(id), "*"));
                            }
                        }
                        _ => {}
                    }
                }
            }
            "import_require_clause" => {
                if let (Some(id), Some(from)) = (c.named_child(0), c.child_by_field_name("source"))
                {
                    facts.generics.ts_whole.push((name(id), "*"));
                    facts.imports.push(Import::new(
                        name(id),
                        name(id),
                        name(from).trim_matches(['"', '\'']),
                    ));
                }
            }
            _ => {}
        }
    }
}

/// `import("./lib/a")`: the literal module path of a dynamic import call.
fn dynamic_import_path(node: Node<'_>, src: &[u8]) -> Option<String> {
    if node.kind() != "call_expression" || node.child_by_field_name("function")?.kind() != "import"
    {
        return None;
    }
    let arg = node.child_by_field_name("arguments")?.named_child(0)?;
    (arg.kind() == "string").then(|| {
        node_text(arg, src)
            .trim_matches(&['"', '\''][..])
            .to_string()
    })
}

/// The module `require('./calc')` names.
fn required(value: Node<'_>, src: &[u8]) -> Option<String> {
    let f = value.child_by_field_name("function")?;
    let module = value.child_by_field_name("arguments")?.named_child(0)?;
    (value.kind() == "call_expression"
        && node_text(f, src) == "require"
        && module.kind() == "string")
        .then(|| {
            node_text(module, src)
                .trim_matches(['"', '\'', '`'])
                .to_string()
        })
}

/// `const { RATE, b: c } = require('./calc')`, `const calc = require('./calc')`.
fn extract_requires(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    for d in named(node) {
        let (Some(name), Some(value)) = (
            d.child_by_field_name("name"),
            d.child_by_field_name("value"),
        ) else {
            continue;
        };
        // `const f = require('./m').f` binds one export.
        let member = (value.kind() == "member_expression")
            .then(|| value.child_by_field_name("property"))
            .flatten();
        let value = match member {
            Some(_) => value.child_by_field_name("object").unwrap_or(value),
            None => value,
        };
        let Some(module_path) = required(value, src) else {
            continue;
        };
        if name.kind() == "identifier" && member.is_none() {
            (facts.generics.ts_whole).push((node_text(name, src).to_string(), "*"));
        }
        let mut push = |local: Node<'_>, orig: Node<'_>| {
            facts.imports.push(Import::new(
                node_text(local, src),
                node_text(orig, src),
                module_path.clone(),
            ));
        };
        match name.kind() {
            "identifier" => push(name, member.unwrap_or(name)),
            "object_pattern" if member.is_none() => {
                for p in named(name) {
                    match p.kind() {
                        "shorthand_property_identifier_pattern" => push(p, p),
                        "pair_pattern" => {
                            if let (Some(k), Some(v)) =
                                (p.child_by_field_name("key"), p.child_by_field_name("value"))
                                && v.kind() == "identifier"
                            {
                                push(v, k);
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_import_clause(
    node: Node<'_>,
    src: &[u8],
    module_path: &str,
    out: &mut Vec<Import>,
    ts: bool,
) {
    match node.kind() {
        // TS: a whole-module import is `original_name: "*"`, not a default-import shape.
        "namespace_import" | "namespace_export" if ts => {
            let mut cursor = node.walk();
            let local = node
                .named_children(&mut cursor)
                .find(|c| matches!(c.kind(), "identifier" | "string"))
                .map(|c| node_text(c, src).trim_matches(&['"', '\''][..]).to_string());
            if let Some(local_name) = local {
                out.push(Import::new(local_name, "*", module_path));
            }
        }
        "identifier" => {
            let name = node_text(node, src).to_string();
            out.push(Import::new(name.clone(), name, module_path));
        }
        "import_specifier" | "export_specifier" => {
            let orig = node
                .child_by_field_name("name")
                .map(|n| node_text(n, src).to_string())
                .unwrap_or_default();
            let local = node
                .child_by_field_name("alias")
                .map(|n| node_text(n, src).to_string())
                .unwrap_or_else(|| orig.clone());
            if !orig.is_empty() {
                out.push(Import::new(local, orig, module_path));
            }
        }
        _ => {
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                collect_import_clause(child, src, module_path, out, ts);
            }
        }
    }
}

fn collect_heritage(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    match node.kind() {
        "type_identifier" | "identifier" => {
            let norm = normalize_type_name(node_text(node, src));
            if !norm.is_empty() && !out.contains(&norm) {
                out.push(norm);
            }
        }
        "generic_type" => {
            if let Some(first) = node.named_child(0) {
                collect_heritage(first, src, out);
            }
        }
        _ => {
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                collect_heritage(child, src, out);
            }
        }
    }
}

/// Each type or expression of an `extends` / `implements` clause as written.
fn heritage_texts(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    for c in named(node) {
        match c.kind() {
            "extends_clause" | "extends_type_clause" | "implements_clause" => {
                heritage_texts(c, src, out)
            }
            // `extends Store<T>`: the clause holds the class and its arguments side by side.
            "type_arguments" => {
                if let Some(last) = out.last_mut() {
                    last.push_str(node_text(c, src));
                }
            }
            "comment" => {}
            _ => out.push(node_text(c, src).to_string()),
        }
    }
}

fn collect_ctor_prop_fields(params: Node<'_>, src: &[u8], fields: &mut Vec<FieldDef>) {
    let mut cursor = params.walk();
    for child in params.named_children(&mut cursor) {
        if !matches!(child.kind(), "required_parameter" | "optional_parameter") {
            continue;
        }
        let mut has_access = false;
        let mut pcur = child.walk();
        for sub in child.named_children(&mut pcur) {
            if matches!(
                sub.kind(),
                "accessibility_modifier" | "override_modifier" | "readonly"
            ) {
                has_access = true;
            }
        }
        if !has_access {
            continue;
        }
        if let Some(pat) = child.child_by_field_name("pattern") {
            let name = node_text(pat, src).to_string();
            let type_ref = child
                .child_by_field_name("type")
                .map(|t| TypeRef::from_raw(strip_type_colon(node_text(t, src))));
            fields.push(FieldDef::new(name, type_ref, node_span(child)));
        }
    }
}

fn extract_params(params: Node<'_>, src: &[u8]) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = params.walk();
    for child in params.named_children(&mut cursor) {
        if matches!(
            child.kind(),
            "required_parameter" | "optional_parameter" | "rest_pattern"
        ) {
            let pat = child
                .child_by_field_name("pattern")
                .or_else(|| child.named_child(0));
            let name = pat
                .map(|n| node_text(n, src).trim_start_matches("...").to_string())
                .unwrap_or_default();
            let is_variadic =
                child.kind() == "rest_pattern" || pat.is_some_and(|p| p.kind() == "rest_pattern");
            let type_ref = child
                .child_by_field_name("type")
                .map(|t| TypeRef::from_raw(strip_type_colon(node_text(t, src))));
            out.push(ParamDef {
                mode: "",
                name,
                type_ref,
                is_variadic,
                is_optional: child.kind() == "optional_parameter"
                    || child.child_by_field_name("value").is_some(),
            });
        } else if child.kind() == "identifier" {
            out.push(ParamDef {
                name: node_text(child, src).to_string(),
                ..Default::default()
            });
        }
    }
    out
}

/// Names bound by a destructuring pattern (`{ a, b: c }`, `[x, ...rest]`).
fn pattern_names(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    match node.kind() {
        "identifier" | "shorthand_property_identifier_pattern" => {
            out.push(node_text(node, src).to_string());
        }
        // `{ a = Order() }`: only the target binds, not the default value.
        "assignment_pattern" | "object_assignment_pattern" => {
            if let Some(target) = node.named_child(0) {
                pattern_names(target, src, out);
            }
        }
        "object_pattern" | "array_pattern" | "pair_pattern" | "rest_pattern" => {
            for c in named(node) {
                // A `pair_pattern`'s key is a property name, not a binding.
                if c.kind() != "property_identifier" {
                    pattern_names(c, src, out);
                }
            }
        }
        _ => {}
    }
}

fn unwrap_satisfies_and_parens(mut node: Node<'_>) -> Node<'_> {
    while matches!(
        node.kind(),
        "parenthesized_expression" | "satisfies_expression"
    ) {
        let Some(inner) = node.named_child(0) else {
            break;
        };
        node = inner;
    }
    node
}

fn is_const_object_fn_member(member: Node<'_>) -> bool {
    member.kind() == "method_definition"
        || (member.kind() == "pair" && member.child_by_field_name("value").is_some_and(is_fn_value))
}

fn const_object_literal<'a>(
    decl_list: Node<'a>,
    declarator: Node<'a>,
    src: &[u8],
) -> Option<(String, Node<'a>)> {
    if decl_list.kind() != "lexical_declaration"
        || !decl_list.child(0).is_some_and(|k| k.kind() == "const")
        || declarator.child_by_field_name("type").is_some()
    {
        return None;
    }
    let name = declarator
        .child_by_field_name("name")
        .filter(|n| n.kind() == "identifier")?;
    let obj = unwrap_satisfies_and_parens(declarator.child_by_field_name("value")?);
    if obj.kind() != "object" {
        return None;
    }
    has_fn_member(obj, src).then(|| (node_text(name, src).to_string(), obj))
}

/// Whether an object literal, or one nested in it under a plain key, has a function member.
fn has_fn_member(obj: Node<'_>, src: &[u8]) -> bool {
    let mut c = obj.walk();
    (obj.named_children(&mut c))
        .any(|m| is_const_object_fn_member(m) || nested_const_object(m, src).is_some())
}

/// `child: { deep() {} }`: the key and the literal.
fn nested_const_object<'a>(pair: Node<'a>, src: &'a [u8]) -> Option<(&'a str, Node<'a>)> {
    let key = plain_key(pair, src)?;
    let obj = unwrap_satisfies_and_parens(pair.child_by_field_name("value")?);
    (obj.kind() == "object" && has_fn_member(obj, src)).then_some((key, obj))
}

/// The key of a `pair` a dotted path can name.
fn plain_key<'a>(pair: Node<'_>, src: &'a [u8]) -> Option<&'a str> {
    let key = (pair.child_by_field_name("key")).filter(|_| pair.kind() == "pair")?;
    let key = node_text(key, src).trim_matches(['\'', '"']);
    (!key.is_empty() && key.chars().all(is_ident_dollar)).then_some(key)
}

fn is_const_object_member(pair: Node<'_>, src: &[u8]) -> bool {
    let Some(obj) = pair.parent().filter(|p| p.kind() == "object") else {
        return false;
    };
    let mut p = obj.parent();
    while let Some(n) = p {
        if matches!(
            n.kind(),
            "parenthesized_expression" | "satisfies_expression"
        ) {
            p = n.parent();
        } else if plain_key(n, src).is_some() {
            // The object around the one this is a member of.
            p = n.parent().and_then(|o| o.parent());
        } else {
            break;
        }
    }
    if p.is_some_and(|n| matches!(n.kind(), "export_statement" | "arguments")) {
        return true;
    }
    let Some(decl) = p.filter(|n| n.kind() == "variable_declarator") else {
        return false;
    };
    decl.parent().is_some_and(|l| {
        l.kind() == "lexical_declaration" && l.child(0).is_some_and(|k| k.kind() == "const")
    }) && decl.child_by_field_name("type").is_none()
        && decl
            .child_by_field_name("name")
            .is_some_and(|n| n.kind() == "identifier")
}

/// Records a `const` object literal with function members, a value with members, under its path
/// (`obj`, `obj.child`), and walks it.
fn walk_const_object(
    obj: Node<'_>,
    name: &str,
    src: &[u8],
    outer_type: Option<&str>,
    facts: &mut FileFacts,
) {
    facts.types.push(TypeDef {
        name: name.to_string(),
        kind: TypeKind::Class,
        span: node_span(obj),
        ..Default::default()
    });
    let mut c = obj.walk();
    for member in obj.named_children(&mut c) {
        if is_const_object_fn_member(member) {
            walk(member, src, Some(name), None, facts);
        } else if let Some((key, child)) = nested_const_object(member, src) {
            walk_const_object(child, &format!("{name}.{key}"), src, outer_type, facts);
        } else {
            walk(member, src, outer_type, None, facts);
        }
    }
}

/// The literal of `export default { .. }` (or of `export default defineComponent({ .. })`, then
/// `true`).
pub(super) fn default_object(node: Node<'_>, src: &[u8]) -> Option<bool> {
    let mut up = (node.parent()).filter(|_| node.kind() == "object")?;
    let mut wrapped = false;
    loop {
        up = match up.kind() {
            "parenthesized_expression" | "satisfies_expression" | "as_expression" => up.parent()?,
            "arguments" if !wrapped => {
                let call = up.parent()?;
                let of = node_text(call.child_by_field_name("function")?, src);
                wrapped = matches!(of, "defineComponent" | "defineNuxtComponent" | "Vue.extend");
                call.parent().filter(|_| wrapped)?
            }
            "export_statement" => return Some(wrapped),
            _ => return None,
        };
    }
}

/// The name the type of a default-exported literal goes by, the file's; none when the file
/// declares or imports the name.
fn file_type(obj: Node<'_>, src: &[u8], facts: &FileFacts) -> Option<String> {
    let stem = facts.path.file_stem()?.to_str()?;
    let name = match !is_component(&facts.path) && stem.chars().all(is_ident_dollar) {
        true => stem.to_string(),
        false => pascal_case(&stem.replace('.', "-")),
    };
    // A declaration of the name keeps it, one after the export too.
    let mut root = obj;
    while let Some(p) = root.parent() {
        root = p;
    }
    let declares = |n: Node<'_>| {
        n.child_by_field_name("name")
            .is_some_and(|n| node_text(n, src) == name)
    };
    let taken = facts.imports.iter().any(|i| i.local_name == name)
        || named(root).into_iter().any(|n| {
            let n = n.child_by_field_name("declaration").unwrap_or(n);
            declares(n) || named(n).into_iter().any(declares)
        });
    (!taken).then_some(name)
}

/// The value of the option `key` of a component, a method's own node.
fn option<'a>(obj: Node<'a>, key: &str, src: &[u8]) -> Option<Node<'a>> {
    named(obj).into_iter().find_map(|m| match m.kind() {
        "method_definition" => {
            (m.child_by_field_name("name")).filter(|n| node_text(*n, src) == key)?;
            Some(m)
        }
        _ if plain_key(m, src) == Some(key) => m.child_by_field_name("value"),
        _ => None,
    })
}

/// Records a Vue component's options object as the type `this` is in its functions: the members
/// of `methods` and `computed`, and what `data()` returns, are its own.
fn walk_component(obj: Node<'_>, name: &str, src: &[u8], facts: &mut FileFacts) {
    let text = |n: Node<'_>| node_text(n, src).trim_matches(['\'', '"']).to_string();
    let mut fields = Vec::new();
    let data = option(obj, "data", src).and_then(|d| match d.kind() {
        "object" => Some(d),
        _ => Some(unwrap_await_and_parens(
            body_return(d.child_by_field_name("body")?, src)?.0,
        )),
    });
    for m in data.map(named).unwrap_or_default() {
        let key =
            (m.child_by_field_name("key")).or(Some(m).filter(|m| m.kind().contains("shorthand")));
        let Some(key) = key.map(text) else {
            continue;
        };
        let ty = (m.child_by_field_name("value")).map(|v| written_value(v, src));
        let ty = ty.filter(|t| t != "any").map(|t| TypeRef::from_raw(&t));
        fields.push(FieldDef::new(key.clone(), ty.clone(), node_span(m)));
        // A symbol as a prop is: the template reads it by its bare name.
        facts.symbols.push(SymbolDef {
            name: key,
            owner_type: Some(name.to_string()),
            kind: SymbolKind::Variable,
            return_type: ty,
            signature: compact_ws(node_text(m, src)),
            span: node_span(m),
            ..Default::default()
        });
    }
    let computed = option(obj, "computed", src);
    for m in computed.map(named).unwrap_or_default() {
        let key = m
            .child_by_field_name("key")
            .or(m.child_by_field_name("name"));
        fields.extend(key.map(|k| FieldDef::new(text(k), None, node_span(m))));
    }
    // `extends: Base`, `mixins: [a, b]`.
    let mixins = option(obj, "mixins", src).map(named).unwrap_or_default();
    let supertypes = (mixins.into_iter().chain(option(obj, "extends", src)))
        .filter(|n| n.kind() == "identifier")
        .map(text)
        .collect();
    facts.types.push(TypeDef {
        name: name.to_string(),
        kind: TypeKind::Class,
        span: node_span(obj),
        supertypes,
        fields,
        ..Default::default()
    });
    for m in named(obj) {
        let key = plain_key(m, src).unwrap_or_default();
        let group = (m.child_by_field_name("value")).filter(|v| v.kind() == "object");
        let group = match (key, group) {
            ("methods" | "computed", Some(group)) => group,
            // Their functions have another `this`.
            ("filters" | "directives", Some(group)) if has_fn_member(group, src) => {
                walk_const_object(group, &format!("{name}.{key}"), src, None, facts);
                continue;
            }
            ("components", Some(group)) => {
                for c in named(group) {
                    match (plain_key(c, src), c.child_by_field_name("value")) {
                        (Some(inner), Some(v)) if v.kind() == "object" => {
                            walk_component(v, &format!("{name}.{inner}"), src, facts);
                        }
                        _ => walk(c, src, None, None, facts),
                    }
                }
                continue;
            }
            // A component file records its events already (`component_members`).
            ("emits", Some(group)) if is_component(&facts.path) => {
                for f in named(group) {
                    let f = f.child_by_field_name("value").unwrap_or(f);
                    if let Some(body) = f.child_by_field_name("body") {
                        walk(body, src, None, None, facts);
                    }
                }
                continue;
            }
            _ => {
                let own = is_const_object_fn_member(m).then_some(name);
                walk(m, src, own, None, facts);
                continue;
            }
        };
        for f in named(group) {
            let from = facts.symbols.len();
            let own = is_const_object_fn_member(f).then_some(name);
            walk(f, src, own, None, facts);
            // Read as a property: `this.total`.
            if let Some(s) = facts
                .symbols
                .get_mut(from)
                .filter(|_| own.is_some() && Some(group) == computed)
            {
                s.kind = SymbolKind::Variable;
            }
        }
    }
}

/// `static`, `private` and `protected` of a class member.
fn member_modifiers(node: Node<'_>, src: &[u8]) -> u16 {
    let mut c = node.walk();
    (node.children(&mut c))
        .take_while(|k| k.kind() != "property_identifier")
        .map(|k| match node_text(k, src) {
            "static" => MOD_STATIC,
            "private" => MOD_PRIVATE,
            "protected" => MOD_PROTECTED,
            _ => 0,
        })
        .fold(0, |a, b| a | b)
}

/// `MOD_PUBLIC` for a declaration under `export` and a function in `module.exports = { .. }`.
fn exported(node: Node<'_>, src: &[u8]) -> u16 {
    match node
        .parent()
        .is_some_and(|p| p.kind() == "export_statement" || is_exported_object(p, src))
    {
        true => MOD_PUBLIC,
        false => 0,
    }
}

fn extract_var_decls(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    // ECMA-262 §14.3.2: `var` declarations belong to the enclosing function or script, not a block.
    let scope_span = if facts.lang == LangId::TypeScript && node.kind() == "variable_declaration" {
        match cur_sym {
            Some(i) => facts.symbols[i].span,
            None => {
                let mut root = node;
                while let Some(p) = root.parent() {
                    root = p;
                }
                node_span(root)
            }
        }
    } else if cur_sym.is_none() {
        top_level_scope(node)
    } else {
        find_enclosing_scope(node)
    };
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "variable_declarator" {
            continue;
        }
        let Some(name_node) = child.child_by_field_name("name") else {
            continue;
        };
        let value = child.child_by_field_name("value");

        // TS `const m = await import("./lib/a")`: `m` is the module namespace (§13.3.10).
        // shortcut: recorded module-wide, not scoped to its function; upgrade if two functions
        // reuse the name for different modules.
        if facts.lang == LangId::TypeScript
            && name_node.kind() == "identifier"
            && let Some(module_path) = value
                .map(unwrap_await_and_parens)
                .and_then(|v| dynamic_import_path(v, src))
        {
            facts
                .imports
                .push(Import::new(node_text(name_node, src), "*", module_path));
            continue;
        }

        // Top-level or nested `const foo = (a: User) => ...`, `const foo = function () {..}`.
        if let Some(val) = value.filter(|v| is_fn_value(*v)) {
            let name = node_text(name_node, src).to_string();
            let params_node = val.child_by_field_name("parameters");
            let params = params_node
                .map(|p| extract_params(p, src))
                .unwrap_or_default();
            let body = val.child_by_field_name("body");
            // `const make = () => new Heap()`: the created type.
            let return_type = val
                .child_by_field_name("return_type")
                .map(|t| TypeRef::from_raw(strip_type_colon(node_text(t, src))))
                .or_else(|| body.and_then(|b| constructed_type(b, src)));
            // `const a = () => 1, b = () => 2`: each its own.
            let whole = if named(node).len() == 1 { node } else { child };
            let sig = compact_signature(src, whole, body.map(|b| b.start_byte()));
            let idx = facts.symbols.len();
            let mut locals = params_node.map_or_else(Vec::new, |p| {
                destructured_param_locals(p, src, val.start_byte(), node_span(val))
            });
            locals.extend(return_local(return_type.is_none(), body, whole, src));
            locals.extend(given_params(val, src));
            facts.symbols.push(SymbolDef {
                name,
                owner_type: cur_type.filter(|_| cur_sym.is_none()).map(str::to_string),
                trait_name: None,
                kind: SymbolKind::Function,
                params,
                return_type,
                signature: sig,
                span: node_span(whole),
                locals,
                decl: arrow_decl(val, exported(node, src), src),
            });
            if let Some(p) = params_node {
                walk_defaults(p, src, cur_type, Some(idx), facts);
            }
            if let Some(b) = body {
                value_ref(b, true, src, cur_type, Some(idx), facts);
                walk(b, src, cur_type, Some(idx), facts);
            }
            continue;
        }

        // `const { o } = load()` / `const [a, o] = xs`: bound names of unknown type, which hide a
        // same-named module-level variable.
        if matches!(name_node.kind(), "object_pattern" | "array_pattern") {
            let from = value.and_then(|v| parse_receiver(v, src));
            let ts = facts.lang == LangId::TypeScript;
            let computed: Vec<(String, TypeSource)> = match (ts, name_node.kind(), value) {
                // ECMA-262 §8.6.2: object literal destructuring reads each property by key.
                (true, "object_pattern", Some(val)) if val.kind() == "object" => {
                    let members = named(val);
                    destructured_names(name_node, src)
                        .into_iter()
                        .map(|(key, name)| {
                            let src_type = members
                                .iter()
                                .find_map(|m| match m.kind() {
                                    "pair"
                                        if m.child_by_field_name("key")
                                            .is_some_and(|k| node_text(k, src) == key) =>
                                    {
                                        m.child_by_field_name("value")
                                            .and_then(|v| infer_expr_source(v, src))
                                    }
                                    "shorthand_property_identifier"
                                        if node_text(*m, src) == key =>
                                    {
                                        Some(TypeSource::Alias(key.clone()))
                                    }
                                    _ => None,
                                })
                                .unwrap_or(TypeSource::Opaque);
                            (name, src_type)
                        })
                        .collect()
                }
                // Array literal destructuring reads each element by position.
                // shortcut: a rest of a literal array is typed as its first remaining element,
                // as `parse_receiver` reads a literal array; upgrade when arrays get an element
                // source.
                (true, "array_pattern", Some(val)) if val.kind() == "array" => {
                    let elems = named(val);
                    array_slots(name_node, src)
                        .into_iter()
                        .map(|(pos, name, _)| {
                            let src_type = elems
                                .get(pos)
                                .and_then(|e| infer_expr_source(*e, src))
                                .unwrap_or(TypeSource::Opaque);
                            (name, src_type)
                        })
                        .collect()
                }
                // Tuple or other array destructuring reads position `i` as a field receiver.
                (true, "array_pattern", _) if let Some(ref r) = from => array_slots(name_node, src)
                    .into_iter()
                    .map(|(pos, name, is_rest)| {
                        let src_type = if is_rest {
                            TypeSource::Opaque
                        } else {
                            TypeSource::Receiver(ReceiverExpr::Field(
                                Arc::new(r.clone()),
                                pos.to_string(),
                            ))
                        };
                        (name, src_type)
                    })
                    .collect(),
                _ => Vec::new(),
            };
            // `const { scene } = this.app`: a field of the destructured value.
            let read = if computed.is_empty() {
                destructured_names(name_node, src)
            } else {
                Vec::new()
            };
            let mut names = Vec::new();
            pattern_names(name_node, src, &mut names);
            for name in names {
                let source = if let Some((_, s)) = computed.iter().find(|(n, _)| *n == name) {
                    s.clone()
                } else if let Some(field) = read
                    .iter()
                    .find(|(_, n)| *n == name)
                    .map(|(k, _)| k.clone())
                    && let Some(ref r) = from
                {
                    TypeSource::field(r.clone(), field)
                } else {
                    TypeSource::Opaque
                };
                let binding = LocalBinding::new(name, child.start_byte(), scope_span, source);
                match cur_sym {
                    Some(sym_idx) => facts.symbols[sym_idx].locals.push(binding),
                    None => facts.top_locals.push(binding),
                }
            }
            continue;
        }
        if name_node.kind() == "identifier" {
            let name = node_text(name_node, src).to_string();
            let const_obj = if cur_sym.is_none() {
                const_object_literal(node, child, src)
            } else {
                None
            };
            let source = if const_obj.is_some() {
                TypeSource::Constructed(name.clone())
            } else if let Some(ann) = child.child_by_field_name("type") {
                TypeSource::Explicit(TypeRef::from_raw(strip_type_colon(node_text(ann, src))))
            } else if let Some(val) = value {
                match infer_expr_source(val, src) {
                    Some(s) => s,
                    // Of unknown type, it still hides an outer name.
                    None => TypeSource::Opaque,
                }
            } else {
                // `let x;`: no value yet; what is assigned later decides.
                TypeSource::Literal(PrimitiveType::Null)
            };
            let binding = LocalBinding::new(name, child.start_byte(), scope_span, source);
            if facts.lang == LangId::TypeScript
                && node.child(0).is_some_and(|k| k.kind() == "const")
                && let Some(new) = value
                    .map(unwrap_await_and_parens)
                    .filter(|v| v.kind() == "new_expression")
                && let Some(ctor) = new
                    .child_by_field_name("constructor")
                    .filter(|c| c.kind() == "identifier")
            {
                facts
                    .generics
                    .ts_const_new
                    .push((binding.decl_byte, node_text(ctor, src).to_string()));
            }
            // `let x: A | B = new A()`: the initializer narrows the declared union (Handbook
            // "Narrowing > Assignments"); no other initializer kind does.
            let narrowed = match (&binding.source, value) {
                (TypeSource::Explicit(tr), Some(v)) if facts.lang == LangId::TypeScript => {
                    union_part_constructed(&tr.raw, v, src).map(|c| LocalBinding {
                        decl_byte: binding.decl_byte + 1,
                        source: TypeSource::Constructed(c.raw),
                        ..binding.clone()
                    })
                }
                _ => None,
            };
            // Module-level `const o = new Order()` belongs to no symbol.
            let locals = match cur_sym {
                Some(sym_idx) => &mut facts.symbols[sym_idx].locals,
                None => &mut facts.top_locals,
            };
            locals.push(binding);
            locals.extend(narrowed);
        }
    }
}

/// `new X()` in `value` when `X` is one of the parts of the declared union `raw`.
fn union_part_constructed(raw: &str, value: Node<'_>, src: &[u8]) -> Option<TypeRef> {
    let tr = constructed_type(value, src)?;
    ts_union_members(raw)
        .iter()
        .any(|p| normalize_type_name(p) == tr.base)
        .then_some(tr)
}

/// `x = new B()` on a variable declared with a union narrows it to `B`; any other value puts it
/// back to the declared union. Returns whether it handled the assignment (else `reassign` runs).
// shortcut: a use earlier in a loop body still sees the value from before the loop, the limit
// `local_with_branches` documents; upgrade with flow typing.
fn narrow_union_assignment(
    facts: &mut FileFacts,
    sym_idx: usize,
    node: Node<'_>,
    name: &str,
    right: Node<'_>,
    src: &[u8],
) -> bool {
    let Some((declared, scope)) =
        ts_declared_union(&facts.symbols[sym_idx], name, node.start_byte())
    else {
        return false;
    };
    let source = match union_part_constructed(&declared, right, src) {
        Some(c) => TypeSource::Constructed(c.raw),
        None => TypeSource::Explicit(TypeRef::from_raw(&declared)),
    };
    let region = branch_region(node, Some(scope.start_byte));
    let locals = &mut facts.symbols[sym_idx].locals;
    locals.push(LocalBinding::new(
        name,
        node.end_byte(),
        region.unwrap_or(scope),
        source,
    ));
    // Past a branch that may not have run, the variable is its declared union again.
    if let Some(r) = region {
        locals.push(LocalBinding::new(
            name,
            r.end_byte,
            scope,
            TypeSource::Explicit(TypeRef::from_raw(&declared)),
        ));
    }
    true
}

fn extract_call(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let Some(func) = node.child_by_field_name("function") else {
        return;
    };
    let func = call_function(func);
    if facts.lang == LangId::TypeScript && func.kind() == "super" {
        let base = std::iter::successors(node.parent(), |n| n.parent())
            .find(|n| {
                matches!(
                    n.kind(),
                    "class_declaration" | "abstract_class_declaration" | "class"
                )
            })
            .and_then(|c| {
                named(c)
                    .into_iter()
                    .find(|ch| ch.kind() == "class_heritage")
            })
            .and_then(|h| {
                named(h)
                    .into_iter()
                    .find(|ch| ch.kind() == "extends_clause")
            })
            .and_then(|e| e.child_by_field_name("value"))
            .filter(|v| matches!(v.kind(), "identifier" | "member_expression"));
        if let Some(value) = base {
            let args = node
                .child_by_field_name("arguments")
                .map(|a| parse_args(a, src, true))
                .unwrap_or_default();
            facts.calls.extend(constructor_call(
                node,
                Some(value),
                args,
                src,
                cur_type,
                cur_sym,
            ));
        }
        return;
    }
    let (callee_name, receiver, line) = match func.kind() {
        "member_expression" => {
            let Some(prop) = func.child_by_field_name("property") else {
                return;
            };
            let recv = func.child_by_field_name("object").and_then(|o| {
                let inner = unwrap_await_and_parens(o);
                if facts.lang == LangId::TypeScript
                    && matches!(inner.kind(), "string" | "template_string")
                {
                    Some(ReceiverExpr::Cast("String".to_string()))
                } else if let Some(t) = operator_type(inner) {
                    // `(i++).toString()`, `(a * b).toFixed(2)`: of this call only, not in
                    // `parse_receiver`, whose values reach arguments.
                    Some(ReceiverExpr::Cast(t.to_string()))
                } else {
                    parse_receiver(o, src)
                }
            });
            (
                node_text(prop, src).to_string(),
                recv,
                prop.start_position().row + 1,
            )
        }
        "identifier" => (
            node_text(func, src).to_string(),
            None,
            func.start_position().row + 1,
        ),
        // `obj[key]()` with `const key = "om"`: a call of `obj.om`.
        "subscript_expression" => {
            let key = func.child_by_field_name("index");
            let Some(key) = key.filter(|k| k.kind() == "identifier") else {
                return;
            };
            let recv = (func.child_by_field_name("object")).and_then(|o| parse_receiver(o, src));
            // Named once the whole file is read, by `name_computed_calls`.
            let name = format!("[{}]", node_text(key, src));
            (name, recv, key.start_position().row + 1)
        }
        _ => return,
    };

    let args = node
        .child_by_field_name("arguments")
        .map(|a| parse_args(a, src, facts.lang == LangId::TypeScript))
        .unwrap_or_default();

    facts.calls.push(CallSite {
        type_args: written_type_args(node.child_by_field_name("type_arguments"), src),
        receiver,
        args,
        ..CallSite::new(callee_name, cur_type, cur_sym, line, node.start_byte())
    });
}

/// Names each call `obj[key]()` by the string `key` holds, where the innermost declaration of
/// `key` is a `const` with a string literal; other such calls name no member and go.
fn name_computed_calls(root: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let key = |c: &CallSite| {
        let name = c.callee_name.strip_prefix('[')?.strip_suffix(']')?;
        Some(name.to_string())
    };
    let mut held: HashMap<String, Vec<Declared>> = (facts.calls.iter().filter_map(key))
        .map(|k| (k, Vec::new()))
        .collect();
    if held.is_empty() {
        return;
    }
    declared_strings(root, src, &mut held);
    let computed = &mut facts.generics.ts_computed;
    facts.calls.retain_mut(|c| {
        let Some(key) = key(c) else {
            return true;
        };
        let around = (held.get(&key).into_iter().flatten())
            .filter(|((start, end), _)| (*start..*end).contains(&c.byte_offset));
        let inner = around.min_by_key(|((start, end), _)| end - start);
        let Some(name) = inner.and_then(|(_, v)| v.clone()) else {
            return false;
        };
        computed.push((c.byte_offset, name.clone()));
        c.callee_name = name;
        true
    });
}

/// The span a name is declared for, and the string it holds as a `const`.
type Declared = ((usize, usize), Option<String>);

/// Collects the declarations of the names in `held`.
fn declared_strings(root: Node<'_>, src: &[u8], held: &mut HashMap<String, Vec<Declared>>) {
    let span = |n: Node<'_>| (n.start_byte(), n.end_byte());
    let mut declare = |pattern: Option<Node<'_>>, scope, value: Option<Node<'_>>| {
        let mut names = Vec::new();
        if let Some(p) = pattern {
            pattern_names(p, src, &mut names);
        }
        for n in names {
            if let Some(v) = held.get_mut(&n) {
                let text = value
                    .filter(|v| {
                        v.kind() == "string" && pattern.is_some_and(|p| p.kind() == "identifier")
                    })
                    .map(|v| node_text(v, src).trim_matches(['\'', '"']).to_string())
                    .filter(|v| !v.is_empty() && v.chars().all(is_ident_dollar));
                v.push((scope, text));
            }
        }
    };
    // Each node with the block and the function around it, the scopes of `const` and `var`.
    let mut todo = vec![(root, span(root), span(root))];
    while let Some((node, outer, outer_fn)) = todo.pop() {
        let me = span(node);
        let field = |f: &str| node.child_by_field_name(f);
        let (mut block, mut func) = (outer, outer_fn);
        match node.kind() {
            "lexical_declaration" | "variable_declaration" => {
                let var = node.kind() == "variable_declaration";
                let is_const = node.child(0).is_some_and(|k| k.kind() == "const");
                for d in named(node) {
                    let value = d.child_by_field_name("value").filter(|_| is_const);
                    let scope = if var { outer_fn } else { outer };
                    let value = value.map(unwrap_satisfies_and_parens);
                    declare(d.child_by_field_name("name"), scope, value);
                }
            }
            "for_in_statement" => {
                let var = field("kind").is_some_and(|k| k.kind() == "var");
                declare(field("left"), if var { outer_fn } else { me }, None);
                block = me;
            }
            "catch_clause" => {
                declare(field("parameter"), me, None);
                block = me;
            }
            "statement_block" | "switch_body" | "for_statement" | "class_static_block" => {
                block = me;
            }
            k if NESTED_FN_KINDS.contains(&k) => {
                // A declaration's name is known around it, an expression's within.
                let within = !k.ends_with("_declaration");
                declare(field("name"), if within { me } else { outer }, None);
                declare(field("parameter"), me, None);
                for p in field("parameters").map(named).into_iter().flatten() {
                    declare(p.child_by_field_name("pattern").or(Some(p)), me, None);
                }
                (block, func) = (me, me);
            }
            "enum_declaration" => declare(field("name"), outer, None),
            _ => {}
        }
        let mut c = node.walk();
        todo.extend(node.named_children(&mut c).map(|n| (n, block, func)));
    }
}

fn bare_decorator_call(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    if facts.lang != LangId::TypeScript {
        return;
    }
    let Some(child) = node.named_child(0) else {
        return;
    };
    let (callee_name, receiver) = match child.kind() {
        "identifier" => (node_text(child, src).to_string(), None),
        "member_expression" => {
            let Some(prop) = child.child_by_field_name("property") else {
                return;
            };
            let recv = child
                .child_by_field_name("object")
                .and_then(|o| parse_receiver(o, src));
            (node_text(prop, src).to_string(), recv)
        }
        _ => return,
    };
    facts.calls.push(CallSite {
        receiver,
        ..call_at(child, callee_name, cur_type, cur_sym)
    });
}

/// The written parameter types of a function-like node, bounds not substituted.
fn arrow_decl(func: Node<'_>, modifiers: u16, src: &[u8]) -> Decl {
    Decl {
        modifiers,
        type_params: decl_type_params(func.child_by_field_name("type_parameters"), src),
        written_params: written_ts_params(func, src),
        ..Decl::default()
    }
}

fn written_ts_params(node: Node<'_>, src: &[u8]) -> Vec<String> {
    node.child_by_field_name("parameters")
        .map(|p| written_params(&extract_params(p, src)))
        .unwrap_or_default()
}

/// `export = X`, `module.exports = X`: the value the module is, under the name
/// [`MODULE_VALUE`]; `exports.a = b`, `module.exports = { a: b }`: renamed exports.
fn module_value(node: Node<'_>, src: &[u8], cur_sym: Option<usize>, facts: &mut FileFacts) {
    let value = match node.kind() {
        "export_statement" if node.child(1).is_some_and(|c| c.kind() == "=") => node.child(2),
        "assignment_expression" if cur_sym.is_none() => {
            let Some(left) = node.child_by_field_name("left") else {
                return;
            };
            let right = node.child_by_field_name("right");
            let left = node_text(left, src);
            let name =
                (left.strip_prefix("module.exports.")).or_else(|| left.strip_prefix("exports."));
            if let Some(name) = name {
                if let Some(r) = right.filter(|r| r.kind() == "identifier") {
                    let pair = (name.to_string(), node_text(r, src).to_string());
                    facts.generics.ts_exports.push(pair);
                }
                return;
            }
            right.filter(|_| left == "module.exports")
        }
        _ => return,
    };
    let Some(value) = value else {
        return;
    };
    let mut bind = |source| {
        let mut root = node;
        while let Some(p) = root.parent() {
            root = p;
        }
        facts.top_locals.push(LocalBinding::new(
            MODULE_VALUE,
            node.start_byte(),
            node_span(root),
            source,
        ));
    };
    if value.kind() == "object" {
        // `var app = exports = module.exports = {}`: the module is `app`, filled later.
        let holder = std::iter::successors(node.parent(), |n| n.parent())
            .find(|n| n.kind() != "assignment_expression")
            .filter(|n| n.kind() == "variable_declarator")
            .and_then(|n| n.child_by_field_name("name"))
            .filter(|n| n.kind() == "identifier");
        if let Some(name) = holder {
            bind(TypeSource::Alias(node_text(name, src).to_string()));
        }
        for p in named(value) {
            let (key, to) = match p.kind() {
                // `module.exports = { f() {}, g: () => {} }`: exported under its own name.
                _ if is_const_object_fn_member(p) => {
                    let key = (p.child_by_field_name("key")).or(p.child_by_field_name("name"));
                    let key = key.map(|k| node_text(k, src).trim_matches(['"', '\'']).to_string());
                    (facts.generics.ts_exports).extend(key.map(|k| (k.clone(), k)));
                    continue;
                }
                "pair" => (p.child_by_field_name("key"), p.child_by_field_name("value")),
                "shorthand_property_identifier" => (Some(p), Some(p)),
                _ => continue,
            };
            // `{ save: require('./save') }`: the module passed on under this name.
            if let (Some(k), Some(module)) = (key, to.and_then(|v| required(v, src))) {
                let name = node_text(k, src).to_string();
                if !facts.imports.iter().any(|i| i.local_name == name) {
                    (facts.generics.ts_exports).push((name.clone(), name.clone()));
                    (facts.generics.ts_whole).push((name.clone(), "*"));
                    facts.imports.push(Import::new(name.clone(), name, module));
                }
                continue;
            }
            if let (Some(k), Some(v)) = (key, to.filter(|v| v.kind().contains("identifier"))) {
                let text = |n| node_text(n, src).to_string();
                facts.generics.ts_exports.push((text(k), text(v)));
            }
        }
    } else if let Some(source) = infer_expr_source(value, src).or_else(|| {
        // `module.exports = function f() {}`.
        let name = (value.child_by_field_name("name")).filter(|_| is_fn_value(value))?;
        Some(TypeSource::Alias(node_text(name, src).to_string()))
    }) {
        bind(source);
    }
}

/// The name a class expression goes by: that of the variable or property it is assigned to, or
/// of the function that returns it (`function Timestamped(B) { return class extends B {..} }`).
fn class_expr_name(node: Node<'_>, src: &[u8]) -> Option<String> {
    if node.kind() != "class" || !node.is_named() {
        return None;
    }
    let text = |n: Node<'_>| {
        let t = node_text(n, src);
        t.chars().all(is_ident_dollar).then(|| t.to_string())
    };
    let own = || node.child_by_field_name("name").and_then(text);
    let mut at = node.parent()?;
    while matches!(at.kind(), "parenthesized_expression" | "as_expression") {
        at = at.parent()?;
    }
    match at.kind() {
        "variable_declarator" => text(at.child_by_field_name("name")?),
        "assignment_expression" => {
            let left = at.child_by_field_name("left")?;
            // `module.exports = class Api {}`.
            (own().filter(|_| is_module_exports(left, src)))
                .or_else(|| text(left.child_by_field_name("property").unwrap_or(left)))
        }
        "return_statement" | "arrow_function" => own().or_else(|| {
            let func = std::iter::successors(Some(at), |n| n.parent()).find(|n| {
                matches!(
                    n.kind(),
                    "function_declaration" | "method_definition" | "variable_declarator"
                )
            })?;
            text(func.child_by_field_name("name")?)
        }),
        _ => own(),
    }
}

/// The type `new Map<string, Foo>()` creates, with its arguments.
fn created_type(node: Node<'_>, src: &[u8]) -> Option<String> {
    let of = written_type(node.child_by_field_name("constructor")?, src);
    let args = (node.child_by_field_name("type_arguments")).map_or("", |t| node_text(t, src));
    Some(format!("{of}{args}"))
}

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_await_and_parens(node);
    match node.kind() {
        // A variable's own class is found under its name.
        "class" if !(node.parent()).is_some_and(|p| p.kind() == "variable_declarator") => {
            class_expr_name(node, src).map(TypeSource::Alias)
        }
        "new_expression" => created_type(node, src).map(TypeSource::Constructed),
        "call_expression" => {
            if let Some(lookup) = lookup_call(node, src) {
                return Some(TypeSource::Receiver(lookup));
            }
            let func = call_function(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "member_expression" => {
                    let method = node_text(func.child_by_field_name("property")?, src).to_string();
                    let receiver = func
                        .child_by_field_name("object")
                        .and_then(|o| parse_receiver(o, src));
                    Some(TypeSource::call(receiver, method, arg_count))
                }
                "identifier" => Some(TypeSource::call(None, node_text(func, src), arg_count)),
                "import" => parse_receiver(node, src).map(TypeSource::Receiver),
                _ => None,
            }
        }
        "member_expression" => {
            let obj = node.child_by_field_name("object")?;
            let prop = node.child_by_field_name("property")?;
            Some(TypeSource::field(
                parse_receiver(obj, src)?,
                node_text(prop, src),
            ))
        }
        "identifier" => Some(TypeSource::Alias(node_text(node, src).to_string())),
        "this" => Some(TypeSource::Receiver(ReceiverExpr::This)),
        "as_expression" | "type_assertion" | "satisfies_expression" => {
            cast_type(node, src).map(|t| TypeSource::Explicit(TypeRef::from_raw(&t)))
        }
        "subscript_expression" => node
            .child_by_field_name("object")
            .and_then(|o| parse_receiver(o, src))
            .map(TypeSource::ElementOf),
        // `c ? new A() : b`, `a ?? new B()`, `a || b`: either value.
        "ternary_expression" => Some(either_of(
            node.child_by_field_name("consequence"),
            node.child_by_field_name("alternative"),
            src,
        )),
        "binary_expression"
            if node
                .child_by_field_name("operator")
                .is_some_and(|o| matches!(o.kind(), "??" | "||")) =>
        {
            Some(either_of(
                node.child_by_field_name("left"),
                node.child_by_field_name("right"),
                src,
            ))
        }
        // `[new A(), new B()]`: an array of what it creates.
        "array" => {
            let made: Option<Vec<String>> = (named(node).into_iter())
                .filter(|e| e.kind() != "comment")
                .map(|e| created_type(Some(e).filter(|e| e.kind() == "new_expression")?, src))
                .collect();
            let mut made = made.filter(|v| !v.is_empty())?;
            made.sort_unstable();
            made.dedup();
            Some(TypeSource::Constructed(format!(
                "Array<{}>",
                made.join(" | ")
            )))
        }
        // Not `Explicit`: a later assignment replaces it.
        k if is_jsx(k) => Some(TypeSource::Receiver(ReceiverExpr::Cast(
            JSX_ELEMENT.to_string(),
        ))),
        _ => parse_literal(node).map(TypeSource::Literal),
    }
}

/// The type of a JSX value, in the namespace `jsxImportSource` names.
const JSX_ELEMENT: &str = "JSX.Element";

fn is_jsx(kind: &str) -> bool {
    matches!(
        kind,
        "jsx_element" | "jsx_self_closing_element" | "jsx_fragment"
    )
}

/// The type an operator gives whatever its operands are: `i++`, `a * b`, `!x`, `typeof x`.
/// For a call's receiver only: an argument's type must be the exact one.
// shortcut: `bigint` arithmetic reads as `number`, and neither has members of the repository;
// tell them apart if a repository extends `interface BigInt`.
fn operator_type(node: Node<'_>) -> Option<&'static str> {
    let op = node.child_by_field_name("operator")?.kind();
    Some(match (node.kind(), op) {
        ("update_expression", _) => "number",
        ("unary_expression", "!" | "delete") => "boolean",
        ("unary_expression", "typeof") => "string",
        ("unary_expression", "-" | "+" | "~") => "number",
        ("binary_expression", "+") => "string | number",
        (
            "binary_expression",
            "-" | "*" | "/" | "%" | "**" | "<<" | ">>" | ">>>" | "&" | "|" | "^",
        ) => "number",
        (
            "binary_expression",
            "==" | "!=" | "===" | "!==" | "<" | ">" | "<=" | ">=" | "instanceof" | "in",
        ) => "boolean",
        _ => return None,
    })
}

fn either_of(a: Option<Node<'_>>, b: Option<Node<'_>>, src: &[u8]) -> TypeSource {
    let infer = |n: Option<Node<'_>>| {
        n.and_then(|n| infer_expr_source(n, src))
            .unwrap_or(TypeSource::Opaque)
    };
    TypeSource::either(infer(a), infer(b))
}

/// `map(x => x.child)`: the arrow's single parameter and expression body.
fn arrow_projection(call: Node<'_>) -> Option<(Node<'_>, Node<'_>)> {
    let [arrow] = named(call.child_by_field_name("arguments")?)[..] else {
        return None;
    };
    if arrow.kind() != "arrow_function" {
        return None;
    }
    let body = arrow
        .child_by_field_name("body")
        .filter(|b| b.kind() != "statement_block")?;
    let param = match arrow.child_by_field_name("parameter") {
        Some(p) => p,
        None => match named(arrow.child_by_field_name("parameters")?)[..] {
            [p] => p.child_by_field_name("pattern")?,
            _ => return None,
        },
    };
    (param.kind() == "identifier").then_some((param, body))
}

fn parse_receiver(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    memo_receiver(node, src, 0, || parse_receiver_uncached(node, src))
}

fn parse_receiver_uncached(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let node = unwrap_await_and_parens(node);
    match node.kind() {
        // `(o as Storage).m()`, `(<Storage>o).m()`; `(s as any)` keeps the receiver `s`.
        "as_expression" | "type_assertion" => match cast_type(node, src) {
            Some(t) => Some(ReceiverExpr::Cast(t)),
            None => named(node)
                .into_iter()
                .find(|c| c.kind() != "type_arguments")
                .and_then(|inner| parse_receiver(inner, src)),
        },
        "satisfies_expression" | "non_null_expression" => node
            .named_child(0)
            .and_then(|inner| parse_receiver(inner, src)),
        "ternary_expression" => either_receiver(node, "consequence", "alternative", src),
        "binary_expression"
            if (node.child_by_field_name("operator"))
                .is_some_and(|o| matches!(o.kind(), "??" | "||")) =>
        {
            either_receiver(node, "left", "right", src)
        }
        // `xs[0].m()`: digit index keeps the position for tuples; string literal keeps quoted key
        // for index signatures / properties; other indices read the collection.
        "subscript_expression" => {
            let obj = parse_receiver(node.child_by_field_name("object")?, src)?;
            match node.child_by_field_name("index") {
                Some(idx) if idx.kind() == "number" => {
                    let s = node_text(idx, src);
                    if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) {
                        Some(ReceiverExpr::Field(Arc::new(obj), s.to_string()))
                    } else {
                        Some(obj)
                    }
                }
                Some(idx) if idx.kind() == "string" => Some(ReceiverExpr::Field(
                    Arc::new(obj),
                    node_text(idx, src).to_string(),
                )),
                _ => Some(obj),
            }
        }
        // `[new Other()].forEach(o => o.save())`: a literal array, read as its first element.
        "array" => parse_receiver(node.named_child(0)?, src),
        "this" => Some(ReceiverExpr::This),
        // `super.m()`: resolved to the base class.
        "identifier" | "super" => Some(ReceiverExpr::Ident(node_text(node, src).to_string())),
        "new_expression" => created_type(node, src).map(ReceiverExpr::Constructed),
        "member_expression" => {
            let mut root = node;
            while root.kind() == "member_expression"
                && let Some(obj) = root.child_by_field_name("object")
            {
                root = unwrap_parens(obj);
            }
            // `new B().w.foo()`, `make().w.foo()`, `(x as B).w`: a field of a computed value.
            if matches!(
                root.kind(),
                "new_expression"
                    | "call_expression"
                    | "as_expression"
                    | "non_null_expression"
                    | "subscript_expression"
                    | "await_expression"
                    | "ternary_expression"
                    | "binary_expression"
            ) {
                let obj = node.child_by_field_name("object")?;
                let prop = node_text(node.child_by_field_name("property")?, src);
                return Some(ReceiverExpr::Field(
                    Arc::new(parse_receiver(obj, src)?),
                    prop.to_string(),
                ));
            }
            field_chain(node, src, "object", "property")
        }
        "call_expression" => {
            if let Some(lookup) = lookup_call(node, src) {
                return Some(lookup);
            }
            let func = call_function(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "member_expression" => {
                    let method = node_text(func.child_by_field_name("property")?, src).to_string();
                    let receiver = func
                        .child_by_field_name("object")
                        .and_then(|o| parse_receiver(o, src));
                    // `xs.map(x => x.child)`: see `project_element`; the object is parsed once.
                    if method == "map"
                        && let Some(base) = &receiver
                        && let Some((param, body)) = arrow_projection(node)
                        && let Some(p) = parse_receiver(body, src)
                            .and_then(|b| project_element(base, node_text(param, src), b))
                    {
                        return Some(p);
                    }
                    let receiver = receiver.map(Arc::new);
                    Some(ReceiverExpr::call(receiver, method, arg_count))
                }
                "identifier" => Some(ReceiverExpr::call(None, node_text(func, src), arg_count)),
                // `(await import("./lib/b")).g()`: the namespace, named by this very text.
                "import" => Some(ReceiverExpr::Ident(node_text(node, src).to_string())),
                _ => None,
            }
        }
        // `(<p/>).toString()`: as `(x as JSX.Element)`.
        k if is_jsx(k) => Some(ReceiverExpr::Cast(JSX_ELEMENT.to_string())),
        _ => None,
    }
}

/// `(c ? a : b).m()`, `(a ?? b).m()`: either value, neither known without the other.
fn either_receiver(node: Node<'_>, a: &str, b: &str, src: &[u8]) -> Option<ReceiverExpr> {
    let side = |f: &str| {
        let of = parse_receiver(node.child_by_field_name(f)?, src)?;
        Some(Arc::new(of))
    };
    Some(ReceiverExpr::Either(side(a)?, side(b)?))
}

fn parse_args(args: Node<'_>, src: &[u8], ts: bool) -> Vec<ArgExpr> {
    read_args(args, unwrap_await_and_parens, |arg| match arg.kind() {
        "identifier" => Some(ArgExpr::Ident(node_text(arg, src).to_string())),
        "new_expression" => created_type(arg, src).map(ArgExpr::Constructed),
        "array" if ts => {
            let first = unwrap_await_and_parens(arg.named_child(0)?);
            let c = created_type(Some(first).filter(|e| e.kind() == "new_expression")?, src)?;
            Some(ArgExpr::Constructed(format!("Array<{c}>")))
        }
        "call_expression" => {
            let func = call_function(arg.child_by_field_name("function")?);
            let (receiver, name) = match func.kind() {
                "member_expression" => (
                    func.child_by_field_name("object")
                        .and_then(|o| parse_receiver(o, src)),
                    func.child_by_field_name("property")?,
                ),
                "identifier" => (None, func),
                _ => return None,
            };
            let arg_count = named_child_count(arg.child_by_field_name("arguments"));
            Some(ArgExpr::call(
                receiver.map(Arc::new),
                node_text(name, src),
                arg_count,
            ))
        }
        "arrow_function" | "function_expression" => Some(ArgExpr::Lambda {
            params: match arg.child_by_field_name("parameters") {
                Some(p) => extract_params(p, src).len(),
                None => 1,
            },
            value: None,
            at: arg.start_byte(),
            body: lambda_value(arg)
                .and_then(|b| Some((b.start_byte(), Arc::new(parse_receiver(b, src)?)))),
        }),
        _ => None,
    })
}

/// The callee of a call: `await a.m<T>(x)` parses as a call of `await a.m` with type arguments.
fn call_function(func: Node<'_>) -> Node<'_> {
    unwrap_await_and_parens(func)
}

/// Callees that hand out a dependency by its class: Angular `inject(X)` / `TestBed.inject(X)` /
/// `injector.get(X)`, NestJS `moduleRef.get(X)` / `app.get(X)` / `moduleRef.resolve(X)`.
/// React's `createContext<CartStore>(..)` / `useContext(CartContext)` read the same way: the
/// context stands for the value it carries.
const LOOKUP_CALLEES: &[&str] = &["inject", "get", "resolve", "createContext", "useContext"];

/// `inject(UserService)`, `moduleRef.get<UserService>(..)`: a lookup of a class-named
/// dependency (an explicit type argument names it first), when the callee is a lookup name.
fn lookup_call(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let func = call_function(node.child_by_field_name("function")?);
    let (method, object) = match func.kind() {
        "identifier" => (node_text(func, src), None),
        "member_expression" => (
            node_text(func.child_by_field_name("property")?, src),
            func.child_by_field_name("object"),
        ),
        _ => return None,
    };
    // The name is checked before the receiver is parsed: parsing it first and again in the
    // caller made every fluent chain cost 2^links.
    if !LOOKUP_CALLEES.contains(&method) {
        return None;
    }
    let args = node.child_by_field_name("arguments")?;
    let type_args = node.child_by_field_name("type_arguments").map(named);
    // `axios.get<User>('/u')`, `http.get<User>(url)`: a value argument other than a class or
    // token (`UserService`, `TOKENS.User`) is a request, its type argument the response body.
    // `createContext<CartStore>(null)`: the argument is the default value.
    let token_arg = method == "createContext"
        || args.named_child(0).is_none_or(|a| {
            a.kind() == "member_expression"
                || (a.kind() == "identifier" && node_text(a, src).starts_with(char::is_uppercase))
        });
    let class = match type_args.as_deref() {
        Some([t]) if t.kind() == "type_identifier" && token_arg => *t,
        Some(_) => return None,
        None => match args.named_child(0)? {
            a if a.kind() == "identifier" => a,
            // `createContext(new TodoStore())`: the default value's class.
            a if a.kind() == "new_expression" && method == "createContext" => {
                a.child_by_field_name("constructor")?
            }
            _ => return None,
        },
    };
    let class = node_text(class, src);
    class
        .starts_with(char::is_uppercase)
        .then(|| ReceiverExpr::Lookup {
            receiver: object.and_then(|o| parse_receiver(o, src)).map(Arc::new),
            method: method.to_string(),
            arg_count: named_child_count(Some(args)),
            class: class.to_string(),
        })
}

/// `App["scene"]` (in a type annotation): the field `scene` of `App`.
fn indexed_access(ann: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let ty = if ann.kind() == "type_annotation" {
        ann.named_child(0)?
    } else {
        ann
    };
    let (Some(obj), Some(index)) = (ty.named_child(0), ty.named_child(1)) else {
        return None;
    };
    let field = node_text(index, src).trim_matches(['"', '\'']);
    (ty.kind() == "lookup_type"
        && obj.kind() == "type_identifier"
        && index.kind() == "literal_type"
        && !field.is_empty())
    .then(|| TypeSource::FieldAccess {
        receiver: ReceiverExpr::Cast(node_text(obj, src).to_string()),
        field: field.to_string(),
    })
}

/// Locals a destructured parameter binds: `({ app }: Props)` reads `Props.app`, an inline
/// `({ app }: { app: App })` names the type itself.
fn destructured_param_locals(
    params: Node<'_>,
    src: &[u8],
    decl_byte: usize,
    scope_span: crate::ir::Span,
) -> Vec<LocalBinding> {
    let mut out = Vec::new();
    for p in named(params) {
        // JavaScript's `({ app })`, `(app = make())`: bound, to something unknown.
        if matches!(
            p.kind(),
            "object_pattern" | "array_pattern" | "assignment_pattern"
        ) {
            let mut names = Vec::new();
            pattern_names(p, src, &mut names);
            out.extend(names.into_iter().map(|name| LocalBinding {
                name,
                decl_byte,
                scope_span,
                source: TypeSource::Opaque,
            }));
            continue;
        }
        let (Some(pat), Some(ann)) = (
            p.child_by_field_name("pattern"),
            p.child_by_field_name("type"),
        ) else {
            continue;
        };
        let Some(ty) = ann.named_child(0) else {
            continue;
        };
        if pat.kind() == "array_pattern" && ty.kind() == "tuple_type" {
            let elems = named(ty);
            for (pos, name, is_rest) in array_slots(pat, src) {
                if is_rest {
                    continue;
                }
                if let Some(elem) = elems.get(pos) {
                    let elem_ty = elem.child_by_field_name("type").unwrap_or(*elem);
                    out.push(LocalBinding::new(
                        name,
                        decl_byte,
                        scope_span,
                        TypeSource::Explicit(TypeRef::from_raw(strip_type_colon(node_text(
                            elem_ty, src,
                        )))),
                    ));
                }
            }
            continue;
        }
        let members = (ty.kind() == "object_type").then(|| named(ty));
        for (key, name) in destructured_names(pat, src) {
            let source = match &members {
                Some(ms) => ms
                    .iter()
                    .filter(|m| m.kind() == "property_signature")
                    .find(|m| {
                        m.child_by_field_name("name")
                            .is_some_and(|n| node_text(n, src) == key)
                    })
                    .and_then(|m| m.child_by_field_name("type"))
                    .map(|t| {
                        TypeSource::Explicit(TypeRef::from_raw(strip_type_colon(node_text(t, src))))
                    }),
                None => Some(TypeSource::Within {
                    of: Box::new(TypeSource::Explicit(TypeRef::from_raw(node_text(ty, src)))),
                    path: vec![key],
                }),
            };
            if let Some(source) = source {
                out.push(LocalBinding::new(name, decl_byte, scope_span, source));
            }
        }
    }
    out
}

/// `{ a, b: c }` -> `(a, a)`, `(b, c)`: the property read and the name it binds, one level deep.
/// Binding slots of an `array_pattern`: `(position, name, is_rest)` with holes counted by `,`
/// tokens (ECMA-262 §8.6.2). Nested patterns are skipped.
fn array_slots(pat: Node<'_>, src: &[u8]) -> Vec<(usize, String, bool)> {
    let mut out = Vec::new();
    let mut pos = 0usize;
    let mut cursor = pat.walk();
    for c in pat.children(&mut cursor) {
        match c.kind() {
            "," => pos += 1,
            "identifier" => out.push((pos, node_text(c, src).to_string(), false)),
            "assignment_pattern" => {
                if let Some(id) = c.named_child(0).filter(|n| n.kind() == "identifier") {
                    out.push((pos, node_text(id, src).to_string(), false));
                }
            }
            "rest_pattern" => {
                if let Some(id) = c.named_child(0).filter(|n| n.kind() == "identifier") {
                    out.push((pos, node_text(id, src).to_string(), true));
                }
            }
            _ => {}
        }
    }
    out
}

fn destructured_names(pat: Node<'_>, src: &[u8]) -> Vec<(String, String)> {
    if pat.kind() != "object_pattern" {
        return Vec::new();
    }
    named(pat)
        .into_iter()
        .filter_map(|c| match c.kind() {
            "shorthand_property_identifier_pattern" => {
                let n = node_text(c, src).to_string();
                Some((n.clone(), n))
            }
            // `{ a = def }`
            "object_assignment_pattern" => c
                .named_child(0)
                .filter(|n| n.kind() == "shorthand_property_identifier_pattern")
                .map(|n| (node_text(n, src).to_string(), node_text(n, src).to_string())),
            "pair_pattern" => {
                let key = c.child_by_field_name("key")?;
                let value = c.child_by_field_name("value")?;
                (key.kind() == "property_identifier" && value.kind() == "identifier").then(|| {
                    (
                        node_text(key, src).to_string(),
                        node_text(value, src).to_string(),
                    )
                })
            }
            _ => None,
        })
        .collect()
}

/// The created type with its type arguments: `new Emitter<[Held]>()` -> `Emitter<[Held]>`.
/// `get log()`, `private set log(v)`: the `get`/`set` keyword may follow modifiers.
fn is_accessor(method: Node<'_>, kw: &str) -> bool {
    let mut c = method.walk();
    method
        .children(&mut c)
        .take_while(|k| k.kind() != "property_identifier")
        .any(|k| k.kind() == kw)
}

/// The only value a function gives: an arrow's expression body, the operand of its one `return`.
fn lambda_value(func: Node<'_>) -> Option<Node<'_>> {
    let body = func.child_by_field_name("body")?;
    if body.kind() != "statement_block" {
        return Some(body);
    }
    match body_returns(body, "return_statement")[..] {
        [ret] => ret.named_child(0),
        _ => None,
    }
}

/// The untyped parameters of a function that is part of a typed value: `return (c) => ..` in a
/// function that returns `Handler`, `const p: Plugin = { hook(c) {..} }`, `use({ onError: (c) =>
/// .. })`, `<List onPick={({ item }) => ..} />`.
fn given_params(func: Node<'_>, src: &[u8]) -> Vec<LocalBinding> {
    // The parameter, the member read off it and the name it binds.
    let mut untyped: Vec<(usize, Option<String>, String)> = Vec::new();
    let params = func
        .child_by_field_name("parameters")
        .map_or(Vec::new(), named);
    for (i, p) in params.into_iter().enumerate() {
        let Some(pat) = p.child_by_field_name("pattern") else {
            continue;
        };
        if p.child_by_field_name("type").is_none() {
            match pat.kind() {
                "identifier" => untyped.push((i, None, node_text(pat, src).to_string())),
                _ => untyped.extend(
                    (destructured_names(pat, src).into_iter())
                        .map(|(key, name)| (i, Some(key), name)),
                ),
            }
        }
    }
    if let Some(p) = func.child_by_field_name("parameter") {
        untyped.push((0, None, node_text(p, src).to_string()));
    }
    if untyped.is_empty() {
        return Vec::new();
    }
    let Some((of, path)) = surrounding_type(func, src) else {
        return Vec::new();
    };
    // `xs.map((x) => ..)`: `x` is bound as a callback's parameter.
    let direct = path.is_empty() && matches!(of, TypeSource::CallbackParam { .. });
    (untyped.into_iter())
        .filter(|(_, key, _)| !direct || key.is_some())
        .map(|(i, key, name)| {
            let mut of = of.clone();
            let mut path = path.clone();
            match &mut of {
                TypeSource::CallbackParam { param_index, .. } if direct => *param_index = Some(i),
                _ => path.push(format!("({i})")),
            }
            path.extend(key);
            bound_in(
                func,
                name,
                TypeSource::Within {
                    of: Box::new(of),
                    path,
                },
            )
        })
        .collect()
}

/// The type written around a value and the way from it to the value (see
/// [`TypeSource::Within`]).
fn surrounding_type(value: Node<'_>, src: &[u8]) -> Option<(TypeSource, Vec<String>)> {
    let written = |n: Node<'_>, field: &str| {
        let t = strip_type_colon(node_text(n.child_by_field_name(field)?, src));
        Some(TypeSource::Explicit(TypeRef::from_raw(t)))
    };
    let key = |n: Node<'_>, field: &str| {
        let k = n.child_by_field_name(field)?;
        (k.kind() != "computed_property_name")
            .then(|| node_text(k, src).trim_matches(['"', '\'']).to_string())
    };
    let argument = |method: &str, receiver, arg_index, arg_count| TypeSource::CallbackParam {
        receiver,
        method: method.to_string(),
        arg_count,
        arg_index,
        param_index: None,
    };
    let mut path = Vec::new();
    if value.kind() == "method_definition" {
        path.push(key(value, "name")?);
    }
    let mut at = value;
    let of = loop {
        let up = at.parent()?;
        match up.kind() {
            "parenthesized_expression"
            | "ternary_expression"
            | "binary_expression"
            | "object"
            | "jsx_expression" => {}
            "pair" => path.push(key(up, "key")?),
            "array" => path.push("[]".to_string()),
            "as_expression" | "satisfies_expression" => {
                break TypeSource::Explicit(TypeRef::from_raw(&cast_type(up, src)?));
            }
            "variable_declarator" | "public_field_definition" => break written(up, "type")?,
            "return_statement" | "arrow_function" => {
                let func = std::iter::successors(Some(up), |n| n.parent())
                    .find(|n| NESTED_FN_KINDS.contains(&n.kind()))?;
                match written(func, "return_type") {
                    Some(t) => break t,
                    None => path.push("()".to_string()),
                }
                if func.kind() == "method_definition" {
                    path.push(key(func, "name")?);
                }
                at = func;
                continue;
            }
            "arguments" => {
                let call = up.parent().filter(|c| c.kind() == "call_expression")?;
                let func = call_function(call.child_by_field_name("function")?);
                let args = named(up);
                let i = args.iter().position(|a| *a == at)?;
                let named_call = |func: Node<'_>| match func.kind() {
                    "identifier" => Some((node_text(func, src), None)),
                    "member_expression" => {
                        let on = func.child_by_field_name("object")?;
                        let on = parse_receiver(on, src)?;
                        let name = func.child_by_field_name("property")?;
                        Some((node_text(name, src), Some(on)))
                    }
                    _ => None,
                };
                // `make(o)((c) => ..)`: parameter `i` of what `make` returns.
                if func.kind() == "call_expression" {
                    let inner = call_function(func.child_by_field_name("function")?);
                    let (method, receiver) = named_call(inner)?;
                    path.push(format!("({i})"));
                    break TypeSource::call(
                        receiver,
                        method,
                        func.child_by_field_name("arguments").map(named)?.len(),
                    );
                }
                let (name, on) = named_call(func)?;
                break argument(name, on, i, args.len());
            }
            "jsx_attribute" => {
                path.push(node_text(up.named_child(0)?, src).to_string());
                let tag = up.parent()?.child_by_field_name("name")?;
                let name = node_text(tag, src);
                if tag.kind() != "identifier" || !name.starts_with(char::is_uppercase) {
                    return None;
                }
                break argument(name, None, 0, 1);
            }
            _ => return None,
        }
        at = up;
    };
    path.reverse();
    Some((of, path))
}

/// The type of an object literal, written out; `None` where a part of it cannot be named.
fn object_type(obj: Node<'_>, src: &[u8]) -> Option<String> {
    let text = |n| node_text(n, src);
    let mut own = Vec::new();
    let mut spread = String::new();
    for m in named(obj) {
        match m.kind() {
            "pair" => {
                let key = m.child_by_field_name("key")?;
                if matches!(key.kind(), "property_identifier" | "string") {
                    let ty = written_value(m.child_by_field_name("value")?, src);
                    own.push(format!("{}: {ty}", text(key)));
                }
            }
            "shorthand_property_identifier" => own.push(format!("{0}: typeof {0}", text(m))),
            "method_definition" => {
                let name = text(m.child_by_field_name("name")?);
                let ty = match is_accessor(m, "get") || is_accessor(m, "set") {
                    true => "any".to_string(),
                    false => written_value(m, src),
                };
                own.push(format!("{name}: {ty}"));
            }
            "spread_element" => {
                let of = m.named_child(0).filter(|n| n.kind() == "identifier")?;
                spread.push_str(&format!(" & typeof {}", text(of)));
            }
            _ => {}
        }
    }
    Some(format!("{{ {} }}{spread}", own.join("; ")).replace('\n', " "))
}

/// The type of a value in an object literal, written out.
fn written_value(value: Node<'_>, src: &[u8]) -> String {
    let value = unwrap_await_and_parens(value);
    let text = node_text(value, src);
    let ty = match value.kind() {
        "identifier" => Some(format!("typeof {text}")),
        "member_expression" if text.chars().all(|c| is_ident_dollar(c) || c == '.') => {
            Some(format!("typeof {text}"))
        }
        "new_expression" => created_type(value, src),
        "as_expression" => cast_type(value, src),
        "object" => object_type(value, src),
        "arrow_function" | "function_expression" | "method_definition" => {
            let ret = (value.child_by_field_name("return_type"))
                .map_or("any", |t| strip_type_colon(node_text(t, src)));
            // `any`, not `any[]`: `judge_structure` tells the function of a value by it.
            Some(format!("(...args: any) => {ret}"))
        }
        "string" | "template_string" => Some("string".to_string()),
        "number" => Some("number".to_string()),
        "true" | "false" => Some("boolean".to_string()),
        _ => None,
    };
    ty.unwrap_or_else(|| "any".to_string())
}

/// The type source of what a function returns.
fn returned_source(expr: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    match unwrap_await_and_parens(expr) {
        o if o.kind() == "object" => {
            object_type(o, src).map(|t| TypeSource::Explicit(TypeRef::from_raw(&t)))
        }
        _ => infer_expr_source(expr, src),
    }
}

/// The names declared in the blocks of `body` around `at`, those of `body` itself left out.
fn block_names<'a>(at: Node<'_>, body: Node<'_>, src: &'a [u8], out: &mut Vec<&'a str>) {
    let blocks = std::iter::successors(at.parent(), |n| n.parent()).take_while(|n| *n != body);
    for b in blocks.filter(|b| b.kind() == "statement_block") {
        for d in named(b)
            .into_iter()
            .filter(|d| d.kind() == "lexical_declaration")
        {
            let names = (named(d).into_iter()).filter_map(|v| v.child_by_field_name("name"));
            // `const { a, b: c } = ..`: its keys too, which only leaves more unknown.
            out.extend(names.flat_map(|n| node_text(n, src).split(|c| !is_ident_dollar(c))));
        }
    }
    out.retain(|n| !n.is_empty());
}

/// What an unannotated function returns: an arrow's expression body, or every `return` of the
/// body (not of a nested function), a type only where all agree. Read at the last one: an
/// earlier `return` naming a value declared in either one's block is unknown there.
fn body_return<'a>(body: Node<'a>, src: &[u8]) -> Option<(Node<'a>, TypeSource)> {
    if body.kind() != "statement_block" {
        return Some((body, returned_source(body, src)?));
    }
    let mut all = TypeSource::Literal(PrimitiveType::Null);
    let exprs: Vec<_> = (body_returns(body, "return_statement").into_iter())
        .filter_map(|r| r.named_child(0))
        .collect();
    let last = *exprs.last()?;
    let mut ends = Vec::new();
    block_names(last, body, src, &mut ends);
    for &expr in &exprs {
        let mut names = Vec::new();
        if expr != last {
            names.clone_from(&ends);
            block_names(expr, body, src, &mut names);
        }
        let hidden = !names.is_empty()
            && (node_text(expr, src).split(|c| !is_ident_dollar(c))).any(|w| names.contains(&w));
        let source = (!hidden).then(|| returned_source(expr, src)).flatten();
        all = TypeSource::either(all, source.unwrap_or(TypeSource::Opaque));
    }
    (!all.is_null() && !matches!(all, TypeSource::Opaque)).then_some((last, all))
}

/// The binding `RETURN_LOCAL` an unannotated function's return type is read from (see
/// [`body_return`]), resolved in the function's scope at its `return`.
fn return_local(
    unannotated: bool,
    body: Option<Node<'_>>,
    func: Node<'_>,
    src: &[u8],
) -> Option<LocalBinding> {
    let (expr, source) = body
        .filter(|_| unannotated)
        .and_then(|b| body_return(b, src))?;
    Some(LocalBinding::new(
        RETURN_LOCAL,
        expr.start_byte(),
        node_span(func),
        source,
    ))
}

fn constructed_type(node: Node<'_>, src: &[u8]) -> Option<TypeRef> {
    if node.kind() != "new_expression" {
        return None;
    }
    let ctor = node_text(node.child_by_field_name("constructor")?, src);
    let args = node
        .child_by_field_name("type_arguments")
        .map_or("", |t| node_text(t, src));
    Some(TypeRef::from_raw(&format!("{ctor}{args}")))
}

/// Whether an initializer means the same read in the class as in the method assigning it: it
/// names no local (a free call, `this` chains, a type's static member).
fn class_scoped(source: &TypeSource) -> bool {
    fn rooted(r: Option<&ReceiverExpr>) -> bool {
        match r {
            None | Some(ReceiverExpr::This) => true,
            Some(ReceiverExpr::FieldChain(p)) => p.first().is_some_and(|f| f == "this"),
            Some(ReceiverExpr::Ident(n)) => n.starts_with(char::is_uppercase),
            Some(
                ReceiverExpr::CallChain { receiver, .. } | ReceiverExpr::Lookup { receiver, .. },
            ) => rooted(receiver.as_deref()),
            _ => false,
        }
    }
    match source {
        TypeSource::CallReturn { receiver, .. } => rooted(receiver.as_ref()),
        TypeSource::FieldAccess { receiver, .. } | TypeSource::Receiver(receiver) => {
            rooted(Some(receiver))
        }
        TypeSource::Literal(_) | TypeSource::Explicit(_) => true,
        TypeSource::OneOf(all) => all.iter().all(class_scoped),
        _ => false,
    }
}

fn unwrap_await_and_parens(mut node: Node<'_>) -> Node<'_> {
    loop {
        node = unwrap_parens(node);
        if node.kind() == "await_expression"
            && let Some(inner) = node.named_child(0)
        {
            node = inner;
            continue;
        }
        break;
    }
    node
}

/// Target type of `o as Storage` / `<Storage>o`, unless it erases the type (`any`, `unknown`).
fn cast_type(node: Node<'_>, src: &[u8]) -> Option<String> {
    let ty = match node.kind() {
        "type_assertion" => node.named_child(0)?.named_child(0)?,
        _ => node.named_child(1)?,
    };
    let text = node_text(ty, src).trim();
    (!matches!(text, "any" | "unknown" | "const" | "never")).then(|| text.to_string())
}

/// Records the function `val` that `node` gives `owner` as its member `name` (a free function
/// without an owner), and walks its body in the type `cur_type`.
fn function_member(
    node: Node<'_>,
    name: &str,
    val: Node<'_>,
    src: &[u8],
    (owner, cur_type): (Option<&str>, Option<&str>),
    facts: &mut FileFacts,
) {
    let params = val
        .child_by_field_name("parameters")
        .map(|p| extract_params(p, src))
        .unwrap_or_default();
    let body = val.child_by_field_name("body");
    let return_type = val
        .child_by_field_name("return_type")
        .map(|t| TypeRef::from_raw(strip_type_colon(node_text(t, src))))
        .or_else(|| body.and_then(|b| constructed_type(b, src)));
    let idx = facts.symbols.len();
    facts.symbols.push(SymbolDef {
        name: name.to_string(),
        owner_type: owner.map(str::to_string),
        trait_name: None,
        kind: SymbolKind::function(owner.is_some()),
        locals: return_local(return_type.is_none(), body, node, src)
            .into_iter()
            .collect(),
        params,
        return_type,
        signature: compact_signature(src, node, body.map(|b| b.start_byte())),
        span: node_span(node),
        decl: arrow_decl(val, exported(node, src), src),
    });
    walk(val, src, cur_type, Some(idx), facts);
}

fn strip_type_colon(s: &str) -> &str {
    s.trim().strip_prefix(':').unwrap_or(s).trim()
}

fn extract_prototype_owner(left: Node<'_>, src: &[u8]) -> Option<String> {
    let target = match left.kind() {
        "member_expression" | "subscript_expression" => left.child_by_field_name("object")?,
        _ => return None,
    };
    if target.kind() != "member_expression" {
        return None;
    }
    let prop = target.child_by_field_name("property")?;
    if node_text(prop, src) != "prototype" {
        return None;
    }
    let owner = target.child_by_field_name("object")?;
    if owner.kind() == "identifier" {
        Some(node_text(owner, src).to_string())
    } else {
        None
    }
}

/// The union a variable is declared with at byte `at`, with that declaration's scope: the latest
/// visible explicit local, else a parameter. Only a union of 2 or more parts counts.
// shortcut: a then-branch narrowing (one class) is the latest Explicit binding there, so a union
// assigned inside that branch is not narrowed again; upgrade if nested narrowing matters.
fn ts_declared_union(sym: &SymbolDef, name: &str, at: usize) -> Option<(String, Span)> {
    let local = sym
        .locals
        .iter()
        .filter(|b| b.name == name && b.decl_byte < at && at <= b.scope_span.end_byte)
        .filter_map(|b| match &b.source {
            TypeSource::Explicit(tr) => Some((b.decl_byte, tr.raw.clone(), b.scope_span)),
            _ => None,
        })
        .max_by_key(|(d, ..)| *d);
    let (raw, span) = match local {
        Some((_, raw, span)) => (raw, span),
        None => {
            let p = sym.params.iter().find(|p| p.name == name)?;
            (p.type_ref.as_ref()?.raw.clone(), sym.span)
        }
    };
    (ts_union_members(&raw).len() >= 2).then_some((raw, span))
}
