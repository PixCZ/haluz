use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, Import, LangId, LocalBinding, ParamDef, PrimitiveType,
    ReceiverExpr, Span, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    normalize_type_name,
};
use crate::lang::{
    LanguageLayer, compact_signature, constructor_call, find_enclosing_scope, memo_receiver,
    method_ref, named, named_child_count, node_span, node_text, path_receiver, receiver_link,
    type_alias_import, unwrap_parens, written_type,
};

pub struct CLayer;
pub struct CppLayer;

impl LanguageLayer for CLayer {
    fn id(&self) -> LangId {
        LangId::C
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["c", "h"]
    }

    fn ts_language(&self, ext: &str) -> Option<Language> {
        // `.h` is shared by C and C++; the C++ grammar also parses C headers, while the C
        // grammar loses every class and namespace in a C++ header.
        if ext.eq_ignore_ascii_case("h") {
            return Some(tree_sitter_cpp::LANGUAGE.into());
        }
        Some(tree_sitter_c::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        extract_c_cpp(LangId::C, path, source, tree)
    }
}

impl LanguageLayer for CppLayer {
    fn id(&self) -> LangId {
        LangId::Cpp
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["cpp", "cc", "cxx", "hpp", "hh", "hxx"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_cpp::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        extract_c_cpp(LangId::Cpp, path, source, tree)
    }
}

fn extract_c_cpp(lang: LangId, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
    let mut facts = FileFacts::empty(path, lang);
    walk(tree.root_node(), source, None, None, &mut facts);
    facts
}

fn walk(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "using_declaration" => {
            let txt = node_text(node, src).trim_end_matches(';').trim();
            if let Some(last) = txt.split_whitespace().last() {
                let short = normalize_type_name(last);
                if !short.is_empty() {
                    facts.imports.push(Import {
                        local_name: short.clone(),
                        original_name: short,
                        module_path: last.to_string(),
                    });
                }
            }
            return;
        }
        // `using Alias = Order;`
        "alias_declaration" => {
            if let (Some(n), Some(t)) = (
                node.child_by_field_name("name"),
                node.child_by_field_name("type"),
            ) {
                type_alias(node, facts, node_text(n, src), node_text(t, src));
            }
        }
        // `typedef Order Alias;` (a typedef of a struct body names the struct instead).
        "type_definition" => {
            if let (Some(t), Some(d)) = (
                node.child_by_field_name("type")
                    .filter(|t| t.kind() == "type_identifier"),
                // `typedef Order* OrderPtr;` too: a pointer's methods are the type's.
                node.child_by_field_name("declarator")
                    .and_then(|mut d| {
                        while d.kind() == "pointer_declarator" {
                            d = d.child_by_field_name("declarator")?;
                        }
                        Some(d)
                    })
                    .filter(|d| d.kind() == "type_identifier"),
            ) {
                type_alias(node, facts, node_text(d, src), node_text(t, src));
            }
        }
        "class_specifier" | "struct_specifier" | "union_specifier" | "enum_specifier" => {
            // A local `enum { limit = 3 }` hides a function `limit`; `enum class` does not.
            let scoped = (node.child(1)).is_some_and(|c| matches!(c.kind(), "class" | "struct"));
            if let (Some(sym_idx), "enum_specifier", false) = (cur_sym, node.kind(), scoped) {
                let scope = find_enclosing_scope(node);
                let list = node.child_by_field_name("body").map(named);
                for e in list.unwrap_or_default() {
                    if let Some(n) = e.child_by_field_name("name") {
                        let at = e.start_byte();
                        bind(n, TypeSource::Opaque, at, scope, src, sym_idx, facts);
                    }
                }
            }
            // `typedef struct { .. } Point;`: the anonymous body takes the typedef's name.
            let Some(name_node) = node.child_by_field_name("name").or_else(|| {
                node.parent()
                    .filter(|p| p.kind() == "type_definition")
                    .and_then(|p| p.child_by_field_name("declarator"))
                    .filter(|d| d.kind() == "type_identifier")
            }) else {
                return;
            };
            let body = node.child_by_field_name("body");
            if body.is_none() {
                return;
            }
            let type_name = normalize_type_name(node_text(name_node, src));
            let kind = match node.kind() {
                "struct_specifier" | "union_specifier" => TypeKind::Struct,
                "enum_specifier" => TypeKind::Enum,
                _ => TypeKind::Class,
            };
            let mut supertypes = Vec::new();
            let mut fields = Vec::new();
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if child.kind() == "base_class_clause" {
                    let mut bcur = child.walk();
                    for sub in child.named_children(&mut bcur) {
                        if matches!(
                            sub.kind(),
                            "type_identifier" | "qualified_identifier" | "template_type"
                        ) {
                            let norm = normalize_type_name(node_text(sub, src));
                            if !norm.is_empty() && !supertypes.contains(&norm) {
                                supertypes.push(norm);
                            }
                        }
                    }
                }
            }
            if let Some(b) = body {
                let mut bcur = b.walk();
                for member in b.named_children(&mut bcur) {
                    // A constructor's declaration has no type, so it parses as a `declaration`.
                    if matches!(member.kind(), "field_declaration" | "declaration") {
                        extract_field_or_proto(member, src, Some(&type_name), &mut fields, facts);
                    } else if member.kind() == "enumerator"
                        && let Some(n) = member.child_by_field_name("name")
                    {
                        fields.push(FieldDef {
                            init: None,
                            name: node_text(n, src).to_string(),
                            type_ref: None,
                            span: node_span(member),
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
            if let Some(b) = body {
                let mut bcur = b.walk();
                for child in b.named_children(&mut bcur) {
                    walk(child, src, Some(&type_name), None, facts);
                }
            }
            return;
        }
        "function_definition" => {
            let Some(decl) = node.child_by_field_name("declarator") else {
                return;
            };
            let Some((fn_decl, owner_from_qual, name)) = unwrap_fn_declarator(decl, src) else {
                return;
            };
            let owner = owner_from_qual.or_else(|| cur_type.map(str::to_string));
            let kind = fn_kind(owner.as_deref(), &name);
            // `auto make() -> Order`: the trailing return type names the type.
            let trailing = named(fn_decl)
                .into_iter()
                .find(|c| c.kind() == "trailing_return_type")
                .and_then(|t| t.named_child(0));
            let return_type = trailing
                .or_else(|| node.child_by_field_name("type"))
                .map(|t| result_type(t, owner.as_deref(), src));
            let params = fn_decl
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src))
                .unwrap_or_default();
            let body = node.child_by_field_name("body");
            let sig = compact_signature(src, node, body.map(|b| b.start_byte()));
            let sym_idx = facts.symbols.len();
            let owner_clone = owner.clone();
            facts.symbols.push(SymbolDef {
                name,
                owner_type: owner,
                trait_name: None,
                kind,
                params,
                return_type,
                signature: sig,
                span: node_span(node),
                locals: Vec::new(),
                decl: Default::default(),
            });
            let scope = node_span(node);
            for list in template_params(node) {
                bind_params(list, scope, &PARAMS, src, sym_idx, facts);
            }
            // `int status = 0`, left out of `params`.
            if let Some(list) = fn_decl.child_by_field_name("parameters") {
                bind_params(list, scope, &PARAMS[1..], src, sym_idx, facts);
            }
            // `: Base(id), peer(new User(id))` runs before the body.
            let inits = named(node)
                .into_iter()
                .filter(|c| c.kind() == "field_initializer_list");
            for b in inits.chain(body) {
                walk(b, src, owner_clone.as_deref(), Some(sym_idx), facts);
            }
            return;
        }
        // `: User(id)`: a base's or, delegating, the class's own constructor. shortcut:
        // `user(id)`, a member's, is no construction of its type here; add it when asked for.
        "field_initializer" => {
            let mut parts = named(node).into_iter();
            if let (Some(name), Some(args)) = (parts.next(), parts.next())
                && matches!(
                    name.kind(),
                    "field_identifier" | "template_method" | "qualified_identifier"
                )
                && node_text(name, src).starts_with(|c: char| c.is_ascii_uppercase())
            {
                let args = parse_args(args, src);
                (facts.calls).extend(constructor_call(
                    name,
                    Some(name),
                    args,
                    src,
                    cur_type,
                    cur_sym,
                ));
            }
        }
        // `User{1, "k"}`.
        "compound_literal_expression" => {
            let ty = node
                .child_by_field_name("type")
                .filter(|t| is_class_type(*t));
            let args = node
                .child_by_field_name("value")
                .map(|v| parse_args(v, src));
            facts.calls.extend(constructor_call(
                node,
                ty,
                args.unwrap_or_default(),
                src,
                cur_type,
                cur_sym,
            ));
        }
        "field_declaration" => constructed_object(node, src, cur_type, cur_sym, facts),
        "declaration" => {
            constructed_object(node, src, cur_type, cur_sym, facts);
            if let Some(sym_idx) = cur_sym {
                extract_local(node, src, sym_idx, facts);
            } else if cur_type.is_none()
                && !(node.child_by_field_name("type").is_some_and(is_class_type)
                    && node
                        .child_by_field_name("declarator")
                        .is_some_and(is_object)
                    && matches!(facts.path.extension(), Some(x) if x == "cpp" || x == "cc" || x == "cxx"))
            {
                // `void item_free(item *it);`: a prototype of a free function; not so
                // `Foo g_foo(kDefault);`, which a source file writes for an object.
                extract_field_or_proto(node, src, None, &mut Vec::new(), facts);
            }
        }
        // `catch (Err& e)`: `e` is a local of the clause.
        "catch_clause" => {
            if let (Some(sym_idx), Some(params)) = (cur_sym, node.child_by_field_name("parameters"))
            {
                bind_params(params, node_span(node), &PARAMS, src, sym_idx, facts);
            }
        }
        "lambda_expression" => {
            if let Some(sym_idx) = cur_sym {
                let scope = node_span(node);
                if let Some(params) = (node.child_by_field_name("declarator"))
                    .and_then(|d| d.child_by_field_name("parameters"))
                {
                    bind_params(params, scope, &PARAMS, src, sym_idx, facts);
                }
                // `[size = 3]`.
                for c in (node.child_by_field_name("captures").map(named)).unwrap_or_default() {
                    if let Some(name) = c.child_by_field_name("left") {
                        let at = c.start_byte();
                        bind(name, TypeSource::Opaque, at, scope, src, sym_idx, facts);
                    }
                }
            }
        }
        "for_range_loop" => {
            if let (Some(sym_idx), Some(ty), Some(decl), Some(over)) = (
                cur_sym,
                node.child_by_field_name("type"),
                node.child_by_field_name("declarator"),
                node.child_by_field_name("right"),
            ) {
                let source = match is_auto(ty, src) {
                    false => TypeSource::Explicit(TypeRef::from_raw(node_text(ty, src))),
                    true => {
                        parse_receiver(over, src).map_or(TypeSource::Opaque, TypeSource::ElementOf)
                    }
                };
                let scope = node_span(node);
                bind(decl, source, over.end_byte(), scope, src, sym_idx, facts);
            }
        }
        // `connect(&Widget::onClick)`, `{"list", cmd_list}`, `.exec = cmd_exec`.
        "identifier" if is_value(node, src) => {
            (facts.method_refs).push(method_ref(node, node, None, src, cur_type, cur_sym));
        }
        "qualified_identifier" if is_value(node, src) => {
            let (mut name, mut scope) = (node, None);
            while name.kind() == "qualified_identifier" {
                scope = name.child_by_field_name("scope");
                match name.child_by_field_name("name") {
                    Some(n) => name = n,
                    None => return,
                }
            }
            let recv = scope.and_then(|s| path_receiver(s, src));
            (facts.method_refs).push(method_ref(node, name, recv, src, cur_type, cur_sym));
        }
        "call_expression" => {
            extract_call(node, src, cur_type, cur_sym, facts);
        }
        "new_expression" => {
            let args = node
                .child_by_field_name("arguments")
                .map(|a| parse_args(a, src))
                .unwrap_or_default();
            let ty = node.child_by_field_name("type");
            facts
                .calls
                .extend(constructor_call(node, ty, args, src, cur_type, cur_sym));
        }
        _ => {}
    }

    let refs = facts.method_refs.len();
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, facts);
    }
    let lambda = node.kind() == "lambda_expression";
    if lambda && cur_sym.is_none() && facts.method_refs.len() > refs {
        let mut own = Vec::new();
        bound_names(node, src, &mut own);
        super::drop_bound_refs(facts, refs, &own);
    }
}

/// The parameters and locals `node` declares at any depth.
fn bound_names(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let field = match node.kind() {
        "parameter_declaration"
        | "optional_parameter_declaration"
        | "declaration"
        | "init_declarator"
        | "for_range_loop" => "declarator",
        "lambda_capture_initializer" => "left",
        "enumerator" => "name",
        _ => "",
    };
    let mut cursor = node.walk();
    for d in node.children_by_field_name(field, &mut cursor) {
        out.push(extract_declarator_ident(d, src));
    }
    for c in named(node) {
        bound_names(c, src, out);
    }
}

fn is_class_type(t: Node<'_>) -> bool {
    matches!(
        t.kind(),
        "type_identifier" | "qualified_identifier" | "template_type"
    )
}

/// `User u(id);` in a function: the grammar reads a prototype whose parameters are unnamed types.
fn is_object(decl: Node<'_>) -> bool {
    let params = decl
        .child_by_field_name("parameters")
        .map(named)
        .unwrap_or_default();
    decl.kind() == "function_declarator"
        && (decl.child_by_field_name("declarator")).is_some_and(|d| d.kind() == "identifier")
        && !params.is_empty()
        && params.iter().all(|p| {
            p.kind() == "parameter_declaration"
                && p.named_child_count() == 1
                && p.child_by_field_name("type").is_some_and(is_class_type)
        })
}

/// `User a(1), b{2}, c;`: each object declared of a class runs a constructor of it.
fn constructed_object(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let Some(ty) = node
        .child_by_field_name("type")
        .filter(|t| is_class_type(*t))
    else {
        return;
    };
    let c_file = facts.path.extension().is_some_and(|x| x == "c");
    let mut cursor = node.walk();
    for d in node.children_by_field_name("declarator", &mut cursor) {
        let args = match d.kind() {
            // `User *p{nullptr}`, `User &r{u}` construct nothing.
            "init_declarator" => match d.child_by_field_name("value") {
                Some(v)
                    if matches!(v.kind(), "argument_list" | "initializer_list")
                        && (d.child_by_field_name("declarator")).is_some_and(|n| {
                            matches!(n.kind(), "identifier" | "qualified_identifier")
                        }) =>
                {
                    parse_args(v, src)
                }
                _ => continue,
            },
            "field_identifier" => match node.child_by_field_name("default_value") {
                Some(v) if v.kind() == "initializer_list" => parse_args(v, src),
                _ => continue,
            },
            "function_declarator" if cur_sym.is_some() && is_object(d) => d
                .child_by_field_name("parameters")
                .map(named)
                .unwrap_or_default()
                .into_iter()
                .map(|p| ArgExpr::Ident(node_text(p, src).to_string()))
                .collect(),
            "identifier" if !c_file && !node_text(node, src).starts_with("extern") => Vec::new(),
            _ => continue,
        };
        facts
            .calls
            .extend(constructor_call(ty, Some(ty), args, src, cur_type, cur_sym));
    }
}

fn extract_field_or_proto(
    member: Node<'_>,
    src: &[u8],
    owner: Option<&str>,
    fields: &mut Vec<FieldDef>,
    facts: &mut FileFacts,
) {
    let type_node = member.child_by_field_name("type");
    let type_str = type_node.map(|t| node_text(t, src)).unwrap_or("");
    let Some(decl) = member.child_by_field_name("declarator") else {
        return;
    };
    if let Some((fn_decl, scope, name)) = unwrap_fn_declarator(decl, src) {
        // `Foo* Foo::instance(nullptr);` gives a static field its value; no prototype is qualified.
        if owner.is_none() && scope.is_some() {
            return;
        }
        let owner = owner.map(str::to_string);
        let params = fn_decl
            .child_by_field_name("parameters")
            .map(|p| extract_params(p, src))
            .unwrap_or_default();
        let return_type = type_node.map(|t| result_type(t, owner.as_deref(), src));
        facts.symbols.push(SymbolDef {
            kind: fn_kind(owner.as_deref(), &name),
            name,
            owner_type: owner,
            trait_name: None,
            params,
            return_type,
            signature: compact_signature(src, member, None),
            span: node_span(member),
            locals: Vec::new(),
            decl: Default::default(),
        });
    } else if !type_str.is_empty() {
        let name = extract_declarator_ident(decl, src);
        if !name.is_empty() {
            fields.push(FieldDef {
                init: None,
                name,
                type_ref: Some(TypeRef::from_raw(type_str)),
                span: node_span(member),
            });
        }
    }
}

/// The parameter lists of the templates around `node`.
fn template_params<'a>(node: Node<'a>) -> impl Iterator<Item = Node<'a>> {
    std::iter::successors(node.parent(), Node::parent)
        .filter(|p| p.kind() == "template_declaration")
        .filter_map(|p| p.child_by_field_name("parameters"))
}

/// The type a function returns; `Ptr<T>` in `template <class T> class Ptr` is that class itself.
fn result_type(ty: Node<'_>, owner: Option<&str>, src: &[u8]) -> TypeRef {
    let name = ty
        .child_by_field_name("name")
        .filter(|n| Some(node_text(*n, src)) == owner);
    let args: Vec<&str> = (ty.child_by_field_name("arguments").map(named))
        .unwrap_or_default()
        .into_iter()
        .map(|a| node_text(a, src))
        .collect();
    let own = |list: Node<'_>| {
        let params = named(list).into_iter().map(|p| {
            let n = (p.child_by_field_name("name")).or_else(|| p.named_child(0));
            n.map_or("", |n| node_text(n, src))
        });
        params.eq(args.iter().copied())
    };
    match name.filter(|_| template_params(ty).any(own)) {
        Some(n) => TypeRef::from_raw(node_text(n, src)),
        None => TypeRef::from_raw(node_text(ty, src)),
    }
}

fn fn_kind(owner: Option<&str>, name: &str) -> SymbolKind {
    match owner {
        Some(o) if o == name => SymbolKind::Constructor,
        Some(_) => SymbolKind::Method,
        None => SymbolKind::Function,
    }
}

fn unwrap_fn_declarator<'a>(
    mut node: Node<'a>,
    src: &[u8],
) -> Option<(Node<'a>, Option<String>, String)> {
    loop {
        match node.kind() {
            "function_declarator" => {
                let mut inner = node.child_by_field_name("declarator")?;
                let mut scope = None;
                // `Outer::Inner::run` nests: the class is the last scope, `Inner`.
                while inner.kind() == "qualified_identifier" {
                    scope = (inner.child_by_field_name("scope"))
                        .map(|s| normalize_type_name(node_text(s, src)));
                    inner = inner.child_by_field_name("name")?;
                }
                // `int (*pick(int k))(int)` returns a function pointer.
                if inner.kind() == "parenthesized_declarator" {
                    node = inner.named_child(0)?;
                    continue;
                }
                let named = scope.is_some()
                    || matches!(
                        inner.kind(),
                        "identifier" | "field_identifier" | "operator_name" | "destructor_name"
                    );
                return named.then(|| (node, scope, node_text(inner, src).to_string()));
            }
            "pointer_declarator" => node = node.child_by_field_name("declarator")?,
            // `Foo& f()`: a `reference_declarator` has no `declarator` field.
            "reference_declarator" => node = node.named_child(0)?,
            _ => return None,
        }
    }
}

/// An alias `name` of `target` declared by `node`, with the bytes it is meant in: from it to its
/// block's end, a whole class body, or (`None`) its namespace. A member alias
/// (`using value_type = T;` in a class) is scoped to the class, so it makes no import.
fn type_alias(node: Node<'_>, facts: &mut FileFacts, name: &str, target: &str) {
    let mut up = node.parent();
    while let Some(p) = up.filter(|p| {
        !matches!(
            p.kind(),
            "compound_statement"
                | "field_declaration_list"
                | "declaration_list"
                | "translation_unit"
        )
    }) {
        up = p.parent();
    }
    let scope = match up.map(|p| (p.kind(), p.start_byte(), p.end_byte())) {
        Some(("compound_statement", _, e)) => Some((node.start_byte(), e)),
        Some(("field_declaration_list", b, e)) => Some((b, e)),
        _ => None,
    };
    let member = scope.is_some_and(|(b, _)| b < node.start_byte());
    if !member {
        type_alias_import(facts, name, target);
    }
    let (name, target) = (name.trim(), normalize_type_name(target));
    if !name.is_empty() && !target.is_empty() && name != target {
        let at = node.start_byte();
        facts
            .generics
            .aliases
            .push((name.to_string(), target, at, scope));
    }
}

fn extract_declarator_ident(mut node: Node<'_>, src: &[u8]) -> String {
    loop {
        match node.kind() {
            "identifier" | "field_identifier" => return node_text(node, src).to_string(),
            "pointer_declarator"
            | "reference_declarator"
            | "array_declarator"
            // `int (*cb)(int)`: a function pointer.
            | "function_declarator"
            | "parenthesized_declarator" => {
                // `reference_declarator` (`Foo& x`) has no `declarator` field.
                if let Some(d) = node
                    .child_by_field_name("declarator")
                    .or_else(|| node.named_child(0))
                {
                    node = d;
                } else {
                    return String::new();
                }
            }
            _ => return String::new(),
        }
    }
}

fn extract_params(params: Node<'_>, src: &[u8]) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = params.walk();
    for child in params.named_children(&mut cursor) {
        if child.kind() != "parameter_declaration" {
            continue;
        }
        let type_ref = child
            .child_by_field_name("type")
            .map(|t| TypeRef::from_raw(node_text(t, src)));
        let name = child
            .child_by_field_name("declarator")
            .map(|d| extract_declarator_ident(d, src))
            .unwrap_or_default();
        out.push(ParamDef {
            mode: "",
            name,
            type_ref,
            is_variadic: false,
            is_optional: false,
        });
    }
    out
}

fn is_auto(ty: Node<'_>, src: &[u8]) -> bool {
    ty.kind() == "placeholder_type_specifier" || node_text(ty, src) == "auto"
}

fn extract_local(node: Node<'_>, src: &[u8], sym_idx: usize, facts: &mut FileFacts) {
    let Some(ty_node) = node.child_by_field_name("type") else {
        return;
    };
    let explicit_tr = (!is_auto(ty_node, src)).then(|| TypeRef::from_raw(node_text(ty_node, src)));
    let scope_span = find_enclosing_scope(node);

    let mut cursor = node.walk();
    for child in node.children_by_field_name("declarator", &mut cursor) {
        let (decl, value) = match child.kind() {
            "init_declarator" => (
                child.child_by_field_name("declarator").unwrap_or(child),
                child.child_by_field_name("value"),
            ),
            "function_declarator" if is_object(child) => (
                child.child_by_field_name("declarator").unwrap_or(child),
                None,
            ),
            // A prototype.
            _ if unwrap_fn_declarator(child, src).is_some() => continue,
            // `if (auto* d = find(1))` writes the value beside the declarator.
            _ => (child, node.child_by_field_name("value")),
        };
        let source = match &explicit_tr {
            Some(tr) => TypeSource::Explicit(tr.clone()),
            None => value
                .and_then(|v| infer_expr_source(v, src))
                .unwrap_or(TypeSource::Opaque),
        };
        bind(
            decl,
            source,
            child.start_byte(),
            scope_span,
            src,
            sym_idx,
            facts,
        );
    }
}

/// Binds the name `decl` declares, or each of a structured binding's (`auto [k, v]`), whose
/// types are not followed.
fn bind(
    decl: Node<'_>,
    source: TypeSource,
    decl_byte: usize,
    scope_span: Span,
    src: &[u8],
    sym_idx: usize,
    facts: &mut FileFacts,
) {
    let mut d = decl;
    while matches!(d.kind(), "reference_declarator" | "pointer_declarator") {
        match d
            .child_by_field_name("declarator")
            .or_else(|| d.named_child(0))
        {
            Some(inner) => d = inner,
            None => break,
        }
    }
    let bound: Vec<(String, TypeSource)> = match d.kind() {
        "structured_binding_declarator" => (named(d).into_iter())
            .map(|n| (node_text(n, src).to_string(), TypeSource::Opaque))
            .collect(),
        _ => vec![(extract_declarator_ident(d, src), source)],
    };
    let locals = &mut facts.symbols[sym_idx].locals;
    locals.extend(
        (bound.into_iter())
            .filter(|(n, _)| !n.is_empty())
            .map(|(name, source)| LocalBinding {
                name,
                decl_byte,
                scope_span,
                source,
            }),
    );
}

const PARAMS: [&str; 2] = ["parameter_declaration", "optional_parameter_declaration"];

/// Binds the parameters in `params` of the given kinds inside `scope`.
fn bind_params(
    params: Node<'_>,
    scope: Span,
    kinds: &[&str],
    src: &[u8],
    sym_idx: usize,
    facts: &mut FileFacts,
) {
    for p in named(params) {
        if let (true, Some(ty), Some(decl)) = (
            kinds.contains(&p.kind()),
            p.child_by_field_name("type"),
            p.child_by_field_name("declarator"),
        ) {
            let source = match is_auto(ty, src) {
                true => TypeSource::Opaque,
                false => TypeSource::Explicit(TypeRef::from_raw(node_text(ty, src))),
            };
            bind(
                decl,
                source,
                params.start_byte(),
                scope,
                src,
                sym_idx,
                facts,
            );
        }
    }
}

/// Whether `node`, a name, is read as a value: a function's there is a use of it, not a call.
fn is_value(node: Node<'_>, src: &[u8]) -> bool {
    let Some(p) = node.parent() else {
        return false;
    };
    match p.kind() {
        "argument_list" | "initializer_list" | "return_statement" | "conditional_expression" => {
            true
        }
        "initializer_pair" | "init_declarator" => p.child_by_field_name("value") == Some(node),
        "assignment_expression" => p.child_by_field_name("right") == Some(node),
        "pointer_expression" => node_text(p, src).starts_with('&') && is_value(p, src),
        "cast_expression" => p.child_by_field_name("value") == Some(node) && is_value(p, src),
        _ => false,
    }
}

/// The name called, without the type arguments of `get<int>()`.
fn callee_text(name: Node<'_>, src: &[u8]) -> String {
    let plain = match name.kind() {
        "template_function" | "template_method" => name.child_by_field_name("name"),
        _ => None,
    };
    node_text(plain.unwrap_or(name), src).to_string()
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
    let func = unwrap_parens(func);
    // `Foo();` in the body of `class Foo : .. { Q_OBJECT ..`: its constructor's declaration, which
    // the macro makes the grammar read as a call.
    if cur_sym.is_none() && cur_type == Some(node_text(func, src)) {
        return;
    }
    let args = node
        .child_by_field_name("arguments")
        .map(|a| parse_args(a, src))
        .unwrap_or_default();
    // `std::make_unique<User>(1)`, `QSharedPointer<User>::create(1)` run a constructor of `User`.
    let (scope, name) = match func.kind() {
        "qualified_identifier" => (
            func.child_by_field_name("scope"),
            func.child_by_field_name("name"),
        ),
        _ => (None, Some(func)),
    };
    let of = |t: Option<Node<'_>>| t?.child_by_field_name("name").map(|n| node_text(n, src));
    let made = match (of(scope), of(name), name.map(|n| node_text(n, src))) {
        (_, Some("make_unique" | "make_shared"), _) => name,
        (Some("QSharedPointer"), _, Some("create")) => scope,
        _ => None,
    };
    if let Some(ty) = made
        .and_then(|m| m.child_by_field_name("arguments"))
        .and_then(|a| a.named_child(0))
    {
        (facts.calls).extend(constructor_call(
            node,
            Some(ty),
            args.clone(),
            src,
            cur_type,
            cur_sym,
        ));
    }
    let (callee_name, receiver, line) = match func.kind() {
        "field_expression" => {
            let Some(field) = func.child_by_field_name("field") else {
                return;
            };
            // `d->Base::f()` dispatches no more than `Base::f()`: it runs that class's `f`.
            if let (Some(scope), Some(name)) = (
                field.child_by_field_name("scope"),
                field.child_by_field_name("name"),
            ) {
                let recv = path_receiver(scope, src);
                (callee_text(name, src), recv, name.start_position().row + 1)
            } else {
                let recv = func
                    .child_by_field_name("argument")
                    .and_then(|a| parse_receiver(a, src));
                (
                    callee_text(field, src),
                    recv,
                    field.start_position().row + 1,
                )
            }
        }
        "qualified_identifier" => {
            let Some(name_node) = func.child_by_field_name("name") else {
                return;
            };
            let recv = func
                .child_by_field_name("scope")
                .and_then(|s| path_receiver(s, src));
            (
                callee_text(name_node, src),
                recv,
                name_node.start_position().row + 1,
            )
        }
        "identifier" | "template_function" => (
            callee_text(func, src),
            cur_type.map(|_| ReceiverExpr::This),
            func.start_position().row + 1,
        ),
        _ => return,
    };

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

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_parens(node);
    match node.kind() {
        "new_expression" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Constructed(written_type(t, src))),
        "call_expression" => {
            // `static_cast<Db*>(p)`.
            let func = node.child_by_field_name("function")?;
            if func.kind() == "template_function"
                && node_text(func.child_by_field_name("name")?, src).ends_with("_cast")
            {
                let to = func.child_by_field_name("arguments")?.named_child(0)?;
                return Some(TypeSource::Explicit(TypeRef::from_raw(node_text(to, src))));
            }
            let (receiver, method, arg_count) = called(node, src)?;
            Some(TypeSource::CallReturn {
                receiver,
                method,
                arg_count,
            })
        }
        "compound_literal_expression" => node
            .child_by_field_name("type")
            .filter(|t| is_class_type(*t))
            .map(|t| TypeSource::Constructed(written_type(t, src))),
        "field_expression" => Some(TypeSource::FieldAccess {
            receiver: parse_receiver(node.child_by_field_name("argument")?, src)?,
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
        "new_expression" => node
            .child_by_field_name("type")
            .map(|t| ReceiverExpr::Constructed(written_type(t, src))),
        "compound_literal_expression" => node
            .child_by_field_name("type")
            .filter(|t| is_class_type(*t))
            .map(|t| ReceiverExpr::Constructed(written_type(t, src))),
        "field_expression" => {
            let mut chain = Vec::new();
            collect_field_chain(node, src, &mut chain);
            (!chain.is_empty()).then_some(ReceiverExpr::FieldChain(chain))
        }
        "call_expression" => {
            let (receiver, method, arg_count) = called(node, src)?;
            // shortcut: `F::make()->m()` stays a receiver of unknown type; type it by dropping
            // this once `cpp-rules-qualified-member-call-..` expects a label for it.
            let func = unwrap_parens(node.child_by_field_name("function")?);
            // `static_cast<Db*>(p)->m()` stays unparsed too: the rules read the cast's text.
            if matches!(func.kind(), "qualified_identifier" | "template_function")
                && !matches!(receiver, Some(ReceiverExpr::Constructed(_)))
            {
                return None;
            }
            Some(ReceiverExpr::CallChain {
                receiver: receiver.map(Arc::new),
                method,
                arg_count,
            })
        }
        _ => None,
    }
}

/// A call whose result is a value: its receiver, the method's name and the argument count.
fn called(node: Node<'_>, src: &[u8]) -> Option<(Option<ReceiverExpr>, String, usize)> {
    let func = unwrap_parens(node.child_by_field_name("function")?);
    let (receiver, name) = match func.kind() {
        "field_expression" => (
            (func.child_by_field_name("argument")).and_then(|a| parse_receiver(a, src)),
            func.child_by_field_name("field")?,
        ),
        // Keep lowercase namespaces (`ns::make()`) so the resolver can restrict the lookup to
        // that module, and the arguments of `QSharedPointer<Db>::create()`.
        "qualified_identifier" => (
            func.child_by_field_name("scope")
                .map(|s| match s.kind() == "template_type" {
                    true => ReceiverExpr::Constructed(node_text(s, src).to_string()),
                    false => ReceiverExpr::Ident(normalize_type_name(node_text(s, src))),
                }),
            func.child_by_field_name("name")?,
        ),
        "identifier" | "template_function" => (None, func),
        _ => return None,
    };
    let args = named_child_count(node.child_by_field_name("arguments"));
    Some((receiver, node_text(name, src).to_string(), args))
}

fn collect_field_chain(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let node = unwrap_parens(node);
    match node.kind() {
        "this" => out.push("this".to_string()),
        "identifier" => out.push(node_text(node, src).to_string()),
        "field_expression" => {
            if let Some(arg) = node.child_by_field_name("argument") {
                collect_field_chain(arg, src, out);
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
            "new_expression" => arg
                .child_by_field_name("type")
                .map(|t| ArgExpr::Constructed(written_type(t, src)))
                .unwrap_or(ArgExpr::Unknown),
            _ => parse_literal(arg).map_or(ArgExpr::Unknown, ArgExpr::Literal),
        };
        out.push(parsed);
    }
    out
}

fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    match node.kind() {
        "number_literal" => {
            // C/C++ merges ints and floats under `number_literal`.
            Some(PrimitiveType::Int)
        }
        "string_literal" => Some(PrimitiveType::String),
        "true" | "false" => Some(PrimitiveType::Bool),
        "char_literal" => Some(PrimitiveType::Char),
        "null" | "nullptr" => Some(PrimitiveType::Null),
        _ => None,
    }
}
