use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, Import, LangId, LocalBinding, ParamDef, PrimitiveType,
    ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    normalize_type_name,
};
use crate::lang::{
    LanguageLayer, compact_signature, constructor_call, find_enclosing_scope, memo_receiver, named,
    named_child_count, node_span, node_text, path_receiver, receiver_link, type_alias_import,
    unwrap_parens, written_type,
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
    let mut facts = FileFacts {
        path: path.to_path_buf(),
        lang,
        imports: Vec::new(),
        types: Vec::new(),
        symbols: Vec::new(),
        calls: Vec::new(),
        method_refs: Vec::new(),
        top_locals: Vec::new(),
        fn_aliases: Vec::new(),
        generics: crate::ir::Generics::default(),
        type_uses: Vec::new(),
    };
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
                    if member.kind() == "field_declaration" {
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
            let kind = if owner.as_deref() == Some(name.as_str()) {
                SymbolKind::Constructor
            } else if owner.is_some() {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            };
            // `auto make() -> Order`: the trailing return type names the type.
            let trailing = named(fn_decl)
                .into_iter()
                .find(|c| c.kind() == "trailing_return_type")
                .and_then(|t| t.named_child(0));
            let return_type = trailing
                .or_else(|| node.child_by_field_name("type"))
                .map(|t| TypeRef::from_raw(node_text(t, src)));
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
            if let Some(b) = body {
                walk(b, src, owner_clone.as_deref(), Some(sym_idx), facts);
            }
            return;
        }
        "declaration" => {
            if let Some(sym_idx) = cur_sym {
                extract_local(node, src, sym_idx, facts);
            }
        }
        // `catch (Err& e)`: `e` is a local of the clause.
        "catch_clause" => {
            if let (Some(sym_idx), Some(params)) = (cur_sym, node.child_by_field_name("parameters"))
            {
                for p in extract_params(params, src) {
                    if let (false, Some(tr)) = (p.name.is_empty(), p.type_ref) {
                        facts.symbols[sym_idx].locals.push(LocalBinding {
                            name: p.name,
                            decl_byte: params.start_byte(),
                            scope_span: node_span(node),
                            source: TypeSource::Explicit(tr),
                        });
                    }
                }
            }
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

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, facts);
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
    if let Some((fn_decl, _, name)) = unwrap_fn_declarator(decl, src) {
        let params = fn_decl
            .child_by_field_name("parameters")
            .map(|p| extract_params(p, src))
            .unwrap_or_default();
        facts.symbols.push(SymbolDef {
            name,
            owner_type: owner.map(str::to_string),
            trait_name: None,
            kind: SymbolKind::Method,
            params,
            return_type: if type_str.is_empty() {
                None
            } else {
                Some(TypeRef::from_raw(type_str))
            },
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

fn unwrap_fn_declarator<'a>(
    mut node: Node<'a>,
    src: &[u8],
) -> Option<(Node<'a>, Option<String>, String)> {
    loop {
        match node.kind() {
            "function_declarator" => {
                let inner = node.child_by_field_name("declarator")?;
                return match inner.kind() {
                    "qualified_identifier" => {
                        let scope = inner
                            .child_by_field_name("scope")
                            .map(|s| normalize_type_name(node_text(s, src)));
                        let name = inner
                            .child_by_field_name("name")
                            .map(|n| node_text(n, src).to_string())?;
                        Some((node, scope, name))
                    }
                    "identifier" | "field_identifier" => {
                        Some((node, None, node_text(inner, src).to_string()))
                    }
                    _ => None,
                };
            }
            "pointer_declarator" | "reference_declarator" => {
                node = node.child_by_field_name("declarator")?;
            }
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
            "pointer_declarator" | "reference_declarator" | "array_declarator" => {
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

fn extract_local(node: Node<'_>, src: &[u8], sym_idx: usize, facts: &mut FileFacts) {
    let Some(ty_node) = node.child_by_field_name("type") else {
        return;
    };
    let is_auto =
        ty_node.kind() == "placeholder_type_specifier" || node_text(ty_node, src) == "auto";
    let explicit_tr = (!is_auto).then(|| TypeRef::from_raw(node_text(ty_node, src)));
    let scope_span = find_enclosing_scope(node);

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "init_declarator" {
            let Some(decl) = child.child_by_field_name("declarator") else {
                continue;
            };
            let name = extract_declarator_ident(decl, src);
            if name.is_empty() {
                continue;
            }
            let source = if let Some(tr) = &explicit_tr {
                TypeSource::Explicit(tr.clone())
            } else if let Some(val) = child.child_by_field_name("value") {
                match infer_expr_source(val, src) {
                    Some(s) => s,
                    None => continue,
                }
            } else {
                continue;
            };
            facts.symbols[sym_idx].locals.push(LocalBinding {
                name,
                decl_byte: child.start_byte(),
                scope_span,
                source,
            });
        } else if matches!(
            child.kind(),
            "identifier" | "pointer_declarator" | "reference_declarator"
        ) && let Some(tr) = &explicit_tr
        {
            let name = extract_declarator_ident(child, src);
            if !name.is_empty() {
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name,
                    decl_byte: child.start_byte(),
                    scope_span,
                    source: TypeSource::Explicit(tr.clone()),
                });
            }
        }
    }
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
                (
                    node_text(name, src).to_string(),
                    recv,
                    name.start_position().row + 1,
                )
            } else {
                let recv = func
                    .child_by_field_name("argument")
                    .and_then(|a| parse_receiver(a, src));
                (
                    node_text(field, src).to_string(),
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
                node_text(name_node, src).to_string(),
                recv,
                name_node.start_position().row + 1,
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

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_parens(node);
    match node.kind() {
        "new_expression" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Constructed(written_type(t, src))),
        "call_expression" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "field_expression" => Some(TypeSource::CallReturn {
                    receiver: func
                        .child_by_field_name("argument")
                        .and_then(|a| parse_receiver(a, src)),
                    method: node_text(func.child_by_field_name("field")?, src).to_string(),
                    arg_count,
                }),
                "qualified_identifier" => Some(TypeSource::CallReturn {
                    // Keep lowercase namespaces (`ns::make()`) so the resolver can restrict
                    // the lookup to that module.
                    receiver: func
                        .child_by_field_name("scope")
                        .map(|s| ReceiverExpr::Ident(normalize_type_name(node_text(s, src)))),
                    method: node_text(func.child_by_field_name("name")?, src).to_string(),
                    arg_count,
                }),
                "identifier" => Some(TypeSource::CallReturn {
                    receiver: None,
                    method: node_text(func, src).to_string(),
                    arg_count,
                }),
                _ => None,
            }
        }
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
        "field_expression" => {
            let mut chain = Vec::new();
            collect_field_chain(node, src, &mut chain);
            (!chain.is_empty()).then_some(ReceiverExpr::FieldChain(chain))
        }
        "call_expression" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "field_expression" => Some(ReceiverExpr::CallChain {
                    receiver: func
                        .child_by_field_name("argument")
                        .and_then(|a| parse_receiver(a, src))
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
