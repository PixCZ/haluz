use std::collections::HashMap;
use std::path::Path;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, Import, LangId, LocalBinding, ParamDef, PrimitiveType,
    ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    normalize_type_name,
};
use crate::lang::{
    LanguageLayer, compact_signature, find_enclosing_scope, named_child_count, node_span,
    node_text, resolve_bounded_type_ref, unwrap_parens,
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
        let mut facts = FileFacts {
            path: path.to_path_buf(),
            lang: LangId::CSharp,
            imports: Vec::new(),
            types: Vec::new(),
            symbols: Vec::new(),
            calls: Vec::new(),
        };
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

fn extract_csharp_type_bounds(
    node: Node<'_>,
    src: &[u8],
    parent: &HashMap<String, String>,
) -> HashMap<String, String> {
    let mut bounds = parent.clone();
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "type_parameter_constraints_clause" {
            continue;
        }
        let mut param_name = None;
        let mut bound_type = None;
        let mut ccur = child.walk();
        for sub in child.named_children(&mut ccur) {
            if sub.kind() == "identifier" && param_name.is_none() {
                param_name = Some(node_text(sub, src).trim().to_string());
            } else if sub.kind() == "type_parameter_constraint"
                && bound_type.is_none()
                && let Some(first) = sub.named_child(0)
                && first.kind() != "constructor_constraint"
            {
                let norm = normalize_type_name(node_text(first, src));
                if !norm.is_empty()
                    && !matches!(norm.as_str(), "class" | "struct" | "notnull" | "unmanaged")
                {
                    bound_type = Some(norm);
                }
            }
        }
        if let (Some(p), Some(b)) = (param_name, bound_type) {
            bounds.insert(p, b);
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
            extract_using(node, src, &mut facts.imports);
            return;
        }
        "class_declaration"
        | "interface_declaration"
        | "struct_declaration"
        | "record_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let kind = match node.kind() {
                "interface_declaration" => TypeKind::Interface,
                "struct_declaration" => TypeKind::Struct,
                _ => TypeKind::Class,
            };

            let class_bounds = extract_csharp_type_bounds(node, src, type_bounds);
            let mut supertypes = Vec::new();
            let mut fields = Vec::new();
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if child.kind() == "base_list" {
                    collect_base_list(child, src, &mut supertypes);
                }
            }

            if let Some(body) = node.child_by_field_name("body") {
                let mut bcursor = body.walk();
                for member in body.named_children(&mut bcursor) {
                    match member.kind() {
                        "field_declaration" => {
                            extract_field_decl(member, src, &class_bounds, &mut fields)
                        }
                        "property_declaration" => {
                            if let Some(pname) = member.child_by_field_name("name") {
                                let type_ref = member.child_by_field_name("type").map(|t| {
                                    resolve_bounded_type_ref(node_text(t, src), &class_bounds)
                                });
                                fields.push(FieldDef {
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
            });

            if let Some(body) = node.child_by_field_name("body") {
                let mut bcursor = body.walk();
                for child in body.named_children(&mut bcursor) {
                    walk(child, src, Some(&type_name), None, &class_bounds, facts);
                }
            }
            return;
        }
        "method_declaration" | "constructor_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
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
                    .map(|n| resolve_bounded_type_ref(node_text(n, src), &sym_bounds))
            };
            let params = node
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src, &sym_bounds))
                .unwrap_or_default();
            let body = node.child_by_field_name("body");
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
            });
            if let Some(b) = body {
                walk(b, src, cur_type, Some(sym_idx), &sym_bounds, facts);
            }
            return;
        }
        "lambda_expression" | "anonymous_method_expression" => {
            if let Some(sym_idx) = cur_sym
                && let Some(params_node) = node.child_by_field_name("parameters")
            {
                let scope_span = node_span(node);
                let decl_byte = node.start_byte();
                for p in extract_params(params_node, src, type_bounds) {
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
        }
        "local_declaration_statement" => {
            if let Some(sym_idx) = cur_sym {
                extract_local(node, src, sym_idx, type_bounds, facts);
            }
        }
        "invocation_expression" => {
            extract_invocation(node, src, cur_type, cur_sym, facts);
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, type_bounds, facts);
    }
}

fn extract_using(node: Node<'_>, src: &[u8], out: &mut Vec<Import>) {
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
    if let (Some(local), Some(path)) = (alias, target) {
        let orig = path.rsplit('.').next().unwrap_or(&path).to_string();
        out.push(Import {
            local_name: local,
            original_name: orig,
            module_path: path,
        });
    }
}

fn collect_base_list(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        let norm = normalize_type_name(node_text(child, src));
        if !norm.is_empty() && !out.contains(&norm) {
            out.push(norm);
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
    for child in params.named_children(&mut cursor) {
        if child.kind() != "parameter" {
            continue;
        }
        let is_variadic = node_text(child, src).trim_start().starts_with("params ");
        let name = child
            .child_by_field_name("name")
            .map(|n| node_text(n, src).to_string())
            .unwrap_or_default();
        let type_ref = child
            .child_by_field_name("type")
            .map(|t| resolve_bounded_type_ref(node_text(t, src), type_bounds));
        out.push(ParamDef {
            name,
            type_ref,
            is_variadic,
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
    let scope_span = find_enclosing_scope(node);
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "variable_declaration" {
            continue;
        }
        let type_node = child.child_by_field_name("type");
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
            facts.symbols[sym_idx].locals.push(LocalBinding {
                name,
                decl_byte: sub.start_byte(),
                scope_span,
                source,
            });
        }
    }
}

fn declarator_init(decl: Node<'_>) -> Option<Node<'_>> {
    let name_id = decl.child_by_field_name("name").map(|n| n.id());
    let mut cursor = decl.walk();
    decl.named_children(&mut cursor)
        .find(|c| Some(c.id()) != name_id)
        .map(|c| {
            if c.kind() == "equals_value_clause" {
                c.named_child(0).unwrap_or(c)
            } else {
                c
            }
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
    let (callee_name, receiver, line) = match func.kind() {
        "member_access_expression" => {
            let Some(name_node) = func.child_by_field_name("name") else {
                return;
            };
            let recv = func
                .child_by_field_name("expression")
                .and_then(|o| parse_receiver(o, src));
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
            .map(|t| TypeSource::Constructed(normalize_type_name(node_text(t, src)))),
        "invocation_expression" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "member_access_expression" => {
                    let method = node_text(func.child_by_field_name("name")?, src).to_string();
                    let receiver = func
                        .child_by_field_name("expression")
                        .and_then(|e| parse_receiver(e, src));
                    Some(TypeSource::CallReturn {
                        receiver,
                        method,
                        arg_count,
                    })
                }
                "identifier" => Some(TypeSource::CallReturn {
                    receiver: None,
                    method: node_text(func, src).to_string(),
                    arg_count,
                }),
                _ => None,
            }
        }
        "member_access_expression" => {
            let expr = node.child_by_field_name("expression")?;
            let name = node.child_by_field_name("name")?;
            Some(TypeSource::FieldAccess {
                receiver: parse_receiver(expr, src)?,
                field: node_text(name, src).to_string(),
            })
        }
        "identifier" => Some(TypeSource::Alias(node_text(node, src).to_string())),
        "cast_expression" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Explicit(TypeRef::from_raw(node_text(t, src)))),
        _ => parse_literal(node).map(TypeSource::Literal),
    }
}

fn parse_receiver(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let node = unwrap_await_and_parens(node);
    match node.kind() {
        "this_expression" => Some(ReceiverExpr::This),
        "identifier" => Some(ReceiverExpr::Ident(node_text(node, src).to_string())),
        "object_creation_expression" => node
            .child_by_field_name("type")
            .map(|t| ReceiverExpr::Constructed(normalize_type_name(node_text(t, src)))),
        "member_access_expression" => {
            let mut chain = Vec::new();
            collect_member_chain(node, src, &mut chain);
            if chain.is_empty() {
                None
            } else {
                Some(ReceiverExpr::FieldChain(chain))
            }
        }
        "invocation_expression" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "member_access_expression" => {
                    let method = node_text(func.child_by_field_name("name")?, src).to_string();
                    let receiver = func
                        .child_by_field_name("expression")
                        .and_then(|e| parse_receiver(e, src))
                        .map(Box::new);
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

fn collect_member_chain(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let node = unwrap_parens(node);
    match node.kind() {
        "this_expression" => out.push("this".to_string()),
        "identifier" => out.push(node_text(node, src).to_string()),
        "member_access_expression" => {
            if let Some(expr) = node.child_by_field_name("expression") {
                collect_member_chain(expr, src, out);
            }
            if let Some(name) = node.child_by_field_name("name") {
                out.push(node_text(name, src).to_string());
            }
        }
        _ => {}
    }
}

fn parse_args(args_node: Node<'_>, src: &[u8]) -> Vec<ArgExpr> {
    let mut out = Vec::new();
    let mut cursor = args_node.walk();
    for child in args_node.named_children(&mut cursor) {
        let inner = if child.kind() == "argument" {
            child.named_child(0).unwrap_or(child)
        } else {
            child
        };
        let arg = unwrap_await_and_parens(inner);
        let parsed = match arg.kind() {
            "identifier" => ArgExpr::Ident(node_text(arg, src).to_string()),
            "object_creation_expression" => arg
                .child_by_field_name("type")
                .map(|t| ArgExpr::Constructed(normalize_type_name(node_text(t, src))))
                .unwrap_or(ArgExpr::Unknown),
            "invocation_expression" => {
                if let Some(func) = arg.child_by_field_name("function") {
                    let func = unwrap_parens(func);
                    let arg_count = named_child_count(arg.child_by_field_name("arguments"));
                    match func.kind() {
                        "member_access_expression" => func
                            .child_by_field_name("name")
                            .map(|n| ArgExpr::Call {
                                receiver: func
                                    .child_by_field_name("expression")
                                    .and_then(|e| parse_receiver(e, src))
                                    .map(Box::new),
                                method: node_text(n, src).to_string(),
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
