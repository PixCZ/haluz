use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, Import, LangId, LocalBinding, ParamDef, PrimitiveType,
    ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    normalize_type_name,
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
        let mut facts = FileFacts {
            path: path.to_path_buf(),
            lang: LangId::Kotlin,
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
    facts: &mut FileFacts,
) {
    match node.kind() {
        // The grammar names the alias through the `type` field; the target is the last child.
        "type_alias" => {
            let target = named(node).into_iter().next_back();
            if let (Some(n), Some(t)) = (node.child_by_field_name("type"), target) {
                type_alias_import(facts, node_text(n, src), node_text(t, src));
            }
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

            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                match child.kind() {
                    "delegation_specifiers" => {
                        let mut dc = child.walk();
                        for spec in child.named_children(&mut dc) {
                            let norm = normalize_type_name(
                                node_text(spec, src).split('(').next().unwrap_or(""),
                            );
                            if !norm.is_empty() && !supertypes.contains(&norm) {
                                supertypes.push(norm);
                            }
                        }
                    }
                    "primary_constructor" => {
                        extract_ctor_fields(child, src, &class_bounds, &mut fields);
                    }
                    "class_body" => body_node = Some(child),
                    _ => {}
                }
            }
            if let Some(body) = body_node {
                let mut bcur = body.walk();
                for member in body.named_children(&mut bcur) {
                    if member.kind() == "property_declaration"
                        && let Some((name, tr, _)) = parse_property_decl(member, src, &class_bounds)
                    {
                        fields.push(FieldDef {
                            init: None,
                            name,
                            type_ref: tr,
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

            if let Some(body) = body_node {
                let mut bcur = body.walk();
                for child in body.named_children(&mut bcur) {
                    walk(child, src, Some(&type_name), None, &class_bounds, facts);
                }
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
            let mut body = None;

            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                match child.kind() {
                    "function_value_parameters" => params = extract_params(child, src, &sym_bounds),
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
            if let Some(b) = body {
                walk(b, src, cur_type, Some(sym_idx), &sym_bounds, facts);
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
        "call_expression" => {
            extract_call(node, src, cur_type, cur_sym, facts);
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
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, type_bounds, facts);
    }
}

fn extract_ctor_fields(
    ctor: Node<'_>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
    fields: &mut Vec<FieldDef>,
) {
    let mut cursor = ctor.walk();
    for child in ctor.named_children(&mut cursor) {
        if child.kind() != "class_parameters" {
            continue;
        }
        let mut pcur = child.walk();
        for param in child.named_children(&mut pcur) {
            if param.kind() == "class_parameter" {
                let mut name = None;
                let mut tr = None;
                let mut sc = param.walk();
                for sub in param.named_children(&mut sc) {
                    match sub.kind() {
                        "identifier" => name = Some(node_text(sub, src).to_string()),
                        "user_type" | "nullable_type" => {
                            tr = Some(resolve_bounded_type_ref(node_text(sub, src), type_bounds))
                        }
                        _ => {}
                    }
                }
                if let Some(n) = name {
                    fields.push(FieldDef {
                        init: None,
                        name: n,
                        type_ref: tr,
                        span: node_span(param),
                    });
                }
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
            (
                node_text(prop_node, src)
                    .trim_start_matches('.')
                    .to_string(),
                obj.and_then(|o| parse_receiver(o, src)),
                prop_node.start_position().row + 1,
            )
        }
        "identifier" => (
            node_text(callee, src).to_string(),
            cur_type.map(|_| ReceiverExpr::This),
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
