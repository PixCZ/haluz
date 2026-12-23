use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, Import, LangId, LocalBinding, ParamDef, PrimitiveType,
    ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    normalize_type_name,
};
use crate::lang::{
    LanguageLayer, body_returns, compact_signature, constructor_call, memo_receiver, named,
    named_child_count, node_span, node_text, reassign, receiver_link, unwrap_parens, written_type,
};

pub struct PhpLayer;

impl LanguageLayer for PhpLayer {
    fn id(&self) -> LangId {
        LangId::Php
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["php"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_php::LANGUAGE_PHP.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts {
            path: path.to_path_buf(),
            lang: LangId::Php,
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
}

fn strip_dollar(s: &str) -> String {
    s.trim().trim_start_matches('$').to_string()
}

fn walk(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "namespace_use_clause" => {
            let mut path = String::new();
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if matches!(child.kind(), "qualified_name" | "name")
                    && node.child_by_field_name("alias").map(|a| a.id()) != Some(child.id())
                {
                    path = node_text(child, src).to_string();
                }
            }
            let orig = normalize_type_name(&path);
            let alias = node
                .child_by_field_name("alias")
                .map(|a| node_text(a, src).to_string())
                .unwrap_or_else(|| orig.clone());
            if !orig.is_empty() {
                facts.imports.push(Import {
                    local_name: alias,
                    original_name: orig,
                    module_path: path,
                });
            }
            return;
        }
        "class_declaration"
        | "interface_declaration"
        | "trait_declaration"
        | "enum_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let kind = match node.kind() {
                "interface_declaration" => TypeKind::Interface,
                "trait_declaration" => TypeKind::Trait,
                "enum_declaration" => TypeKind::Enum,
                _ => TypeKind::Class,
            };
            let mut supertypes = Vec::new();
            let mut fields = Vec::new();
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if matches!(child.kind(), "base_clause" | "class_interface_clause") {
                    let mut sc = child.walk();
                    for sub in child.named_children(&mut sc) {
                        let norm = normalize_type_name(node_text(sub, src));
                        if !norm.is_empty() && !supertypes.contains(&norm) {
                            supertypes.push(norm);
                        }
                    }
                }
            }
            if let Some(body) = node.child_by_field_name("body") {
                let mut bcur = body.walk();
                for member in body.named_children(&mut bcur) {
                    // `use T;` mixes the trait's methods in, like a supertype.
                    if member.kind() == "use_declaration" {
                        for t in named(member)
                            .into_iter()
                            .filter(|t| matches!(t.kind(), "name" | "qualified_name"))
                        {
                            let norm = normalize_type_name(node_text(t, src));
                            if !norm.is_empty() && !supertypes.contains(&norm) {
                                supertypes.push(norm);
                            }
                        }
                    } else if member.kind() == "property_declaration" {
                        let tr = member
                            .child_by_field_name("type")
                            .map(|t| TypeRef::from_raw(node_text(t, src)));
                        let mut pcur = member.walk();
                        for sub in member.named_children(&mut pcur) {
                            if sub.kind() == "property_element"
                                && let Some(vn) = sub.child_by_field_name("name")
                            {
                                fields.push(FieldDef {
                                    init: None,
                                    name: strip_dollar(node_text(vn, src)),
                                    type_ref: tr.clone(),
                                    span: node_span(sub),
                                });
                            }
                        }
                    } else if member.kind() == "method_declaration"
                        && member
                            .child_by_field_name("name")
                            .is_some_and(|n| node_text(n, src) == "__construct")
                        && let Some(params) = member.child_by_field_name("parameters")
                    {
                        let mut pcur = params.walk();
                        for param in params.named_children(&mut pcur) {
                            if param.kind() == "property_promotion_parameter"
                                && let Some(vn) = param.child_by_field_name("name")
                            {
                                fields.push(FieldDef {
                                    init: None,
                                    name: strip_dollar(node_text(vn, src)),
                                    type_ref: param
                                        .child_by_field_name("type")
                                        .map(|t| TypeRef::from_raw(node_text(t, src))),
                                    span: node_span(param),
                                });
                            }
                        }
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
                let mut bcur = body.walk();
                for child in body.named_children(&mut bcur) {
                    walk(child, src, Some(&type_name), None, facts);
                }
            }
            return;
        }
        "method_declaration" | "function_definition" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let kind = if name == "__construct" {
                SymbolKind::Constructor
            } else if cur_type.is_some() {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            };
            let params = node
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src))
                .unwrap_or_default();
            let return_type = if kind == SymbolKind::Constructor {
                cur_type.map(TypeRef::from_raw)
            } else {
                node.child_by_field_name("return_type")
                    .map(|t| TypeRef::from_raw(node_text(t, src)))
                    .or_else(|| returned_new_type(node.child_by_field_name("body")?, src, cur_type))
            };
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
                decl: Default::default(),
            });
            if let Some(b) = body {
                walk(b, src, cur_type, Some(sym_idx), facts);
            }
            return;
        }
        "assignment_expression" => {
            if let Some(sym_idx) = cur_sym
                && let Some(left) = node.child_by_field_name("left")
                && left.kind() == "variable_name"
                && let Some(right) = node.child_by_field_name("right")
            {
                // Each assignment (re)binds the one local; one under an `if` may not have run.
                let source = infer_expr_source(right, src).unwrap_or(TypeSource::Opaque);
                reassign(
                    facts,
                    sym_idx,
                    node,
                    &strip_dollar(node_text(left, src)),
                    source,
                );
            }
        }
        // `catch (Err $e)`: `$e` is typed unless several classes are listed.
        "catch_clause" => {
            let ty = node
                .child_by_field_name("type")
                .filter(|t| t.named_child_count() == 1)
                .and_then(|t| t.named_child(0));
            if let (Some(sym_idx), Some(ty), Some(name)) =
                (cur_sym, ty, node.child_by_field_name("name"))
            {
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: strip_dollar(node_text(name, src)),
                    decl_byte: node.start_byte(),
                    scope_span: node_span(node),
                    source: TypeSource::Explicit(TypeRef::from_raw(node_text(ty, src))),
                });
            }
        }
        "member_call_expression"
        | "nullsafe_member_call_expression"
        | "scoped_call_expression"
        | "function_call_expression" => {
            extract_call(node, src, cur_type, cur_sym, facts);
        }
        "object_creation_expression" => {
            let args = node
                .named_children(&mut node.walk())
                .find(|c| c.kind() == "arguments")
                .map(|a| parse_args(a, src))
                .unwrap_or_default();
            let ty = node
                .named_child(0)
                .filter(|t| matches!(t.kind(), "name" | "qualified_name"));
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

fn extract_params(params: Node<'_>, src: &[u8]) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = params.walk();
    for child in params.named_children(&mut cursor) {
        if matches!(
            child.kind(),
            "simple_parameter" | "property_promotion_parameter" | "variadic_parameter"
        ) {
            let name = child
                .child_by_field_name("name")
                .map(|n| strip_dollar(node_text(n, src)))
                .unwrap_or_default();
            let type_ref = child
                .child_by_field_name("type")
                .map(|t| TypeRef::from_raw(node_text(t, src)));
            out.push(ParamDef {
                mode: "",
                name,
                type_ref,
                is_variadic: child.kind() == "variadic_parameter",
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
    let (callee_name, receiver, line) = match node.kind() {
        "member_call_expression" | "nullsafe_member_call_expression" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let recv = node
                .child_by_field_name("object")
                .and_then(|o| parse_receiver(o, src));
            (
                node_text(name_node, src).to_string(),
                recv,
                name_node.start_position().row + 1,
            )
        }
        "scoped_call_expression" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let recv = node
                .child_by_field_name("scope")
                .map(|s| ReceiverExpr::Ident(normalize_type_name(node_text(s, src))));
            (
                node_text(name_node, src).to_string(),
                recv,
                name_node.start_position().row + 1,
            )
        }
        "function_call_expression" => {
            let Some(func) = node.child_by_field_name("function") else {
                return;
            };
            (
                normalize_type_name(node_text(func, src)),
                None,
                func.start_position().row + 1,
            )
        }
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

/// Untyped factory `function make() { return new Storage(); }` returns `Storage`: when every
/// `return` of the body (none of a nested closure) creates that one class.
fn returned_new_type(body: Node<'_>, src: &[u8], cur_type: Option<&str>) -> Option<TypeRef> {
    let mut found: Option<String> = None;
    for s in body_returns(body, "return_statement") {
        let Some(expr) = s.named_child(0) else {
            continue;
        };
        let t = match infer_expr_source(expr, src) {
            Some(TypeSource::Literal(PrimitiveType::Null)) => continue,
            // `return new static()` / `new self()` builds the enclosing class.
            Some(TypeSource::Constructed(t)) if t == "static" || t == "self" => {
                cur_type?.to_string()
            }
            Some(TypeSource::Constructed(t)) => t,
            _ => return None,
        };
        if found.as_ref().is_some_and(|f| *f != t) {
            return None;
        }
        found = Some(t);
    }
    found.map(|t| TypeRef::from_raw(&t))
}

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_parens(node);
    match node.kind() {
        "object_creation_expression" => node
            .named_child(0)
            .map(|c| TypeSource::Constructed(written_type(c, src))),
        "member_call_expression" | "nullsafe_member_call_expression" => {
            Some(TypeSource::CallReturn {
                receiver: node
                    .child_by_field_name("object")
                    .and_then(|o| parse_receiver(o, src)),
                method: node_text(node.child_by_field_name("name")?, src).to_string(),
                arg_count: named_child_count(node.child_by_field_name("arguments")),
            })
        }
        "scoped_call_expression" => Some(TypeSource::CallReturn {
            receiver: node
                .child_by_field_name("scope")
                .map(|s| ReceiverExpr::Ident(normalize_type_name(node_text(s, src)))),
            method: node_text(node.child_by_field_name("name")?, src).to_string(),
            arg_count: named_child_count(node.child_by_field_name("arguments")),
        }),
        "function_call_expression" => Some(TypeSource::CallReturn {
            receiver: None,
            method: normalize_type_name(node_text(node.child_by_field_name("function")?, src)),
            arg_count: named_child_count(node.child_by_field_name("arguments")),
        }),
        "member_access_expression" => Some(TypeSource::FieldAccess {
            receiver: parse_receiver(node.child_by_field_name("object")?, src)?,
            field: strip_dollar(node_text(node.child_by_field_name("name")?, src)),
        }),
        "variable_name" => Some(TypeSource::Alias(strip_dollar(node_text(node, src)))),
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
        "variable_name" => {
            let name = strip_dollar(node_text(node, src));
            if name == "this" {
                Some(ReceiverExpr::This)
            } else {
                Some(ReceiverExpr::Ident(name))
            }
        }
        "object_creation_expression" => node
            .named_child(0)
            .map(|c| ReceiverExpr::Constructed(written_type(c, src))),
        "member_access_expression" => {
            let mut chain = Vec::new();
            collect_chain(node, src, &mut chain);
            (!chain.is_empty()).then_some(ReceiverExpr::FieldChain(chain))
        }
        "member_call_expression" | "nullsafe_member_call_expression" => {
            Some(ReceiverExpr::CallChain {
                receiver: node
                    .child_by_field_name("object")
                    .and_then(|o| parse_receiver(o, src))
                    .map(Arc::new),
                method: node_text(node.child_by_field_name("name")?, src).to_string(),
                arg_count: named_child_count(node.child_by_field_name("arguments")),
            })
        }
        "function_call_expression" => Some(ReceiverExpr::CallChain {
            receiver: None,
            method: normalize_type_name(node_text(node.child_by_field_name("function")?, src)),
            arg_count: named_child_count(node.child_by_field_name("arguments")),
        }),
        _ => None,
    }
}

fn collect_chain(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let node = unwrap_parens(node);
    match node.kind() {
        "variable_name" => out.push(strip_dollar(node_text(node, src))),
        "member_access_expression" => {
            if let Some(obj) = node.child_by_field_name("object") {
                collect_chain(obj, src, out);
            }
            if let Some(name) = node.child_by_field_name("name") {
                out.push(strip_dollar(node_text(name, src)));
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
        let arg = unwrap_parens(inner);
        let parsed = match arg.kind() {
            "variable_name" => ArgExpr::Ident(strip_dollar(node_text(arg, src))),
            "object_creation_expression" => arg
                .named_child(0)
                .map(|c| ArgExpr::Constructed(written_type(c, src)))
                .unwrap_or(ArgExpr::Unknown),
            _ => parse_literal(arg).map_or(ArgExpr::Unknown, ArgExpr::Literal),
        };
        out.push(parsed);
    }
    out
}

fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    match node.kind() {
        "integer" => Some(PrimitiveType::Int),
        "float" => Some(PrimitiveType::Float),
        "string" | "encapsed_string" => Some(PrimitiveType::String),
        "boolean" => Some(PrimitiveType::Bool),
        "null" => Some(PrimitiveType::Null),
        _ => None,
    }
}
