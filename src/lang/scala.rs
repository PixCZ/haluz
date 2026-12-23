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
    named_child_count, node_span, node_text, receiver_link, unwrap_parens, written_type,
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
        let mut facts = FileFacts {
            path: path.to_path_buf(),
            lang: LangId::Scala,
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

fn walk(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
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
            if let (Some(owner), Some(body)) = (receiver, node.child_by_field_name("body")) {
                let first = facts.symbols.len();
                walk(body, src, Some(&owner), None, facts);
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
            if let Some(cp) = node.child_by_field_name("class_parameters") {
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
                            span: node_span(case),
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
            if let Some(body) = node.child_by_field_name("body") {
                let mut bcur = body.walk();
                for child in body.named_children(&mut bcur) {
                    walk(child, src, Some(&type_name), None, facts);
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
        "val_definition" | "var_definition" => {
            if let Some(sym_idx) = cur_sym
                && let Some(pat) = node.child_by_field_name("pattern")
                && pat.kind() == "identifier"
            {
                let source = if let Some(ty) = node.child_by_field_name("type") {
                    Some(TypeSource::Explicit(TypeRef::from_raw(node_text(ty, src))))
                } else {
                    node.child_by_field_name("value")
                        .and_then(|v| infer_expr_source(v, src))
                };
                if let Some(s) = source {
                    facts.symbols[sym_idx].locals.push(LocalBinding {
                        name: node_text(pat, src).to_string(),
                        decl_byte: node.start_byte(),
                        scope_span: find_enclosing_scope(node),
                        source: s,
                    });
                }
            }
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
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, facts);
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
    let Some(func) = node.child_by_field_name("function") else {
        return;
    };
    let func = unwrap_parens(func);
    let (callee_name, receiver, line) = match func.kind() {
        "field_expression" => {
            let Some(field) = func.child_by_field_name("field") else {
                return;
            };
            (
                node_text(field, src).to_string(),
                func.child_by_field_name("value")
                    .and_then(|v| parse_receiver(v, src)),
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

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_parens(node);
    match node.kind() {
        "instance_expression" => node
            .named_child(0)
            .map(|t| TypeSource::Constructed(written_type(t, src))),
        "call_expression" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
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
        "instance_expression" => node
            .named_child(0)
            .map(|t| ReceiverExpr::Constructed(written_type(t, src))),
        "field_expression" => {
            let mut chain = Vec::new();
            collect_chain(node, src, &mut chain);
            (!chain.is_empty()).then_some(ReceiverExpr::FieldChain(chain))
        }
        "call_expression" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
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
        let arg = unwrap_parens(child);
        let parsed = match arg.kind() {
            "identifier" => ArgExpr::Ident(node_text(arg, src).to_string()),
            "instance_expression" => arg
                .named_child(0)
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
        "integer_literal" => Some(PrimitiveType::Int),
        "floating_point_literal" => Some(PrimitiveType::Float),
        "string" => Some(PrimitiveType::String),
        "boolean_literal" => Some(PrimitiveType::Bool),
        "character_literal" => Some(PrimitiveType::Char),
        "null_literal" => Some(PrimitiveType::Null),
        _ => None,
    }
}
