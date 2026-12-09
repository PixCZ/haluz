use std::path::Path;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, LangId, LocalBinding, ParamDef, ReceiverExpr,
    SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource, normalize_type_name,
};
use crate::lang::{
    LanguageLayer, compact_signature, find_enclosing_scope, line_snippet, named_child_count,
    node_span, node_text, unwrap_parens,
};

pub struct VisualBasicLayer;

impl LanguageLayer for VisualBasicLayer {
    fn id(&self) -> LangId {
        LangId::VisualBasic
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["vb"]
    }

    fn ts_language(&self, _ext: &str) -> Language {
        tree_sitter_vb_dotnet::LANGUAGE.into()
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts {
            path: path.to_path_buf(),
            lang: LangId::VisualBasic,
            imports: Vec::new(),
            types: Vec::new(),
            symbols: Vec::new(),
            calls: Vec::new(),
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
        "class_block" | "interface_block" | "structure_block" | "module_block" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let kind = match node.kind() {
                "interface_block" => TypeKind::Interface,
                "structure_block" => TypeKind::Struct,
                _ => TypeKind::Class,
            };
            let mut fields = Vec::new();
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if child.kind() == "field_declaration" {
                    let mut fc = child.walk();
                    for decl in child.named_children(&mut fc) {
                        if decl.kind() == "variable_declarator"
                            && let Some(vn) = decl.child_by_field_name("name")
                        {
                            fields.push(FieldDef {
                                name: node_text(vn, src).to_string(),
                                type_ref: extract_as_type(decl, src),
                                span: node_span(decl),
                            });
                        }
                    }
                }
            }
            facts.types.push(TypeDef {
                name: type_name.clone(),
                kind,
                supertypes: Vec::new(),
                fields,
                span: node_span(node),
            });
            let mut c2 = node.walk();
            for child in node.named_children(&mut c2) {
                walk(child, src, Some(&type_name), None, facts);
            }
            return;
        }
        "method_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let params = node
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src))
                .unwrap_or_default();
            let return_type = extract_as_type(node, src);
            let sym_idx = facts.symbols.len();
            facts.symbols.push(SymbolDef {
                name,
                owner_type: cur_type.map(str::to_string),
                trait_name: None,
                kind: if cur_type.is_some() {
                    SymbolKind::Method
                } else {
                    SymbolKind::Function
                },
                params,
                return_type,
                signature: compact_signature(src, node, None),
                span: node_span(node),
                locals: Vec::new(),
            });
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if child.kind() == "statement" {
                    walk(child, src, cur_type, Some(sym_idx), facts);
                }
            }
            return;
        }
        "dim_statement" => {
            if let Some(sym_idx) = cur_sym
                && let Some(n) = node.child_by_field_name("name")
            {
                let source = if let Some(tr) = extract_as_type(node, src) {
                    Some(TypeSource::Explicit(tr))
                } else {
                    node.child_by_field_name("initializer")
                        .and_then(|i| infer_expr_source(i, src))
                };
                if let Some(s) = source {
                    facts.symbols[sym_idx].locals.push(LocalBinding {
                        name: node_text(n, src).to_string(),
                        decl_byte: node.start_byte(),
                        scope_span: find_enclosing_scope(node),
                        source: s,
                    });
                }
            }
        }
        "invocation" => {
            extract_invocation(node, src, cur_type, cur_sym, facts);
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, facts);
    }
}

fn extract_as_type(node: Node<'_>, src: &[u8]) -> Option<TypeRef> {
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "as_clause"
            && let Some(t) = child.child_by_field_name("type")
        {
            return Some(TypeRef::from_raw(node_text(t, src)));
        }
    }
    None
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
            let type_ref = extract_as_type(child, src);
            out.push(ParamDef {
                name,
                type_ref,
                is_variadic: false,
            });
        }
    }
    out
}

fn extract_invocation(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let Some(target) = node.child_by_field_name("target") else {
        return;
    };
    let target = unwrap_parens(target);
    let (callee_name, receiver, line) = match target.kind() {
        "member_access" => {
            let Some(m) = target.child_by_field_name("member") else {
                return;
            };
            let recv = target
                .child_by_field_name("object")
                .and_then(|o| parse_receiver(o, src));
            (
                node_text(m, src).to_string(),
                recv,
                m.start_position().row + 1,
            )
        }
        "identifier" => (
            node_text(target, src).to_string(),
            cur_type.map(|_| ReceiverExpr::This),
            target.start_position().row + 1,
        ),
        _ => return,
    };
    let args = node
        .child_by_field_name("arguments")
        .map(|a| {
            let mut out = Vec::new();
            let mut c = a.walk();
            for sub in a.named_children(&mut c) {
                let inner = sub.named_child(0).unwrap_or(sub);
                let txt = node_text(inner, src).trim();
                if txt
                    .chars()
                    .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
                    && txt
                        .chars()
                        .next()
                        .is_some_and(|ch| ch.is_ascii_alphabetic())
                {
                    out.push(ArgExpr::Ident(txt.to_string()));
                } else {
                    out.push(ArgExpr::Unknown);
                }
            }
            out
        })
        .unwrap_or_default();

    facts.calls.push(CallSite {
        callee_name,
        receiver,
        args,
        enclosing_symbol: cur_sym,
        enclosing_type: cur_type.map(str::to_string),
        line,
        byte_offset: node.start_byte(),
        snippet: line_snippet(src, line),
    });
}

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let inner = if node.kind() == "expression" {
        node.named_child(0).unwrap_or(node)
    } else {
        node
    };
    match inner.kind() {
        "object_creation" => inner
            .child_by_field_name("type")
            .map(|t| TypeSource::Constructed(normalize_type_name(node_text(t, src)))),
        "invocation" => {
            let target = inner.child_by_field_name("target")?;
            let arg_count = named_child_count(inner.child_by_field_name("arguments"));
            match target.kind() {
                "member_access" => Some(TypeSource::CallReturn {
                    receiver: target
                        .child_by_field_name("object")
                        .and_then(|o| parse_receiver(o, src)),
                    method: node_text(target.child_by_field_name("member")?, src).to_string(),
                    arg_count,
                }),
                "identifier" => Some(TypeSource::CallReturn {
                    receiver: None,
                    method: node_text(target, src).to_string(),
                    arg_count,
                }),
                _ => None,
            }
        }
        "identifier" => Some(TypeSource::Alias(node_text(inner, src).to_string())),
        _ => None,
    }
}

fn parse_receiver(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let inner = if node.kind() == "expression" {
        node.named_child(0).unwrap_or(node)
    } else {
        node
    };
    match inner.kind() {
        "identifier" => {
            let t = node_text(inner, src);
            if t.eq_ignore_ascii_case("Me") {
                Some(ReceiverExpr::This)
            } else {
                Some(ReceiverExpr::Ident(t.to_string()))
            }
        }
        "member_access" => {
            let obj = inner.child_by_field_name("object")?;
            let mem = inner.child_by_field_name("member")?;
            let first = node_text(obj.named_child(0).unwrap_or(obj), src);
            let first_norm = if first.eq_ignore_ascii_case("Me") {
                "this".to_string()
            } else {
                first.to_string()
            };
            Some(ReceiverExpr::FieldChain(vec![
                first_norm,
                node_text(mem, src).to_string(),
            ]))
        }
        _ => None,
    }
}
