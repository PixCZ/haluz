use std::path::Path;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, LangId, LocalBinding, ParamDef, PrimitiveType,
    ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    normalize_type_name,
};
use crate::lang::{
    LanguageLayer, compact_signature, find_enclosing_scope, memo_receiver, named, node_span,
    node_text, receiver_link, top_level_scope, unwrap_parens,
};

pub struct PascalLayer;

impl LanguageLayer for PascalLayer {
    fn id(&self) -> LangId {
        LangId::Pascal
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["pas", "pp", "dpr", "lpr"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_pascal::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts {
            path: path.to_path_buf(),
            lang: LangId::Pascal,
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
        "declType" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let Some(ty_node) = node.child_by_field_name("type") else {
                return;
            };
            // `class helper for T` / `record helper for T` are separate grammar nodes.
            if matches!(ty_node.kind(), "declClass" | "declIntf" | "declHelper") {
                let kind = if ty_node.kind() == "declIntf" {
                    TypeKind::Interface
                } else {
                    TypeKind::Class
                };
                let mut supertypes = Vec::new();
                let mut fields = Vec::new();
                collect_pascal_class(
                    ty_node,
                    src,
                    &type_name,
                    &mut supertypes,
                    &mut fields,
                    facts,
                );
                facts.types.push(TypeDef {
                    name: type_name,
                    kind,
                    supertypes,
                    fields,
                    span: node_span(node),
                    schema: None,
                });
            }
            return;
        }
        "defProc" => {
            let Some(header) = node.child_by_field_name("header") else {
                return;
            };
            let Some(name_node) = header.child_by_field_name("name") else {
                return;
            };
            let (owner, name) = if name_node.kind() == "genericDot" {
                let lhs = name_node
                    .child_by_field_name("lhs")
                    .map(|n| node_text(n, src).to_string());
                let rhs = name_node
                    .child_by_field_name("rhs")
                    .map(|n| node_text(n, src).to_string())
                    .unwrap_or_default();
                (lhs, rhs)
            } else {
                (
                    cur_type.map(str::to_string),
                    node_text(name_node, src).to_string(),
                )
            };
            let params = header
                .child_by_field_name("args")
                .map(|a| extract_params(a, src))
                .unwrap_or_default();
            let return_type = header
                .child_by_field_name("type")
                .map(|t| TypeRef::from_raw(node_text(t, src)));
            let body = node.child_by_field_name("body");
            let sig = compact_signature(src, header, None);
            let sym_idx = facts.symbols.len();
            let owner_clone = owner.clone();
            facts.symbols.push(SymbolDef {
                name,
                owner_type: owner,
                trait_name: None,
                kind: if owner_clone.is_some() {
                    SymbolKind::Method
                } else {
                    SymbolKind::Function
                },
                params,
                return_type,
                signature: sig,
                span: node_span(node),
                locals: Vec::new(),
                decl: Default::default(),
            });
            if let Some(local) = node.child_by_field_name("local") {
                extract_vars(local, src, find_enclosing_scope(node), sym_idx, facts);
            }
            if let Some(b) = body {
                walk(b, src, owner_clone.as_deref(), Some(sym_idx), facts);
            }
            return;
        }
        "assignment" => {
            if let Some(sym_idx) = cur_sym
                && let Some(lhs) = node.child_by_field_name("lhs")
                && let Some(rhs) = node.child_by_field_name("rhs")
                && lhs.kind() == "identifier"
                && rhs.kind() == "exprDot"
                && let Some(obj) = rhs.child_by_field_name("lhs")
                && let Some(meth) = rhs.child_by_field_name("rhs")
                && node_text(meth, src).eq_ignore_ascii_case("Create")
            {
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(lhs, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: find_enclosing_scope(node),
                    source: TypeSource::Constructed(normalize_type_name(node_text(obj, src))),
                });
            }
            // `A := X.Foo` is a field/property read or a parameterless call; resolver decides.
            if let Some(site) = node
                .child_by_field_name("rhs")
                .and_then(|r| bare_call(r, src, cur_type, cur_sym))
            {
                facts.method_refs.push(site);
            }
        }
        // Pascal has no expression statements: a bare `X.Foo;` / `Foo;` is a call.
        "statement" => {
            if let Some(site) = node
                .named_child(0)
                .and_then(|e| bare_call(e, src, cur_type, cur_sym))
            {
                facts.calls.push(site);
            }
        }
        "exprCall" => {
            extract_call(node, src, cur_type, cur_sym, facts);
        }
        // Program/unit-level `var O: TOrder;` is visible to every routine below it.
        "declVars" if cur_sym.is_none() => {
            let scope_span = top_level_scope(node);
            for child in named(node).into_iter().filter(|c| c.kind() == "declVar") {
                if let (Some(n), Some(t)) = (
                    child.child_by_field_name("name"),
                    child.child_by_field_name("type"),
                ) {
                    facts.top_locals.push(LocalBinding {
                        name: node_text(n, src).to_string(),
                        decl_byte: child.start_byte(),
                        scope_span,
                        source: TypeSource::Explicit(TypeRef::from_raw(node_text(t, src))),
                    });
                }
            }
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, facts);
    }
}

fn collect_pascal_class(
    node: Node<'_>,
    src: &[u8],
    owner: &str,
    supertypes: &mut Vec<String>,
    fields: &mut Vec<FieldDef>,
    facts: &mut FileFacts,
) {
    let mut cursor = node.walk();
    // `class helper(TBase) for T`: only the parenthesised parent is a supertype, not `T`.
    let parent_ids: Vec<usize> = node
        .children_by_field_name("parent", &mut node.walk())
        .map(|n| n.id())
        .collect();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "typeref" && parent_ids.contains(&child.id()) {
            let norm = normalize_type_name(node_text(child, src));
            if !norm.is_empty() && !supertypes.contains(&norm) {
                supertypes.push(norm);
            }
        }
        match child.kind() {
            "declField" | "declProp" => {
                if let Some(n) = child.child_by_field_name("name") {
                    fields.push(FieldDef {
                        init: None,
                        name: node_text(n, src).to_string(),
                        type_ref: child
                            .child_by_field_name("type")
                            .map(|t| TypeRef::from_raw(node_text(t, src))),
                        span: node_span(child),
                    });
                }
            }
            "declProc" => {
                if let Some(n) = child.child_by_field_name("name") {
                    facts.symbols.push(SymbolDef {
                        name: node_text(n, src).to_string(),
                        owner_type: Some(owner.to_string()),
                        trait_name: None,
                        kind: SymbolKind::Method,
                        params: child
                            .child_by_field_name("args")
                            .map(|a| extract_params(a, src))
                            .unwrap_or_default(),
                        return_type: child
                            .child_by_field_name("type")
                            .map(|t| TypeRef::from_raw(node_text(t, src))),
                        signature: compact_signature(src, child, None),
                        span: node_span(child),
                        locals: Vec::new(),
                        decl: Default::default(),
                    });
                }
            }
            "declSection" => {
                collect_pascal_class(child, src, owner, supertypes, fields, facts);
            }
            _ => {}
        }
    }
}

fn extract_params(args: Node<'_>, src: &[u8]) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = args.walk();
    for child in args.named_children(&mut cursor) {
        if child.kind() == "declArg" {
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

fn extract_vars(
    local: Node<'_>,
    src: &[u8],
    scope_span: crate::ir::Span,
    sym_idx: usize,
    facts: &mut FileFacts,
) {
    let mut cursor = local.walk();
    for child in local.named_children(&mut cursor) {
        if child.kind() == "declVar"
            && let Some(n) = child.child_by_field_name("name")
            && let Some(t) = child.child_by_field_name("type")
        {
            facts.symbols[sym_idx].locals.push(LocalBinding {
                name: node_text(n, src).to_string(),
                decl_byte: child.start_byte(),
                scope_span,
                source: TypeSource::Explicit(TypeRef::from_raw(node_text(t, src))),
            });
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
    let Some(entity) = node.child_by_field_name("entity") else {
        return;
    };
    let Some((callee_name, receiver, line)) = callee(unwrap_parens(entity), src, cur_type) else {
        return;
    };

    let args = node
        .child_by_field_name("args")
        .map(|a| {
            let mut out = Vec::new();
            let mut c = a.walk();
            for sub in a.named_children(&mut c) {
                facts
                    .method_refs
                    .extend(bare_call(sub, src, cur_type, cur_sym));
                if sub.kind() == "identifier" {
                    out.push(ArgExpr::Ident(node_text(sub, src).to_string()));
                } else if sub.kind() == "literalNumber" {
                    out.push(ArgExpr::Literal(PrimitiveType::Int));
                } else if sub.kind() == "literalString" {
                    out.push(ArgExpr::Literal(PrimitiveType::String));
                } else {
                    out.push(ArgExpr::Unknown);
                }
            }
            out
        })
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

/// Name, receiver and line of a routine named by `X.Foo` or `Foo`.
fn callee(
    entity: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
) -> Option<(String, Option<ReceiverExpr>, usize)> {
    match entity.kind() {
        "exprDot" => {
            let rhs = entity.child_by_field_name("rhs")?;
            let recv = entity
                .child_by_field_name("lhs")
                .and_then(|l| parse_receiver(l, src));
            Some((
                node_text(rhs, src).to_string(),
                recv,
                rhs.start_position().row + 1,
            ))
        }
        "identifier" => Some((
            node_text(entity, src).to_string(),
            cur_type.map(|_| ReceiverExpr::This),
            entity.start_position().row + 1,
        )),
        _ => None,
    }
}

/// `X.Foo` / `Foo` without `()`, legal for parameterless routines.
fn bare_call(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
) -> Option<CallSite> {
    let (callee_name, receiver, line) = callee(node, src, cur_type)?;
    Some(CallSite {
        type_args: Vec::new(),
        ref_args: 0,
        callee_name,
        receiver,
        args: Vec::new(),
        enclosing_symbol: cur_sym,
        enclosing_type: cur_type.map(str::to_string),
        line,
        byte_offset: node.start_byte(),
    })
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
        "identifier" => {
            let t = node_text(node, src);
            if t.eq_ignore_ascii_case("Self") {
                Some(ReceiverExpr::This)
            } else {
                Some(ReceiverExpr::Ident(t.to_string()))
            }
        }
        "exprDot" => {
            let lhs = node.child_by_field_name("lhs")?;
            let rhs = node.child_by_field_name("rhs")?;
            Some(ReceiverExpr::FieldChain(vec![
                node_text(lhs, src).to_string(),
                node_text(rhs, src).to_string(),
            ]))
        }
        _ => None,
    }
}
