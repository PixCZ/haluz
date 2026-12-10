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

pub struct TypeScriptLayer;
pub struct JavaScriptLayer;

impl LanguageLayer for TypeScriptLayer {
    fn id(&self) -> LangId {
        LangId::TypeScript
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["ts", "tsx", "mts", "cts"]
    }

    fn ts_language(&self, ext: &str) -> Option<Language> {
        Some(if ext.eq_ignore_ascii_case("tsx") {
            tree_sitter_typescript::LANGUAGE_TSX.into()
        } else {
            tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into()
        })
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        extract_ts_js(LangId::TypeScript, path, source, tree)
    }
}

impl LanguageLayer for JavaScriptLayer {
    fn id(&self) -> LangId {
        LangId::JavaScript
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["js", "jsx", "mjs", "cjs"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_javascript::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        extract_ts_js(LangId::JavaScript, path, source, tree)
    }
}

fn extract_ts_js(lang: LangId, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
    let mut facts = FileFacts {
        path: path.to_path_buf(),
        lang,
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

fn extract_ts_type_bounds(
    node: Node<'_>,
    src: &[u8],
    parent: &HashMap<String, String>,
) -> HashMap<String, String> {
    let mut bounds = parent.clone();
    let mut tps_node = node.child_by_field_name("type_parameters");
    if tps_node.is_none() {
        let mut cursor = node.walk();
        for ch in node.named_children(&mut cursor) {
            if ch.kind() == "type_parameters" {
                tps_node = Some(ch);
                break;
            }
        }
    }
    let Some(tps) = tps_node else {
        return bounds;
    };
    let mut tcur = tps.walk();
    for tp in tps.named_children(&mut tcur) {
        if tp.kind() != "type_parameter" {
            continue;
        }
        let Some(name_node) = tp.child_by_field_name("name") else {
            continue;
        };
        let param_name = node_text(name_node, src).trim().to_string();
        if let Some(constraint) = tp.child_by_field_name("constraint") {
            let mut ccur = constraint.walk();
            if let Some(bound_node) = constraint.named_children(&mut ccur).next() {
                let norm = normalize_type_name(node_text(bound_node, src));
                if !param_name.is_empty() && !norm.is_empty() {
                    bounds.insert(param_name, norm);
                }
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
        "import_statement" => {
            extract_imports(node, src, &mut facts.imports);
            return;
        }
        "class_declaration"
        | "abstract_class_declaration"
        | "interface_declaration"
        | "type_alias_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let kind = match node.kind() {
                "interface_declaration" => TypeKind::Interface,
                "type_alias_declaration" => TypeKind::TypeAlias,
                _ => TypeKind::Class,
            };

            let class_bounds = extract_ts_type_bounds(node, src, type_bounds);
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
                }
            }

            if let Some(body) = node.child_by_field_name("body") {
                let mut bcursor = body.walk();
                for member in body.named_children(&mut bcursor) {
                    match member.kind() {
                        "public_field_definition" | "field_definition" | "property_signature" => {
                            if let Some(fname) = member.child_by_field_name("name") {
                                let type_ref = member.child_by_field_name("type").map(|t| {
                                    resolve_bounded_type_ref(
                                        strip_type_colon(node_text(t, src)),
                                        &class_bounds,
                                    )
                                });
                                fields.push(FieldDef {
                                    name: node_text(fname, src).to_string(),
                                    type_ref,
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
                                collect_ctor_prop_fields(params, src, &class_bounds, &mut fields);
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
        "method_definition"
        | "function_declaration"
        | "method_signature"
        | "abstract_method_signature" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let sym_bounds = extract_ts_type_bounds(node, src, type_bounds);
            let kind = if name == "constructor" {
                SymbolKind::Constructor
            } else if node.kind() == "function_declaration" {
                SymbolKind::Function
            } else {
                SymbolKind::Method
            };
            let return_type = if kind == SymbolKind::Constructor {
                cur_type.map(TypeRef::from_raw)
            } else {
                node.child_by_field_name("return_type").map(|t| {
                    resolve_bounded_type_ref(strip_type_colon(node_text(t, src)), &sym_bounds)
                })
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
        "assignment_expression" => {
            if let Some(left) = node.child_by_field_name("left")
                && let Some(right) = node.child_by_field_name("right")
                && let Some(proto_owner) = extract_prototype_owner(left, src)
            {
                walk(right, src, Some(&proto_owner), cur_sym, type_bounds, facts);
                return;
            }
        }
        "arrow_function" | "function_expression" => {
            if let Some(sym_idx) = cur_sym {
                let scope_span = node_span(node);
                let decl_byte = node.start_byte();
                if let Some(params_node) = node.child_by_field_name("parameters") {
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
        }
        "lexical_declaration" | "variable_declaration" => {
            extract_var_decls(node, src, cur_type, cur_sym, type_bounds, facts);
        }
        "call_expression" => {
            extract_call(node, src, cur_type, cur_sym, facts);
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, type_bounds, facts);
    }
}

fn extract_imports(node: Node<'_>, src: &[u8], out: &mut Vec<Import>) {
    let module_path = node
        .child_by_field_name("source")
        .map(|s| node_text(s, src).trim_matches(&['"', '\''][..]).to_string())
        .unwrap_or_default();
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "import_clause" {
            collect_import_clause(child, src, &module_path, out);
        }
    }
}

fn collect_import_clause(node: Node<'_>, src: &[u8], module_path: &str, out: &mut Vec<Import>) {
    match node.kind() {
        "identifier" => {
            let name = node_text(node, src).to_string();
            out.push(Import {
                local_name: name.clone(),
                original_name: name,
                module_path: module_path.to_string(),
            });
        }
        "import_specifier" => {
            let orig = node
                .child_by_field_name("name")
                .map(|n| node_text(n, src).to_string())
                .unwrap_or_default();
            let local = node
                .child_by_field_name("alias")
                .map(|n| node_text(n, src).to_string())
                .unwrap_or_else(|| orig.clone());
            if !orig.is_empty() {
                out.push(Import {
                    local_name: local,
                    original_name: orig,
                    module_path: module_path.to_string(),
                });
            }
        }
        _ => {
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                collect_import_clause(child, src, module_path, out);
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

fn collect_ctor_prop_fields(
    params: Node<'_>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
    fields: &mut Vec<FieldDef>,
) {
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
            let type_ref = child.child_by_field_name("type").map(|t| {
                resolve_bounded_type_ref(strip_type_colon(node_text(t, src)), type_bounds)
            });
            fields.push(FieldDef {
                name,
                type_ref,
                span: node_span(child),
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
            let type_ref = child.child_by_field_name("type").map(|t| {
                resolve_bounded_type_ref(strip_type_colon(node_text(t, src)), type_bounds)
            });
            out.push(ParamDef {
                name,
                type_ref,
                is_variadic,
            });
        } else if child.kind() == "identifier" {
            out.push(ParamDef {
                name: node_text(child, src).to_string(),
                type_ref: None,
                is_variadic: false,
            });
        }
    }
    out
}

fn extract_var_decls(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    type_bounds: &HashMap<String, String>,
    facts: &mut FileFacts,
) {
    let scope_span = find_enclosing_scope(node);
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "variable_declarator" {
            continue;
        }
        let Some(name_node) = child.child_by_field_name("name") else {
            continue;
        };
        let value = child.child_by_field_name("value");

        // Top-level or nested `const foo = (a: User) => ...` arrow function definitions.
        if let Some(val) = value
            && val.kind() == "arrow_function"
            && cur_sym.is_none()
        {
            let arrow_bounds = extract_ts_type_bounds(val, src, type_bounds);
            let name = node_text(name_node, src).to_string();
            let params = val
                .child_by_field_name("parameters")
                .map(|p| extract_params(p, src, &arrow_bounds))
                .unwrap_or_default();
            let return_type = val.child_by_field_name("return_type").map(|t| {
                resolve_bounded_type_ref(strip_type_colon(node_text(t, src)), &arrow_bounds)
            });
            let body = val.child_by_field_name("body");
            let sig = compact_signature(src, node, body.map(|b| b.start_byte()));
            let idx = facts.symbols.len();
            facts.symbols.push(SymbolDef {
                name,
                owner_type: cur_type.map(str::to_string),
                trait_name: None,
                kind: SymbolKind::Function,
                params,
                return_type,
                signature: sig,
                span: node_span(node),
                locals: Vec::new(),
            });
            if let Some(b) = body {
                walk(b, src, cur_type, Some(idx), &arrow_bounds, facts);
            }
            continue;
        }

        if let Some(sym_idx) = cur_sym
            && name_node.kind() == "identifier"
        {
            let name = node_text(name_node, src).to_string();
            let source = if let Some(ann) = child.child_by_field_name("type") {
                TypeSource::Explicit(resolve_bounded_type_ref(
                    strip_type_colon(node_text(ann, src)),
                    type_bounds,
                ))
            } else if let Some(val) = value {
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
        "member_expression" => {
            let Some(prop) = func.child_by_field_name("property") else {
                return;
            };
            let recv = func
                .child_by_field_name("object")
                .and_then(|o| parse_receiver(o, src));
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
        "new_expression" => node
            .child_by_field_name("constructor")
            .map(|c| TypeSource::Constructed(normalize_type_name(node_text(c, src)))),
        "call_expression" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "member_expression" => {
                    let method = node_text(func.child_by_field_name("property")?, src).to_string();
                    let receiver = func
                        .child_by_field_name("object")
                        .and_then(|o| parse_receiver(o, src));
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
        "member_expression" => {
            let obj = node.child_by_field_name("object")?;
            let prop = node.child_by_field_name("property")?;
            Some(TypeSource::FieldAccess {
                receiver: parse_receiver(obj, src)?,
                field: node_text(prop, src).to_string(),
            })
        }
        "identifier" => Some(TypeSource::Alias(node_text(node, src).to_string())),
        "as_expression" | "type_assertion" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Explicit(TypeRef::from_raw(node_text(t, src)))),
        _ => parse_literal(node).map(TypeSource::Literal),
    }
}

fn parse_receiver(node: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let node = unwrap_await_and_parens(node);
    match node.kind() {
        "this" => Some(ReceiverExpr::This),
        "identifier" => Some(ReceiverExpr::Ident(node_text(node, src).to_string())),
        "new_expression" => node
            .child_by_field_name("constructor")
            .map(|c| ReceiverExpr::Constructed(normalize_type_name(node_text(c, src)))),
        "member_expression" => {
            let mut chain = Vec::new();
            collect_member_chain(node, src, &mut chain);
            if chain.is_empty() {
                None
            } else {
                Some(ReceiverExpr::FieldChain(chain))
            }
        }
        "call_expression" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            match func.kind() {
                "member_expression" => {
                    let method = node_text(func.child_by_field_name("property")?, src).to_string();
                    let receiver = func
                        .child_by_field_name("object")
                        .and_then(|o| parse_receiver(o, src))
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
        "this" => out.push("this".to_string()),
        "identifier" => out.push(node_text(node, src).to_string()),
        "member_expression" => {
            if let Some(obj) = node.child_by_field_name("object") {
                collect_member_chain(obj, src, out);
            }
            if let Some(prop) = node.child_by_field_name("property") {
                out.push(node_text(prop, src).to_string());
            }
        }
        _ => {}
    }
}

fn parse_args(args_node: Node<'_>, src: &[u8]) -> Vec<ArgExpr> {
    let mut out = Vec::new();
    let mut cursor = args_node.walk();
    for child in args_node.named_children(&mut cursor) {
        let arg = unwrap_await_and_parens(child);
        let parsed = match arg.kind() {
            "identifier" => ArgExpr::Ident(node_text(arg, src).to_string()),
            "new_expression" => arg
                .child_by_field_name("constructor")
                .map(|c| ArgExpr::Constructed(normalize_type_name(node_text(c, src))))
                .unwrap_or(ArgExpr::Unknown),
            "call_expression" => {
                if let Some(func) = arg.child_by_field_name("function") {
                    let func = unwrap_parens(func);
                    let arg_count = named_child_count(arg.child_by_field_name("arguments"));
                    match func.kind() {
                        "member_expression" => func
                            .child_by_field_name("property")
                            .map(|p| ArgExpr::Call {
                                receiver: func
                                    .child_by_field_name("object")
                                    .and_then(|o| parse_receiver(o, src))
                                    .map(Box::new),
                                method: node_text(p, src).to_string(),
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

fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    match node.kind() {
        "number" => {
            // Tree-sitter JS/TS merges int and float into `number`; resolved via canonical_primitive.
            Some(PrimitiveType::Int)
        }
        "string" | "template_string" => Some(PrimitiveType::String),
        "true" | "false" => Some(PrimitiveType::Bool),
        "null" | "undefined" => Some(PrimitiveType::Null),
        _ => None,
    }
}
