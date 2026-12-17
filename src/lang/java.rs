use std::collections::HashMap;
use std::path::Path;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, Import, LangId, LocalBinding, ParamDef, PrimitiveType,
    ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    normalize_type_name,
};
use crate::lang::{
    LanguageLayer, compact_signature, constructor_call, element_lambda_locals,
    find_enclosing_scope, method_ref, named, named_child_count, node_span, node_text,
    resolve_bounded_type_ref, unwrap_parens,
};

pub struct JavaLayer;

impl LanguageLayer for JavaLayer {
    fn id(&self) -> LangId {
        LangId::Java
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["java"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_java::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts {
            path: path.to_path_buf(),
            lang: LangId::Java,
            imports: Vec::new(),
            types: Vec::new(),
            symbols: Vec::new(),
            calls: Vec::new(),
            method_refs: Vec::new(),
            top_locals: Vec::new(),
            fn_aliases: Vec::new(),
            generics: crate::ir::Generics::default(),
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

fn extract_java_type_bounds(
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
        let mut param_name = None;
        let mut bound_type = None;
        let mut pcur = tp.walk();
        for sub in tp.named_children(&mut pcur) {
            match sub.kind() {
                "type_identifier" | "identifier" if param_name.is_none() => {
                    param_name = Some(node_text(sub, src).trim().to_string());
                }
                "type_bound" => {
                    let mut bcur = sub.walk();
                    if let Some(first) = sub.named_children(&mut bcur).next() {
                        let norm = normalize_type_name(node_text(first, src));
                        if !norm.is_empty() {
                            bound_type = Some(norm);
                        }
                    }
                }
                _ => {}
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
        "import_declaration" => {
            let text = node_text(node, src)
                .trim_start_matches("import")
                .trim()
                .trim_start_matches("static")
                .trim()
                .trim_end_matches(';')
                .trim();
            if !text.is_empty() && !text.ends_with(".*") {
                let short = text.rsplit('.').next().unwrap_or(text).to_string();
                facts.imports.push(Import {
                    local_name: short.clone(),
                    original_name: short,
                    module_path: text.to_string(),
                });
            }
            return;
        }
        "class_declaration"
        | "interface_declaration"
        | "enum_declaration"
        | "record_declaration"
        | "annotation_type_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let kind = match node.kind() {
                // `@interface` is an interface in Java.
                "interface_declaration" | "annotation_type_declaration" => TypeKind::Interface,
                "enum_declaration" => TypeKind::Enum,
                _ => TypeKind::Class,
            };

            let mut supertypes = Vec::new();
            for field in ["superclass", "interfaces", "super_interfaces", "permits"] {
                if let Some(sup_node) = node.child_by_field_name(field) {
                    collect_type_names(sup_node, src, &mut supertypes);
                }
            }
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if matches!(
                    child.kind(),
                    "superclass" | "super_interfaces" | "extends_interfaces"
                ) {
                    collect_type_names(child, src, &mut supertypes);
                }
            }

            let class_bounds = extract_java_type_bounds(node, src, type_bounds);
            record_generics(node, src, &type_name, facts);

            let mut fields = Vec::new();
            if let Some(body) = node.child_by_field_name("body") {
                let mut bcursor = body.walk();
                for member in body.named_children(&mut bcursor) {
                    if member.kind() == "field_declaration" {
                        extract_fields(member, src, &class_bounds, &mut fields);
                    }
                }
                // Enum constants are static fields of the enum's own type (`Color.RED.label()`).
                if kind == TypeKind::Enum {
                    for c in named(body)
                        .into_iter()
                        .filter(|c| c.kind() == "enum_constant")
                    {
                        if let Some(n) = c.child_by_field_name("name") {
                            fields.push(FieldDef {
                                init: None,
                                name: node_text(n, src).to_string(),
                                type_ref: Some(TypeRef::from_raw(&type_name)),
                                span: node_span(c),
                            });
                        }
                    }
                }
                // Record components act as fields too.
                if let Some(params) = node.child_by_field_name("parameters") {
                    for p in extract_params(params, src, &class_bounds) {
                        fields.push(FieldDef {
                            init: None,
                            name: p.name,
                            type_ref: p.type_ref,
                            span: node_span(params),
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
            });

            // Annotations of the type itself (`@Marker(value = "x") class A`).
            for child in named(node).into_iter().filter(|c| c.kind() == "modifiers") {
                walk(child, src, cur_type, cur_sym, &class_bounds, facts);
            }
            if let Some(body) = node.child_by_field_name("body") {
                let mut bcursor = body.walk();
                for child in body.named_children(&mut bcursor) {
                    walk(child, src, Some(&type_name), None, &class_bounds, facts);
                }
            }
            if node.kind() == "class_declaration" {
                lombok_members(node, src, &type_name, &class_bounds, facts);
            }
            return;
        }
        // Annotation elements (`String[] alternate() default {};`) are bodiless methods.
        "method_declaration"
        | "constructor_declaration"
        | "annotation_type_element_declaration" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            let sym_bounds = extract_java_type_bounds(node, src, type_bounds);
            let kind = if node.kind() == "constructor_declaration" {
                SymbolKind::Constructor
            } else {
                SymbolKind::Method
            };
            let return_type = if kind == SymbolKind::Constructor {
                cur_type.map(TypeRef::from_raw)
            } else {
                node.child_by_field_name("type")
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
            // Annotations on the method and its parameters (`@GetMapping(value = "/x")`).
            for child in named(node).into_iter().filter(|c| c.kind() == "modifiers") {
                walk(child, src, cur_type, cur_sym, &sym_bounds, facts);
            }
            if let Some(params) = node.child_by_field_name("parameters") {
                walk(params, src, cur_type, cur_sym, &sym_bounds, facts);
            }
            if let Some(b) = body {
                walk(b, src, cur_type, Some(sym_idx), &sym_bounds, facts);
            }
            return;
        }
        "lambda_expression" => {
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
        // `for (Storage s : all)`, `try (Storage t = ...)`, `o instanceof Storage m`.
        "enhanced_for_statement" | "resource" | "instanceof_expression" => {
            // `try (Scope s = ...) { }` closes `s` at its end: an implicit `s.close()`.
            if node.kind() == "resource"
                && let Some(name) = node.child_by_field_name("name")
            {
                facts.calls.push(CallSite {
                    callee_name: "close".to_string(),
                    receiver: Some(ReceiverExpr::Ident(node_text(name, src).to_string())),
                    args: Vec::new(),
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line: name.start_position().row + 1,
                    byte_offset: name.end_byte(),
                });
            }
            let ty = node
                .child_by_field_name(if node.kind() == "instanceof_expression" {
                    "right"
                } else {
                    "type"
                })
                .map(|t| node_text(t, src).trim())
                .filter(|t| *t != "var");
            if let (Some(sym_idx), Some(ty), Some(name)) =
                (cur_sym, ty, node.child_by_field_name("name"))
            {
                let scope_span = if node.kind() == "instanceof_expression" {
                    find_enclosing_scope(node)
                } else {
                    // The loop / try statement, resources included.
                    let mut scope = node;
                    while let Some(p) = scope.parent() {
                        scope = p;
                        if matches!(
                            p.kind(),
                            "enhanced_for_statement" | "try_with_resources_statement"
                        ) {
                            break;
                        }
                    }
                    node_span(scope)
                };
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(name, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span,
                    source: TypeSource::Explicit(resolve_bounded_type_ref(ty, type_bounds)),
                });
            } else if node.kind() == "enhanced_for_statement"
                && let (Some(sym_idx), Some(name), Some(value)) = (
                    cur_sym,
                    node.child_by_field_name("name"),
                    node.child_by_field_name("value"),
                )
                && let Some(recv) = parse_receiver(value, src)
            {
                // `for (var s : all)`
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(name, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: node_span(node),
                    source: TypeSource::ElementOf(recv),
                });
            }
        }
        "local_variable_declaration" => {
            if let Some(sym_idx) = cur_sym {
                extract_local(node, src, sym_idx, type_bounds, facts);
            }
        }
        // `Storage::save`, `this::save`, `s::save`; `Storage::new` constructs.
        "method_reference" => {
            let parts = named(node);
            if let (Some(&first), Some(&last)) = (parts.first(), parts.last()) {
                if node_text(node, src).trim_end().ends_with("::new") {
                    facts.calls.extend(constructor_call(
                        node,
                        Some(first),
                        Vec::new(),
                        src,
                        cur_type,
                        cur_sym,
                    ));
                } else if parts.len() >= 2 && last.kind() == "identifier" {
                    // `Outer.Inner::get`: a capitalised last segment is a nested type, not a field.
                    // shortcut: naming convention only; a field named like a type misreads.
                    let qualified_type = (first.kind() == "field_access")
                        .then(|| first.child_by_field_name("field"))
                        .flatten()
                        .map(|f| node_text(f, src))
                        .filter(|f| f.starts_with(|c: char| c.is_uppercase()));
                    let receiver = match first.kind() {
                        "this" => Some(ReceiverExpr::This),
                        _ if qualified_type.is_some() => {
                            qualified_type.map(|t| ReceiverExpr::Ident(t.to_string()))
                        }
                        "identifier" | "field_access" | "method_invocation" => {
                            parse_receiver(first, src)
                        }
                        _ => Some(ReceiverExpr::Ident(normalize_type_name(node_text(
                            first, src,
                        )))),
                    };
                    facts
                        .method_refs
                        .push(method_ref(node, last, receiver, src, cur_type, cur_sym));
                }
            }
        }
        // `this(n)` / `super(n)`: a call of the own or base constructor.
        "explicit_constructor_invocation" => {
            let class = std::iter::successors(node.parent(), |n| n.parent()).find(|n| {
                matches!(
                    n.kind(),
                    "class_declaration" | "enum_declaration" | "record_declaration"
                )
            });
            let target = match node.child_by_field_name("constructor").map(|c| c.kind()) {
                Some("super") => class
                    .and_then(|c| c.child_by_field_name("superclass"))
                    .and_then(|s| s.named_child(0)),
                _ => class.and_then(|c| c.child_by_field_name("name")),
            };
            let args = node
                .child_by_field_name("arguments")
                .map(|a| parse_args(a, src))
                .unwrap_or_default();
            facts
                .calls
                .extend(constructor_call(node, target, args, src, cur_type, cur_sym));
        }
        // `catch (Err e)`; a multi-catch `catch (A | B e)` stays untyped: `e` is their common
        // supertype, which neither alternative names.
        "catch_formal_parameter" => {
            let ty = named(node)
                .into_iter()
                .find(|c| c.kind() == "catch_type")
                .filter(|t| t.named_child_count() == 1)
                .and_then(|t| t.named_child(0));
            if let (Some(sym_idx), Some(ty), Some(name)) =
                (cur_sym, ty, node.child_by_field_name("name"))
            {
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(name, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: node.parent().map_or_else(|| node_span(node), node_span),
                    source: TypeSource::Explicit(resolve_bounded_type_ref(
                        node_text(ty, src),
                        type_bounds,
                    )),
                });
            }
        }
        // `@Marker(value = "x")` sets the annotation element `Marker.value`.
        "annotation" | "marker_annotation" => {
            // `@PreAuthorize(..)`, `@TransactionalWrite`: the annotation is used, like `new X()`.
            if let Some(name) = node.child_by_field_name("name") {
                facts.calls.extend(constructor_call(
                    node,
                    Some(name),
                    Vec::new(),
                    src,
                    cur_type,
                    cur_sym,
                ));
            }
            if let (Some(owner), Some(args)) = (
                node.child_by_field_name("name"),
                node.child_by_field_name("arguments"),
            ) {
                let owner = ReceiverExpr::Cast(normalize_type_name(node_text(owner, src)));
                let items = named(args);
                // `@Marker(a = 1)` sets `a`; the shorthand `@Marker("x")` sets `value`.
                let keys: Vec<(String, Node<'_>)> =
                    if items.iter().any(|p| p.kind() == "element_value_pair") {
                        items
                            .iter()
                            .filter(|p| p.kind() == "element_value_pair")
                            .filter_map(|p| p.child_by_field_name("key"))
                            .map(|k| (node_text(k, src).to_string(), k))
                            .collect()
                    } else {
                        items
                            .first()
                            .map(|v| ("value".to_string(), *v))
                            .into_iter()
                            .collect()
                    };
                for (callee_name, at) in keys {
                    facts.calls.push(CallSite {
                        callee_name,
                        receiver: Some(owner.clone()),
                        args: Vec::new(),
                        enclosing_symbol: cur_sym,
                        enclosing_type: cur_type.map(str::to_string),
                        line: at.start_position().row + 1,
                        byte_offset: at.start_byte(),
                    });
                }
            }
        }
        "object_creation_expression" => {
            let args = node
                .child_by_field_name("arguments")
                .map(|a| parse_args(a, src))
                .unwrap_or_default();
            let ty = node.child_by_field_name("type");
            facts
                .calls
                .extend(constructor_call(node, ty, args, src, cur_type, cur_sym));
            // `new SpanExporter() { ... }`: its methods belong to `Outer$1`, a subtype of
            // `SpanExporter`, and not to the enclosing class.
            if let Some(body) = named(node).into_iter().find(|c| c.kind() == "class_body") {
                let outer = cur_type.unwrap_or_default();
                let prefix = format!("{outer}$");
                let anon = format!(
                    "{prefix}{}",
                    facts
                        .types
                        .iter()
                        .filter(|t| t.name.starts_with(&prefix))
                        .count()
                        + 1
                );
                let base = ty.map(|t| normalize_type_name(node_text(t, src)));
                let mut fields = Vec::new();
                for member in named(body)
                    .into_iter()
                    .filter(|m| m.kind() == "field_declaration")
                {
                    extract_fields(member, src, type_bounds, &mut fields);
                }
                facts.types.push(TypeDef {
                    name: anon.clone(),
                    kind: TypeKind::Class,
                    supertypes: base.iter().cloned().collect(),
                    fields,
                    span: node_span(body),
                });
                if let Some(base) = base {
                    facts.generics.supers.push((anon.clone(), base, Vec::new()));
                }
                if let Some(a) = node.child_by_field_name("arguments") {
                    walk(a, src, cur_type, cur_sym, type_bounds, facts);
                }
                for member in named(body) {
                    walk(member, src, Some(&anon), None, type_bounds, facts);
                }
                return;
            }
        }
        "method_invocation" => {
            if let Some(name_node) = node.child_by_field_name("name") {
                let callee = node_text(name_node, src).to_string();
                let object = node.child_by_field_name("object");
                let receiver = object
                    .and_then(|o| parse_receiver(o, src))
                    .or_else(|| static_import_owner(&callee, facts).map(ReceiverExpr::Ident))
                    .or_else(|| cur_type.map(|_| ReceiverExpr::This));
                if let (Some(sym_idx), Some(_), Some(recv), Some(args)) = (
                    cur_sym,
                    object,
                    &receiver,
                    node.child_by_field_name("arguments"),
                ) {
                    for lambda in named(args)
                        .into_iter()
                        .filter(|a| a.kind() == "lambda_expression")
                    {
                        let params = lambda_param_names(lambda, src);
                        let locals = element_lambda_locals(&callee, recv, lambda, &params);
                        facts.symbols[sym_idx].locals.extend(locals);
                    }
                }
                let args = node
                    .child_by_field_name("arguments")
                    .map(|a| parse_args(a, src))
                    .unwrap_or_default();
                let line = name_node.start_position().row + 1;
                facts.calls.push(CallSite {
                    callee_name: callee,
                    receiver,
                    args,
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line,
                    byte_offset: node.start_byte(),
                });
            }
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, type_bounds, facts);
    }
}

fn collect_type_names(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    match node.kind() {
        "type_identifier" | "identifier" | "scoped_type_identifier" => {
            let norm = normalize_type_name(node_text(node, src));
            if !norm.is_empty() && !out.contains(&norm) {
                out.push(norm);
            }
        }
        "generic_type" => {
            if let Some(first) = node.named_child(0) {
                collect_type_names(first, src, out);
            }
        }
        _ => {
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                collect_type_names(child, src, out);
            }
        }
    }
}

/// Lombok writes accessors and builders at compile time, so without these symbols a call chain
/// like `acc.getOwner().getName()` loses its type at `getOwner()` and `User::getName` finds
/// nothing. Covers `@Data/@Value/@Getter/@Setter` (class or field) and class-level `@Builder`.
// shortcut: `@Accessors(chain = true)` only, no `fluent`, `@Singular`, `@With`, `@Builder` on a constructor or
// method, or `@Builder.Default`; accessor `lombok.config` renames are not read.
fn lombok_members(
    node: Node<'_>,
    src: &[u8],
    type_name: &str,
    bounds: &HashMap<String, String>,
    facts: &mut FileFacts,
) {
    // `import lombok.*;` is not kept in `facts.imports`, so look at the text.
    if !src.windows(6).any(|w| w == b"lombok") {
        return;
    }
    let Some(body) = node.child_by_field_name("body") else {
        return;
    };
    // (annotation name, full text) of a class or field.
    let annots = |n: Node<'_>| -> Vec<(String, String)> {
        named(n)
            .into_iter()
            .filter(|c| c.kind() == "modifiers")
            .flat_map(named)
            .filter(|a| matches!(a.kind(), "annotation" | "marker_annotation"))
            .map(|a| {
                let name = a
                    .child_by_field_name("name")
                    .map_or("", |x| node_text(x, src));
                let short = name.rsplit('.').next().unwrap_or(name).to_string();
                (short, node_text(a, src).to_string())
            })
            .collect()
    };
    let class_ann = annots(node);
    // `@Slf4j` and friends add `private static final Logger log`.
    if let Some((name, log_ty)) = class_ann.iter().find_map(|(a, _)| {
        let ty = match a.as_str() {
            "Slf4j" | "XSlf4j" | "Log4j" | "Log4j2" | "Log" | "JBossLog" => "Logger",
            "CommonsLog" => "Log",
            "Flogger" => "FluentLogger",
            _ => return None,
        };
        Some((a.clone(), ty))
    }) {
        let span = named(node)
            .into_iter()
            .filter(|c| c.kind() == "modifiers")
            .flat_map(named)
            .find(|a| {
                a.child_by_field_name("name")
                    .is_some_and(|n| node_text(n, src).ends_with(name.as_str()))
            })
            .map_or_else(|| node_span(node), node_span);
        let ty = TypeRef::from_raw(log_ty);
        if let Some(td) = facts.types.iter_mut().rev().find(|t| t.name == type_name)
            && !td.fields.iter().any(|f| f.name == "log")
        {
            td.fields.push(FieldDef {
                init: None,
                name: "log".to_string(),
                type_ref: Some(ty.clone()),
                span,
            });
            facts.symbols.push(SymbolDef {
                name: "log".to_string(),
                owner_type: Some(type_name.to_string()),
                trait_name: None,
                kind: SymbolKind::Variable,
                params: Vec::new(),
                return_type: Some(ty),
                signature: format!("private static final {log_ty} log // lombok"),
                span,
                locals: Vec::new(),
            });
        }
    }
    let has = |anns: &[(String, String)], n: &str| anns.iter().any(|(a, _)| a == n);
    // `@Getter(AccessLevel.NONE)` on a field switches the class-wide accessor off.
    let wanted = |class_wide: bool, field_ann: &[(String, String)], n: &str| {
        field_ann
            .iter()
            .find(|(a, _)| a == n)
            .map_or(class_wide, |(_, t)| !t.contains("NONE"))
    };
    // `@Accessors(chain = true)`: setters return the object so `a.setX(1).setY(2)` keeps its type.
    let chain = class_ann
        .iter()
        .any(|(a, t)| a == "Accessors" && t.replace(' ', "").contains("chain=true"));
    // `@Accessors(fluent = true)` names accessors `x()` / `x(v)`: not modelled, so none are made.
    let fluent = class_ann
        .iter()
        .any(|(a, t)| a == "Accessors" && t.replace(' ', "").contains("fluent=true"));
    let class_get = ["Data", "Value", "Getter"]
        .iter()
        .any(|n| has(&class_ann, n));
    let class_set = ["Data", "Setter"].iter().any(|n| has(&class_ann, n));
    let members = named(body);
    // Lombok skips a member the class already has: same name (any case) and parameter count.
    let declared = |kind: &str, name: &str, params: usize| {
        members.iter().any(|m| {
            m.kind() == kind
                && m.child_by_field_name("name")
                    .is_some_and(|n| node_text(n, src).eq_ignore_ascii_case(name))
                && (kind != "method_declaration"
                    || m.child_by_field_name("parameters")
                        .is_some_and(|p| named(p).len() == params))
        })
    };
    let cap = |s: &str| {
        let mut c = s.chars();
        c.next()
            .map(|f| f.to_uppercase().chain(c).collect::<String>())
            .unwrap_or_default()
    };
    let mut push =
        |name: String, params: Vec<ParamDef>, ret: &TypeRef, sig: String, span, owner: &str| {
            facts.symbols.push(SymbolDef {
                name,
                owner_type: Some(owner.to_string()),
                trait_name: None,
                kind: SymbolKind::Method,
                params,
                return_type: Some(ret.clone()),
                signature: format!("{sig} // lombok"),
                span,
                locals: Vec::new(),
            });
        };
    let mut builder_fields: Vec<(String, TypeRef, crate::ir::Span)> = Vec::new();
    for member in members.iter().filter(|m| m.kind() == "field_declaration") {
        let mods = named(*member)
            .into_iter()
            .find(|c| c.kind() == "modifiers")
            .map_or("", |m| node_text(m, src));
        let is_static = mods.split_whitespace().any(|w| w == "static");
        let is_final = mods.split_whitespace().any(|w| w == "final");
        if is_static {
            continue;
        }
        let field_ann = annots(*member);
        let mut fields = Vec::new();
        extract_fields(*member, src, bounds, &mut fields);
        for f in fields {
            let Some(ty) = f.type_ref.clone() else {
                continue;
            };
            let is_bool = ty.raw == "boolean";
            let bean = if is_bool
                && f.name
                    .strip_prefix("is")
                    .is_some_and(|r| r.starts_with(char::is_uppercase))
            {
                f.name[2..].to_string()
            } else {
                f.name.clone()
            };
            let getter = if is_bool && bean != f.name {
                f.name.clone()
            } else if is_bool {
                format!("is{}", cap(&f.name))
            } else {
                format!("get{}", cap(&f.name))
            };
            if wanted(class_get, &field_ann, "Getter")
                && !fluent
                && !declared("method_declaration", &getter, 0)
            {
                let sig = format!("{} {getter}()", ty.raw);
                push(getter, Vec::new(), &ty, sig, f.span, type_name);
            }
            let setter = format!("set{}", cap(&bean));
            if !is_final
                && wanted(class_set, &field_ann, "Setter")
                && !fluent
                && !declared("method_declaration", &setter, 1)
            {
                let p = ParamDef {
                    name: f.name.clone(),
                    type_ref: Some(ty.clone()),
                    is_variadic: false,
                    is_optional: false,
                };
                let sig = format!("void {setter}({} {})", ty.raw, f.name);
                push(
                    setter,
                    vec![p],
                    &TypeRef::from_raw(if chain { type_name } else { "void" }),
                    sig,
                    f.span,
                    type_name,
                );
            }
            builder_fields.push((f.name, ty, f.span));
        }
    }
    let builder = format!("{type_name}Builder");
    if has(&class_ann, "Builder")
        && !declared("class_declaration", &builder, 0)
        && !declared("method_declaration", "builder", 0)
    {
        // The `@Builder` line, not the class: a class-sized span would claim every line in it.
        let span = named(node)
            .into_iter()
            .filter(|c| c.kind() == "modifiers")
            .flat_map(named)
            .find(|a| {
                matches!(a.kind(), "annotation" | "marker_annotation")
                    && a.child_by_field_name("name")
                        .is_some_and(|n| node_text(n, src).ends_with("Builder"))
            })
            .map_or_else(|| node_span(node), node_span);
        let b_ty = TypeRef::from_raw(&builder);
        push(
            "builder".into(),
            Vec::new(),
            &b_ty,
            format!("static {builder} builder()"),
            span,
            type_name,
        );
        for (name, ty, fspan) in builder_fields {
            let p = ParamDef {
                name: name.clone(),
                type_ref: Some(ty.clone()),
                is_variadic: false,
                is_optional: false,
            };
            let sig = format!("{builder} {name}({} {name})", ty.raw);
            push(name, vec![p], &b_ty, sig, fspan, &builder);
        }
        let ret = TypeRef::from_raw(type_name);
        push(
            "build".into(),
            Vec::new(),
            &ret,
            format!("{type_name} build()"),
            span,
            &builder,
        );
    }
}

/// `class BaseService<T, ID>` and `extends BaseService<User, Long>`, so an inherited method's
/// `T` can be read as `User` (see `FileFacts::generics`).
fn record_generics(node: Node<'_>, src: &[u8], type_name: &str, facts: &mut FileFacts) {
    if let Some(tp) = node.child_by_field_name("type_parameters") {
        let names: Vec<String> = named(tp)
            .into_iter()
            .filter(|c| c.kind() == "type_parameter")
            .filter_map(|c| named(c).into_iter().next())
            .map(|n| node_text(n, src).to_string())
            .collect();
        if !names.is_empty() {
            facts.generics.params.push((type_name.to_string(), names));
        }
    }
    fn supers(n: Node<'_>, src: &[u8], out: &mut Vec<(String, Vec<String>)>) {
        match n.kind() {
            "generic_type" => {
                let base = named(n)
                    .into_iter()
                    .find(|c| matches!(c.kind(), "type_identifier" | "scoped_type_identifier"));
                let args = named(n)
                    .into_iter()
                    .find(|c| c.kind() == "type_arguments")
                    .map(|a| {
                        named(a)
                            .into_iter()
                            .map(|t| node_text(t, src).to_string())
                            .collect()
                    })
                    .unwrap_or_default();
                if let Some(b) = base {
                    out.push((normalize_type_name(node_text(b, src)), args));
                }
            }
            "type_identifier" | "scoped_type_identifier" => {
                out.push((normalize_type_name(node_text(n, src)), Vec::new()));
            }
            _ => named(n).into_iter().for_each(|c| supers(c, src, out)),
        }
    }
    let mut found = Vec::new();
    for c in named(node) {
        if matches!(
            c.kind(),
            "superclass" | "super_interfaces" | "extends_interfaces"
        ) {
            supers(c, src, &mut found);
        }
    }
    for (sup, args) in found {
        let entry = (type_name.to_string(), sup, args);
        if !facts.generics.supers.contains(&entry) {
            facts.generics.supers.push(entry);
        }
    }
}

fn extract_fields(
    node: Node<'_>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
    fields: &mut Vec<FieldDef>,
) {
    let type_ref = node
        .child_by_field_name("type")
        .map(|t| resolve_bounded_type_ref(node_text(t, src), type_bounds));
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "variable_declarator"
            && let Some(name_node) = child.child_by_field_name("name")
        {
            fields.push(FieldDef {
                init: None,
                name: node_text(name_node, src).to_string(),
                type_ref: type_ref.clone(),
                span: node_span(child),
            });
        }
    }
}

fn extract_params(
    params_node: Node<'_>,
    src: &[u8],
    type_bounds: &HashMap<String, String>,
) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = params_node.walk();
    for child in params_node.named_children(&mut cursor) {
        match child.kind() {
            "formal_parameter" => {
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
                    is_variadic: false,
                    is_optional: false,
                });
            }
            "spread_parameter" => {
                let mut type_ref = None;
                let mut name = String::new();
                let mut pcur = child.walk();
                for sub in child.named_children(&mut pcur) {
                    if sub.kind() == "variable_declarator" {
                        if let Some(n) = sub.child_by_field_name("name") {
                            name = node_text(n, src).to_string();
                        }
                    } else if type_ref.is_none() {
                        type_ref = Some(resolve_bounded_type_ref(node_text(sub, src), type_bounds));
                    }
                }
                out.push(ParamDef {
                    name,
                    type_ref,
                    is_variadic: true,
                    is_optional: false,
                });
            }
            _ => {}
        }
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
    let type_str = node
        .child_by_field_name("type")
        .map(|t| node_text(t, src).trim())
        .unwrap_or("");
    let scope_span = find_enclosing_scope(node);
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "variable_declarator" {
            continue;
        }
        let Some(name_node) = child.child_by_field_name("name") else {
            continue;
        };
        let name = node_text(name_node, src).to_string();
        let source = if !type_str.is_empty() && type_str != "var" {
            TypeSource::Explicit(resolve_bounded_type_ref(type_str, type_bounds))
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
    }
}

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_parens(node);
    match node.kind() {
        "object_creation_expression" => node
            .child_by_field_name("type")
            .map(|t| TypeSource::Constructed(node_text(t, src).trim().to_string())),
        "method_invocation" => {
            match typed_factory(node, src) {
                Some(Factory::Class(t)) => {
                    return Some(TypeSource::Explicit(TypeRef::from_raw(&t)));
                }
                Some(Factory::Wrap(inner)) => return infer_expr_source(inner, src),
                None => {}
            }
            let method = node_text(node.child_by_field_name("name")?, src).to_string();
            let receiver = node
                .child_by_field_name("object")
                .and_then(|o| parse_receiver(o, src));
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            Some(TypeSource::CallReturn {
                receiver,
                method,
                arg_count,
            })
        }
        "field_access" => {
            let obj = node.child_by_field_name("object")?;
            let field = node.child_by_field_name("field")?;
            Some(TypeSource::FieldAccess {
                receiver: parse_receiver(obj, src)?,
                field: node_text(field, src).to_string(),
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
    let node = unwrap_parens(node);
    match node.kind() {
        "this" => Some(ReceiverExpr::This),
        "cast_expression" => node
            .child_by_field_name("type")
            .map(|t| ReceiverExpr::Cast(normalize_type_name(node_text(t, src)))),
        // `arr[0].save()`: arrays unwrap to their element type.
        "array_access" => parse_receiver(node.child_by_field_name("array")?, src),
        "identifier" => Some(ReceiverExpr::Ident(node_text(node, src).to_string())),
        "object_creation_expression" => node
            .child_by_field_name("type")
            .map(|t| ReceiverExpr::Constructed(normalize_type_name(node_text(t, src)))),
        "field_access" => {
            let mut chain = Vec::new();
            collect_field_chain(node, src, &mut chain);
            if chain.is_empty() {
                None
            } else {
                Some(ReceiverExpr::FieldChain(chain))
            }
        }
        "method_invocation" => {
            match typed_factory(node, src) {
                Some(Factory::Class(t)) => return Some(ReceiverExpr::Cast(t)),
                Some(Factory::Wrap(inner)) => return parse_receiver(inner, src),
                None => {}
            }
            let method = node_text(node.child_by_field_name("name")?, src).to_string();
            let receiver = node
                .child_by_field_name("object")
                .and_then(|o| parse_receiver(o, src))
                .map(Box::new);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            Some(ReceiverExpr::CallChain {
                receiver,
                method,
                arg_count,
            })
        }
        _ => None,
    }
}

enum Factory<'a> {
    /// `mock(Storage.class)`, `ctx.getBean(Storage.class)`: an instance of the class literal.
    Class(String),
    /// `Optional.ofNullable(s)`, `List.of(s)`: a container of `s`, which this resolver treats
    /// as `s` itself (containers unwrap to their element).
    Wrap(Node<'a>),
}

fn typed_factory<'a>(node: Node<'a>, src: &[u8]) -> Option<Factory<'a>> {
    let method = node_text(node.child_by_field_name("name")?, src);
    let first = named(node.child_by_field_name("arguments")?)
        .into_iter()
        .next()?;
    // `Class<T>` argument that fixes the result type: `mapper.readValue(json, User.class)`,
    // `rest.getForObject(url, User.class)`, `client.fetch(User.class, name)`.
    let args = named(node.child_by_field_name("arguments")?);
    let literal = if matches!(
        method,
        "readValue"
            | "convertValue"
            | "treeToValue"
            | "getForObject"
            | "postForObject"
            | "patchForObject"
            | "jsonToObject"
    ) {
        args.iter().find(|a| a.kind() == "class_literal")
    } else if matches!(
        method,
        "mock" | "spy" | "getBean" | "getInstance" | "cast" | "getRequiredBean" | "getBeansOfType"
    ) || (matches!(method, "fetch" | "get" | "list" | "listAll") && args.len() >= 2)
    {
        args.first().filter(|a| a.kind() == "class_literal")
    } else {
        None
    };
    if let Some(lit) = literal {
        let ty = lit.named_child(0)?;
        return Some(Factory::Class(normalize_type_name(node_text(ty, src))));
    }
    let object_node = node.child_by_field_name("object");
    // Mockito: `verify(m).run()`, `verify(m, times(2)).run()`, `spy(real).run()`; a user-defined
    // `Jwt.verify(token)` is not one, hence the qualifier check.
    let mockito = match object_node {
        Some(o) => matches!(node_text(o, src), "Mockito" | "BDDMockito"),
        // A bare `verify(x)` is Mockito's only when the file mentions it.
        None => src.windows(7).any(|w| w == b"mockito"),
    };
    if mockito && matches!(method, "verify" | "spy") && first.kind() != "class_literal" {
        return Some(Factory::Wrap(first));
    }
    // `doReturn(v).when(m).run()`, `doNothing().when(m).run()`: the stubbing call hands back `m`.
    if method == "when"
        && object_node.is_some_and(|o| {
            o.kind() == "method_invocation"
                && o.child_by_field_name("name")
                    .is_some_and(|n| node_text(n, src).starts_with("do"))
        })
    {
        return Some(Factory::Wrap(first));
    }
    let object = node_text(object_node?, src);
    let wraps = matches!(
        object,
        "Optional"
            | "Stream"
            | "List"
            | "Set"
            | "Arrays"
            | "Collections"
            | "Mono"
            | "Flux"
            | "CompletableFuture"
    ) && matches!(
        method,
        "of" | "ofNullable"
            | "asList"
            | "singletonList"
            | "singleton"
            | "just"
            | "justOrEmpty"
            | "completedFuture"
    );
    wraps.then_some(Factory::Wrap(first))
}

/// `helper(1)` brought in by `import static app.Util.helper;` is a static call on `Util`.
fn static_import_owner(callee: &str, facts: &FileFacts) -> Option<String> {
    let import = facts.imports.iter().find(|i| i.local_name == callee)?;
    let mut segs = import.module_path.rsplit('.');
    segs.next();
    segs.next()
        .filter(|owner| owner.starts_with(|c: char| c.is_uppercase()))
        .map(str::to_string)
}

/// Untyped lambda parameters: `s -> ...`, `(a, b) -> ...`.
fn lambda_param_names(lambda: Node<'_>, src: &[u8]) -> Vec<String> {
    match lambda.child_by_field_name("parameters") {
        Some(p) if p.kind() == "identifier" => vec![node_text(p, src).to_string()],
        Some(p) if p.kind() == "inferred_parameters" => named(p)
            .into_iter()
            .map(|n| node_text(n, src).to_string())
            .collect(),
        _ => Vec::new(),
    }
}

fn collect_field_chain(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let node = unwrap_parens(node);
    match node.kind() {
        "this" => out.push("this".to_string()),
        "identifier" => out.push(node_text(node, src).to_string()),
        "field_access" => {
            if let Some(obj) = node.child_by_field_name("object") {
                collect_field_chain(obj, src, out);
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
            "class_literal" => ArgExpr::Constructed("Class".to_string()),
            "object_creation_expression" => arg
                .child_by_field_name("type")
                .map(|t| ArgExpr::Constructed(normalize_type_name(node_text(t, src))))
                .unwrap_or(ArgExpr::Unknown),
            "method_invocation" => {
                if let Some(name_node) = arg.child_by_field_name("name") {
                    ArgExpr::Call {
                        receiver: arg
                            .child_by_field_name("object")
                            .and_then(|o| parse_receiver(o, src))
                            .map(Box::new),
                        method: node_text(name_node, src).to_string(),
                        arg_count: named_child_count(arg.child_by_field_name("arguments")),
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

fn parse_literal(node: Node<'_>) -> Option<PrimitiveType> {
    match node.kind() {
        "decimal_integer_literal"
        | "hex_integer_literal"
        | "octal_integer_literal"
        | "binary_integer_literal" => Some(PrimitiveType::Int),
        "decimal_floating_point_literal" | "hex_floating_point_literal" => {
            Some(PrimitiveType::Float)
        }
        "string_literal" | "text_block" => Some(PrimitiveType::String),
        "true" | "false" => Some(PrimitiveType::Bool),
        "character_literal" => Some(PrimitiveType::Char),
        "null_literal" => Some(PrimitiveType::Null),
        _ => None,
    }
}
