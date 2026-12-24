use std::path::Path;
use std::sync::Arc;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, Decl, FieldDef, FileFacts, Import, LangId, LocalBinding, MOD_FIXTURE,
    ParamDef, PrimitiveType, ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef,
    TypeSource, UNION, normalize_type_name, split_top_level,
};
use crate::lang::{
    LanguageLayer, compact_signature, find_enclosing_scope, memo_receiver, named,
    named_child_count, node_span, node_text, reassign, receiver_link, top_level_scope,
    unwrap_parens,
};
use crate::text::is_ident;

pub struct PythonLayer;

impl LanguageLayer for PythonLayer {
    fn id(&self) -> LangId {
        LangId::Python
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["py", "pyi"]
    }

    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_python::LANGUAGE.into())
    }

    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::Python);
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
        // `import storage` / `import a.b` binds the first name; `import a.b as ab` binds `ab`.
        "import_statement" => {
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                let (path, local) = match child.kind() {
                    "aliased_import" => (
                        child.child_by_field_name("name"),
                        child.child_by_field_name("alias"),
                    ),
                    "dotted_name" => (Some(child), child.named_child(0)),
                    _ => continue,
                };
                if let (Some(path), Some(local)) = (path, local) {
                    let full = node_text(path, src).to_string();
                    facts.imports.push(Import {
                        local_name: node_text(local, src).to_string(),
                        original_name: full.clone(),
                        module_path: full,
                    });
                }
            }
            return;
        }
        "import_from_statement" => {
            let module = node
                .child_by_field_name("module_name")
                .map(|m| node_text(m, src).to_string())
                .unwrap_or_default();
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                if child.kind() == "aliased_import" {
                    let orig = child
                        .child_by_field_name("name")
                        .map(|n| normalize_type_name(node_text(n, src)))
                        .unwrap_or_default();
                    let alias = child
                        .child_by_field_name("alias")
                        .map(|a| node_text(a, src).to_string())
                        .unwrap_or_else(|| orig.clone());
                    if !orig.is_empty() {
                        facts.imports.push(Import {
                            local_name: alias,
                            original_name: orig,
                            module_path: module.clone(),
                        });
                    }
                } else if child.kind() == "wildcard_import" {
                    facts.imports.push(Import {
                        local_name: "*".to_string(),
                        original_name: "*".to_string(),
                        module_path: module.clone(),
                    });
                } else if child.kind() == "dotted_name"
                    && node.child_by_field_name("module_name").map(|m| m.id()) != Some(child.id())
                {
                    let orig = normalize_type_name(node_text(child, src));
                    if !orig.is_empty() {
                        facts.imports.push(Import {
                            local_name: orig.clone(),
                            original_name: orig,
                            module_path: module.clone(),
                        });
                    }
                }
            }
            return;
        }
        "class_definition" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let type_name = node_text(name_node, src).to_string();
            let mut supertypes = Vec::new();
            if let Some(sups) = node.child_by_field_name("superclasses") {
                let mut sc = sups.walk();
                for child in sups.named_children(&mut sc) {
                    let norm = normalize_type_name(node_text(child, src));
                    if !norm.is_empty() && !supertypes.contains(&norm) {
                        supertypes.push(norm);
                    }
                }
            }
            let type_idx = facts.types.len();
            facts.types.push(TypeDef {
                name: type_name.clone(),
                kind: TypeKind::Class,
                supertypes,
                fields: Vec::new(),
                span: node_span(node),
                schema: None,
            });
            if let Some(body) = node.child_by_field_name("body") {
                let prev_syms = facts.symbols.len();
                let mut bcur = body.walk();
                for child in body.named_children(&mut bcur) {
                    walk(child, src, Some(&type_name), None, facts);
                }
                // Class-level attributes (`repo: Repo`, `MAX = 3`) -> fields.
                let mut fcur = body.walk();
                for child in body.named_children(&mut fcur) {
                    if child.kind() == "expression_statement"
                        && let Some(assign) = child.named_child(0)
                        && assign.kind() == "assignment"
                        && let Some(left) = assign.child_by_field_name("left")
                        && left.kind() == "identifier"
                    {
                        // `MAX = 3` is a class attribute too, just untyped.
                        facts.types[type_idx].fields.push(FieldDef {
                            init: None,
                            name: node_text(left, src).to_string(),
                            type_ref: assign
                                .child_by_field_name("type")
                                .map(|ty| type_ref(node_text(ty, src))),
                            span: node_span(assign),
                        });
                    }
                    // A property is read like an attribute, so it types one too.
                    if let Some(def) = child.child_by_field_name("definition")
                        && let Some(name) = def.child_by_field_name("name")
                        && property_accessor(def, src) == Some(true)
                    {
                        facts.types[type_idx].fields.push(FieldDef {
                            init: None,
                            name: node_text(name, src).to_string(),
                            type_ref: def
                                .child_by_field_name("return_type")
                                .map(|t| type_ref(node_text(t, src))),
                            span: node_span(def),
                        });
                    }
                }
                let _ = prev_syms;
            }
            return;
        }
        "function_definition" => {
            let Some(name_node) = node.child_by_field_name("name") else {
                return;
            };
            let name = node_text(name_node, src).to_string();
            // shortcut: `@fixture(name="x")` is known by its function's name only.
            let fixture = decorator_names(node, src).contains(&"fixture");
            let is_test = name.starts_with("test");
            let kind = if cur_type.is_some()
                && cur_sym.is_none()
                && property_accessor(node, src).is_some()
            {
                SymbolKind::Variable
            } else if cur_type.is_some() {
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
                .map(|t| type_ref(node_text(t, src)));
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
                decl: Decl {
                    modifiers: if fixture { MOD_FIXTURE } else { 0 },
                    ..Decl::default()
                },
            });
            if (fixture || is_test) && cur_sym.is_none() {
                let params = node.child_by_field_name("parameters");
                let given = parametrized(node, src);
                for p in params.map(named).unwrap_or_default() {
                    let id = match p.kind() {
                        "identifier" => Some(p),
                        "typed_parameter" => p.named_child(0),
                        _ => None,
                    };
                    if let Some(id) = id
                        .filter(|n| n.kind() == "identifier")
                        .filter(|n| !given.contains(&node_text(*n, src)))
                    {
                        push_fixture_use(id, src, cur_type, Some(sym_idx), facts);
                    }
                }
            }
            if let Some(b) = body {
                walk(b, src, cur_type, Some(sym_idx), facts);
            }
            return;
        }
        "assignment" => {
            extract_assignment(node, src, cur_type, cur_sym, facts);
        }
        // `except Err as e:` types `e` (the grammar nests it as an `as_pattern`); a tuple of
        // classes stays untyped.
        "except_clause" => {
            let value = node.child_by_field_name("value");
            let (ty, alias) = match value {
                Some(v) if v.kind() == "as_pattern" => {
                    (v.named_child(0), v.child_by_field_name("alias"))
                }
                v => (v, node.child_by_field_name("alias")),
            };
            if let (Some(ty), Some(alias)) = (
                ty.filter(|t| matches!(t.kind(), "identifier" | "attribute")),
                alias,
            ) {
                push_local(
                    facts,
                    cur_sym,
                    LocalBinding {
                        name: node_text(alias, src).to_string(),
                        decl_byte: node.start_byte(),
                        scope_span: node_span(node),
                        source: TypeSource::Explicit(type_ref(node_text(ty, src))),
                    },
                );
            }
        }
        // `for o in orders:` binds `o` to the elements of `orders`.
        "for_statement" => {
            if let Some(left) = node.child_by_field_name("left")
                && left.kind() != "identifier"
            {
                let mut names = Vec::new();
                opaque_targets(left, src, &mut names);
                for name in names {
                    push_local(
                        facts,
                        cur_sym,
                        LocalBinding {
                            name,
                            decl_byte: node.start_byte(),
                            scope_span: node_span(node),
                            source: TypeSource::Opaque,
                        },
                    );
                }
            }
            // Bound even when the iterable is not followed: the loop variable still shadows an
            // outer `r`.
            if let Some(left) = node
                .child_by_field_name("left")
                .filter(|l| l.kind() == "identifier")
            {
                let right = node
                    .child_by_field_name("right")
                    .and_then(|r| parse_receiver(r, src));
                push_local(
                    facts,
                    cur_sym,
                    LocalBinding {
                        name: node_text(left, src).to_string(),
                        decl_byte: node.start_byte(),
                        scope_span: node_span(node),
                        source: right.map_or(TypeSource::Opaque, TypeSource::ElementOf),
                    },
                );
            }
        }
        // `(o := load())` binds `o` with an unknown type.
        "named_expression" => {
            if let Some(name) = node
                .child_by_field_name("name")
                .filter(|n| n.kind() == "identifier")
            {
                push_local(
                    facts,
                    cur_sym,
                    LocalBinding {
                        name: node_text(name, src).to_string(),
                        decl_byte: node.start_byte(),
                        scope_span: if cur_sym.is_none() {
                            top_level_scope(node)
                        } else {
                            find_enclosing_scope(node)
                        },
                        source: TypeSource::Opaque,
                    },
                );
            }
        }
        // `[o.ship() for k, o in d.items()]`: tuple targets bind names of unknown type.
        "for_in_clause"
            if node
                .child_by_field_name("left")
                .is_some_and(|l| l.kind() != "identifier") =>
        {
            let mut names = Vec::new();
            if let Some(left) = node.child_by_field_name("left") {
                opaque_targets(left, src, &mut names);
            }
            for name in names {
                push_local(
                    facts,
                    cur_sym,
                    LocalBinding {
                        name,
                        decl_byte: node.parent().map_or(node.start_byte(), |p| p.start_byte()),
                        scope_span: node.parent().map_or_else(|| node_span(node), node_span),
                        source: TypeSource::Opaque,
                    },
                );
            }
        }
        // `[o.ship() for o in orders]`: the comprehension variable is an element too.
        "for_in_clause" => {
            if let (Some(left), Some(right)) = (
                node.child_by_field_name("left")
                    .filter(|l| l.kind() == "identifier"),
                node.child_by_field_name("right")
                    .and_then(|r| parse_receiver(r, src)),
            ) {
                push_local(
                    facts,
                    cur_sym,
                    LocalBinding {
                        name: node_text(left, src).to_string(),
                        // The element expression precedes the clause: bind from the `[`.
                        decl_byte: node.parent().map_or(node.start_byte(), |p| p.start_byte()),
                        scope_span: node.parent().map_or_else(|| node_span(node), node_span),
                        source: TypeSource::ElementOf(right),
                    },
                );
            }
        }
        // `with Order() as o:` (assuming `__enter__` returns the object itself).
        "as_pattern" if node.parent().is_some_and(|p| p.kind() == "with_item") => {
            if let (Some(val), Some(alias)) =
                (node.named_child(0), node.child_by_field_name("alias"))
                && let Some(source) = infer_expr_source(val, src)
            {
                push_local(
                    facts,
                    cur_sym,
                    LocalBinding {
                        name: node_text(alias, src).to_string(),
                        decl_byte: node.start_byte(),
                        scope_span: if cur_sym.is_none() {
                            top_level_scope(node)
                        } else {
                            find_enclosing_scope(node)
                        },
                        source,
                    },
                );
            }
        }
        // `lambda o: ..` and tuple loop targets bind names of unknown type.
        "lambda" => {
            if let Some(params) = node.child_by_field_name("parameters") {
                let mut names = Vec::new();
                for p in named(params) {
                    opaque_targets(p, src, &mut names);
                }
                for name in names {
                    push_local(
                        facts,
                        cur_sym,
                        LocalBinding {
                            name,
                            decl_byte: node.start_byte(),
                            scope_span: node_span(node),
                            source: TypeSource::Opaque,
                        },
                    );
                }
            }
        }
        "call" => {
            extract_call(node, src, cur_type, cur_sym, facts);
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk(child, src, cur_type, cur_sym, facts);
    }
}

/// What the keyword at `at..end` sets a field of: `C(asn=1)`, `case C(asn=n)`, `replace(o, asn=1)`,
/// `o._replace(asn=1)`. `None` for a keyword of any other call.
pub fn keyword_owner(root: Node<'_>, src: &[u8], at: usize, end: usize) -> Option<ReceiverExpr> {
    let name = root.descendant_for_byte_range(at, end)?;
    let keyword = name.parent()?;
    if keyword.named_child(0) != Some(name) {
        return None;
    }
    if keyword.kind() == "keyword_pattern" {
        let mut pattern = keyword.parent()?;
        if pattern.kind() == "case_pattern" {
            pattern = pattern.parent()?;
        }
        let class = pattern
            .named_child(0)
            .filter(|c| c.kind() == "dotted_name")?;
        return Some(ReceiverExpr::Constructed(node_text(class, src).to_string()));
    }
    if keyword.kind() != "keyword_argument" {
        return None;
    }
    let args = keyword.parent()?;
    let func = args.parent()?.child_by_field_name("function")?;
    if let Some(class) = constructed_class(func, src) {
        return Some(ReceiverExpr::Constructed(class));
    }
    let callee = func.child_by_field_name("attribute").unwrap_or(func);
    match node_text(callee, src) {
        "cls" => Some(ReceiverExpr::This),
        "replace" => {
            let copied = args
                .named_child(0)
                .filter(|a| a.kind() != "keyword_argument")?;
            parse_receiver(copied, src)
        }
        "_replace" => parse_receiver(func.child_by_field_name("object")?, src),
        _ => None,
    }
}

/// Whether a decorated `def` is read or written without a call: `Some(true)` for the getter
/// (`@property`, `@functools.cached_property`), `Some(false)` for `@x.setter` / `@x.deleter`.
fn property_accessor(def: Node<'_>, src: &[u8]) -> Option<bool> {
    decorator_names(def, src).into_iter().find_map(|n| match n {
        "property" | "cached_property" | "abstractproperty" => Some(true),
        "setter" | "deleter" => Some(false),
        _ => None,
    })
}

/// The last name of each decorator on a `def` (`fixture` of `@pytest.fixture(scope="module")`).
fn decorator_names<'s>(def: Node<'_>, src: &'s [u8]) -> Vec<&'s str> {
    let decorated = def.parent().filter(|p| p.kind() == "decorated_definition");
    (decorated.map(named).unwrap_or_default().into_iter())
        .filter(|d| d.kind() == "decorator")
        .filter_map(|d| {
            let name = d.named_child(0)?;
            let name = match name.kind() {
                "call" => name.child_by_field_name("function")?,
                _ => name,
            };
            node_text(name, src).rsplit('.').next()
        })
        .collect()
}

/// The parameters `@pytest.mark.parametrize("a, b", ..)` gives values, which are no fixtures
/// unless it says `indirect`.
fn parametrized<'s>(def: Node<'_>, src: &'s [u8]) -> Vec<&'s str> {
    let decorated = def.parent().filter(|p| p.kind() == "decorated_definition");
    (decorated.map(named).unwrap_or_default().into_iter())
        .filter(|d| d.kind() == "decorator")
        .filter_map(|d| d.named_child(0)?.child_by_field_name("arguments"))
        .filter(|a| {
            let call = a.parent().and_then(|c| c.child_by_field_name("function"));
            call.is_some_and(|f| node_text(f, src).ends_with("parametrize"))
                && !node_text(*a, src).contains("indirect")
        })
        .filter_map(|a| a.named_child(0))
        .flat_map(|names| node_text(names, src).split(|c: char| !is_ident(c)))
        .filter(|n| !n.is_empty())
        .collect()
}

/// A pytest fixture asked for by name: a test's parameter, `usefixtures("x")`.
fn push_fixture_use(
    name: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    facts.method_refs.push(CallSite {
        type_args: Vec::new(),
        ref_args: 0,
        callee_name: node_text(name, src).to_string(),
        receiver: Some(ReceiverExpr::Implicit),
        args: Vec::new(),
        enclosing_symbol: cur_sym,
        enclosing_type: cur_type.map(str::to_string),
        line: name.start_position().row + 1,
        byte_offset: name.start_byte(),
    });
}

/// The alternatives of `A | B`, `Union[A, B]`, `Optional[A]`, without `None`.
pub fn union_members(raw: &str) -> Vec<&str> {
    let raw = raw.trim().trim_matches(['"', '\'']);
    let typing = raw.split_once('[').and_then(|(head, rest)| {
        let head = head.trim().rsplit('.').next()?;
        matches!(head, "Union" | "Optional").then(|| rest.strip_suffix(']'))?
    });
    let parts = match typing {
        Some(inner) => split_top_level(inner, ','),
        None => split_top_level(raw, '|'),
    };
    if typing.is_none() && parts.len() == 1 {
        return Vec::from_iter((!matches!(raw, "None" | "")).then_some(raw));
    }
    parts.into_iter().flat_map(union_members).collect()
}

/// A written annotation. A union of several classes has all of them in `base` (`A | B`): no one
/// of them is the type, and the resolver asks each ([`crate::ir::UNION`]).
pub fn type_ref(raw: &str) -> TypeRef {
    const BUILTINS: [&str; 14] = [
        "str",
        "int",
        "float",
        "bool",
        "bytes",
        "list",
        "dict",
        "set",
        "tuple",
        "frozenset",
        "object",
        "Any",
        "type",
        "Literal",
    ];
    let whole = TypeRef::from_raw(raw);
    let refs: Vec<TypeRef> = union_members(raw)
        .into_iter()
        .map(TypeRef::from_raw)
        .collect();
    let mut classes: Vec<&TypeRef> = Vec::new();
    for t in &refs {
        if !BUILTINS.contains(&t.base.as_str())
            && !classes
                .iter()
                .any(|c| c.effective_type() == t.effective_type())
        {
            classes.push(t);
        }
    }
    let (base, unwrapped) = match classes[..] {
        // `list[A | B]`: its element is the union.
        [] if refs.len() == 1 && whole.unwrapped.is_some() => {
            let inner = raw
                .split_once('[')
                .and_then(|(_, r)| r.trim_end().strip_suffix(']'));
            let of = inner.map(type_ref).filter(|t| t.base.contains(UNION));
            (whole.base, of.map(|t| t.base).or(whole.unwrapped))
        }
        [] => (whole.base, whole.unwrapped),
        [one] if refs.len() > 1 || whole.base == "Union" => {
            (one.base.clone(), one.unwrapped.clone())
        }
        [_] => (whole.base, whole.unwrapped),
        _ => {
            let names: Vec<&str> = classes.iter().map(|t| t.effective_type()).collect();
            (names.join(UNION), None)
        }
    };
    TypeRef {
        raw: whole.raw,
        base,
        unwrapped,
    }
}

fn extract_params(params: Node<'_>, src: &[u8]) -> Vec<ParamDef> {
    let mut out = Vec::new();
    let mut cursor = params.walk();
    for child in params.named_children(&mut cursor) {
        match child.kind() {
            "identifier" => {
                let name = node_text(child, src);
                if name != "self" && name != "cls" {
                    out.push(ParamDef {
                        mode: "",
                        name: name.to_string(),
                        type_ref: None,
                        is_variadic: false,
                        is_optional: false,
                    });
                }
            }
            // `o=None`, `*o`, `**o`: bound names even though their type is not recorded.
            "default_parameter" | "list_splat_pattern" | "dictionary_splat_pattern" => {
                let id = child
                    .child_by_field_name("name")
                    .or_else(|| child.named_child(0))
                    .filter(|n| n.kind() == "identifier");
                if let Some(id) = id {
                    let name = node_text(id, src);
                    if name != "self" && name != "cls" {
                        out.push(ParamDef {
                            mode: "",
                            name: name.to_string(),
                            type_ref: None,
                            is_variadic: child.kind() != "default_parameter",
                            is_optional: child.kind() == "default_parameter",
                        });
                    }
                }
            }
            "typed_parameter" | "typed_default_parameter" => {
                let mut name = String::new();
                let mut pcur = child.walk();
                for sub in child.named_children(&mut pcur) {
                    if sub.kind() == "identifier" {
                        name = node_text(sub, src).to_string();
                        break;
                    }
                }
                if name.is_empty()
                    && let Some(n) = child.child_by_field_name("name")
                {
                    name = node_text(n, src).to_string();
                }
                // `*args: X` / `**kw: X`: the name sits in a splat pattern.
                if name.is_empty()
                    && let Some(id) = named(child)
                        .into_iter()
                        .find(|c| {
                            matches!(c.kind(), "list_splat_pattern" | "dictionary_splat_pattern")
                        })
                        .and_then(|c| c.named_child(0))
                {
                    name = node_text(id, src).to_string();
                }
                if name == "self" || name == "cls" || name.is_empty() {
                    continue;
                }
                let type_ref = child
                    .child_by_field_name("type")
                    .map(|t| type_ref(node_text(t, src)));
                out.push(ParamDef {
                    mode: "",
                    name,
                    type_ref,
                    is_variadic: false,
                    is_optional: false,
                });
            }
            _ => {}
        }
    }
    out
}

fn extract_assignment(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let Some(left) = node.child_by_field_name("left") else {
        return;
    };
    let right = node.child_by_field_name("right");
    let ty_ann = node.child_by_field_name("type");

    // `self.repo = repo` or `self.repo: Repo = ...` -> FieldDef on enclosing class.
    if left.kind() == "attribute"
        && let Some(owner) = cur_type
        && let Some(obj) = left.child_by_field_name("object")
        && node_text(obj, src) == "self"
        && let Some(attr) = left.child_by_field_name("attribute")
    {
        let fname = node_text(attr, src).to_string();
        let mut field_ty = ty_ann.map(|t| type_ref(node_text(t, src)));
        if field_ty.is_none()
            && let Some(r) = right
            && let Some(sym_idx) = cur_sym
            && r.kind() == "identifier"
        {
            let rname = node_text(r, src);
            if let Some(p) = facts.symbols[sym_idx]
                .params
                .iter()
                .find(|p| p.name == rname)
            {
                field_ty = p.type_ref.clone();
            }
        }
        // `self.cache = Storage()`: the constructed class.
        if field_ty.is_none()
            && let Some(TypeSource::Constructed(t)) = right.and_then(|r| infer_expr_source(r, src))
        {
            field_ty = Some(TypeRef::from_raw(&t));
        }
        if let Some(td) = facts.types.iter_mut().rfind(|t| t.name == owner)
            && !td.fields.iter().any(|f| f.name == fname)
        {
            td.fields.push(FieldDef {
                init: None,
                name: fname,
                type_ref: field_ty,
                span: node_span(node),
            });
        }
        return;
    }

    if left.kind() != "identifier" {
        // `a, o = load()`: the names are bound with a type we do not know.
        let mut names = Vec::new();
        opaque_targets(left, src, &mut names);
        for name in names {
            push_local_outside_class(
                facts,
                cur_type,
                cur_sym,
                LocalBinding {
                    name,
                    decl_byte: node.start_byte(),
                    scope_span: if cur_sym.is_none() {
                        top_level_scope(node)
                    } else {
                        find_enclosing_scope(node)
                    },
                    source: TypeSource::Opaque,
                },
            );
        }
        return;
    }
    let name = node_text(left, src).to_string();
    // In a function every assignment (re)binds the one local: `x = B()` under an `if` may or may
    // not have replaced what `x` held.
    if let (Some(sym_idx), None, Some(val)) = (cur_sym, ty_ann, right) {
        let source = infer_expr_source(val, src).unwrap_or(TypeSource::Opaque);
        reassign(facts, sym_idx, node, &name, source);
        return;
    }
    let source = if let Some(t) = ty_ann {
        TypeSource::Explicit(type_ref(node_text(t, src)))
    } else if let Some(val) = right {
        match infer_expr_source(val, src) {
            Some(s) => s,
            None => return,
        }
    } else {
        return;
    };
    push_local_outside_class(
        facts,
        cur_type,
        cur_sym,
        LocalBinding {
            name,
            decl_byte: node.start_byte(),
            scope_span: if cur_sym.is_none() {
                top_level_scope(node)
            } else {
                find_enclosing_scope(node)
            },
            source,
        },
    );
}

/// Module-level code has no symbol: its locals go to `top_locals`.
fn push_local(facts: &mut FileFacts, cur_sym: Option<usize>, binding: LocalBinding) {
    match cur_sym {
        Some(i) => facts.symbols[i].locals.push(binding),
        None => facts.top_locals.push(binding),
    }
}

/// Like `push_local`, but class-body names (`class A: o = Order()`) are attributes, which no
/// method sees by bare name: they are not module-level variables.
fn push_local_outside_class(
    facts: &mut FileFacts,
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    binding: LocalBinding,
) {
    if cur_sym.is_some() || cur_type.is_none() {
        push_local(facts, cur_sym, binding);
    }
}

/// Identifiers bound by a tuple/list target (`a, o = load()`): names of unknown type.
fn opaque_targets(left: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    match left.kind() {
        "identifier" => out.push(node_text(left, src).to_string()),
        "pattern_list" | "tuple_pattern" | "list_pattern" | "list_splat_pattern" => {
            for c in named(left) {
                opaque_targets(c, src, out);
            }
        }
        _ => {}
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
        "attribute" => {
            let Some(attr) = func.child_by_field_name("attribute") else {
                return;
            };
            let recv = func
                .child_by_field_name("object")
                .and_then(|o| parse_receiver(o, src));
            (
                node_text(attr, src).to_string(),
                recv,
                attr.start_position().row + 1,
            )
        }
        "identifier" => (
            node_text(func, src).to_string(),
            None,
            func.start_position().row + 1,
        ),
        _ => return,
    };
    if matches!(callee_name.as_str(), "usefixtures" | "getfixturevalue") {
        let args = node.child_by_field_name("arguments");
        for arg in args.map(named).unwrap_or_default() {
            let text = named(arg)
                .into_iter()
                .find(|c| c.kind() == "string_content");
            if let Some(text) = text.filter(|_| arg.kind() == "string") {
                push_fixture_use(text, src, cur_type, cur_sym, facts);
            }
        }
    }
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

/// The class a call constructs, as written: `Store()`, or `shipping.Store()` with the module
/// qualifier kept so the resolver can tell same-named classes apart.
fn constructed_class(func: Node<'_>, src: &[u8]) -> Option<String> {
    let upper = |n: Node<'_>| {
        node_text(n, src)
            .chars()
            .next()
            .is_some_and(char::is_uppercase)
    };
    let dotted = |mut n: Node<'_>| loop {
        match n.kind() {
            "identifier" => return node_text(n, src) != "self",
            "attribute" => match n.child_by_field_name("object") {
                Some(o) => n = o,
                None => return false,
            },
            _ => return false,
        }
    };
    match func.kind() {
        "identifier" if upper(func) => Some(node_text(func, src).to_string()),
        "attribute"
            if func.child_by_field_name("attribute").is_some_and(upper)
                && func.child_by_field_name("object").is_some_and(dotted) =>
        {
            Some(node_text(func, src).to_string())
        }
        _ => None,
    }
}

fn infer_expr_source(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let node = unwrap_await(node);
    match node.kind() {
        "call" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            if let Some(t) = constructed_class(func, src) {
                return Some(TypeSource::Constructed(t));
            }
            match func.kind() {
                "attribute" => Some(TypeSource::CallReturn {
                    receiver: func
                        .child_by_field_name("object")
                        .and_then(|o| parse_receiver(o, src)),
                    method: node_text(func.child_by_field_name("attribute")?, src).to_string(),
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
        "attribute" => Some(TypeSource::FieldAccess {
            receiver: parse_receiver(node.child_by_field_name("object")?, src)?,
            field: node_text(node.child_by_field_name("attribute")?, src).to_string(),
        }),
        "identifier" => Some(TypeSource::Alias(node_text(node, src).to_string())),
        // `A() if c else B()`: either value.
        "conditional_expression" => {
            let branch = |i: u32| {
                node.named_child(i)
                    .and_then(|n| infer_expr_source(n, src))
                    .unwrap_or(TypeSource::Opaque)
            };
            Some(TypeSource::either(branch(0), branch(2)))
        }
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
    let node = unwrap_await(node);
    match node.kind() {
        // `for r in [Other()]`: a literal list, read as its first element.
        "list" | "set" => parse_receiver(node.named_child(0)?, src),
        "identifier" => {
            let txt = node_text(node, src);
            if txt == "self" {
                Some(ReceiverExpr::This)
            } else {
                Some(ReceiverExpr::Ident(txt.to_string()))
            }
        }
        "attribute" => {
            let mut chain = Vec::new();
            collect_attr_chain(node, src, &mut chain);
            (!chain.is_empty()).then_some(ReceiverExpr::FieldChain(chain))
        }
        "call" => {
            let func = unwrap_parens(node.child_by_field_name("function")?);
            let arg_count = named_child_count(node.child_by_field_name("arguments"));
            if let Some(t) = constructed_class(func, src) {
                return Some(ReceiverExpr::Constructed(t));
            }
            match func.kind() {
                "attribute" => Some(ReceiverExpr::CallChain {
                    receiver: func
                        .child_by_field_name("object")
                        .and_then(|o| parse_receiver(o, src))
                        .map(Arc::new),
                    method: node_text(func.child_by_field_name("attribute")?, src).to_string(),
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

fn collect_attr_chain(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let node = unwrap_parens(node);
    match node.kind() {
        "identifier" => {
            let txt = node_text(node, src);
            out.push(if txt == "self" {
                "this".to_string()
            } else {
                txt.to_string()
            });
        }
        "attribute" => {
            if let Some(obj) = node.child_by_field_name("object") {
                collect_attr_chain(obj, src, out);
            }
            if let Some(attr) = node.child_by_field_name("attribute") {
                out.push(node_text(attr, src).to_string());
            }
        }
        _ => {}
    }
}

fn parse_args(args_node: Node<'_>, src: &[u8]) -> Vec<ArgExpr> {
    let mut out = Vec::new();
    let mut cursor = args_node.walk();
    for child in args_node.named_children(&mut cursor) {
        let arg = unwrap_await(child);
        let parsed = match arg.kind() {
            "identifier" => ArgExpr::Ident(node_text(arg, src).to_string()),
            "call" => arg
                .child_by_field_name("function")
                .and_then(|f| constructed_class(unwrap_parens(f), src))
                .map(ArgExpr::Constructed)
                .unwrap_or(ArgExpr::Unknown),
            _ => parse_literal(arg).map_or(ArgExpr::Unknown, ArgExpr::Literal),
        };
        out.push(parsed);
    }
    out
}

fn unwrap_await(mut node: Node<'_>) -> Node<'_> {
    loop {
        node = unwrap_parens(node);
        if node.kind() == "await"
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
        "integer" => Some(PrimitiveType::Int),
        "float" => Some(PrimitiveType::Float),
        "string" => Some(PrimitiveType::String),
        "true" | "false" => Some(PrimitiveType::Bool),
        "none" => Some(PrimitiveType::Null),
        _ => None,
    }
}
