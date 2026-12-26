use std::collections::HashSet;
use std::sync::Arc;

use tree_sitter::{Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, Decl, FieldDef, FileFacts, Import, LocalBinding, MOD_STATIC, ParamDef,
    PrimitiveType, ReceiverExpr, Span, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef,
    TypeSource, normalize_type_name, split_top_level,
};
use crate::lang::{
    alias_def, bound_in, call_at, callback_param_locals, compact_signature,
    element_lambda_locals_in, find_enclosing_scope, memo_receiver, named, named_alias,
    named_child_count, node_span, node_text, past_prefix, reassign, type_alias_import,
    unwrap_parens, written_type,
};
use crate::text::is_ident;

pub(super) fn extract_ruby(tree: &Tree, source: &[u8], facts: &mut FileFacts) {
    let mut bare = HashSet::new();
    ruby_bare_calls(
        tree.root_node(),
        source,
        &mut vec![(true, HashSet::new())],
        &mut bare,
    );
    walk_ruby(tree.root_node(), source, None, None, &bare, facts);
    // A constant of another file is looked up through the modules around it and the
    // ancestors, which one file does not show.
    let own: HashSet<&str> = facts.symbols.iter().map(|s| s.name.as_str()).collect();
    for c in &mut facts.calls {
        if !is_ruby_constant(&c.callee_name)
            || !matches!(c.receiver, None | Some(ReceiverExpr::This))
        {
            continue;
        }
        if !own.contains(c.callee_name.as_str()) {
            c.receiver = Some(ReceiverExpr::Unknown);
            continue;
        }
        // `self.class::MAX` asks the class alone, a bare `MAX` first the modules around it.
        if source
            .get(..c.byte_offset)
            .is_some_and(|b| b.ends_with(b"::"))
        {
            continue;
        }
        let around = |s: &Span| s.start_byte <= c.byte_offset && c.byte_offset < s.end_byte;
        let holder = (facts.types.iter())
            .filter(|t| around(&t.span))
            .filter(|t| {
                facts.symbols.iter().any(|s| {
                    s.name == c.callee_name
                        && s.owner_type.as_deref() == Some(t.name.as_str())
                        && t.span.start_byte <= s.span.start_byte
                        && s.span.end_byte <= t.span.end_byte
                })
            })
            .min_by_key(|t| t.span.end_byte - t.span.start_byte);
        if let Some(t) = holder {
            c.enclosing_type = Some(t.name.clone());
        }
    }
}

// --- Ruby ---

fn walk_ruby(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    bare: &HashSet<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "class" | "module" => {
            let Some(n) = node.child_by_field_name("name") else {
                return;
            };
            let tname = normalize_type_name(node_text(n, src));
            // `class Admin::PostsController`: declared in `Admin`, as if nested in it.
            if let Some(outer) = n.child_by_field_name("scope") {
                let outer = node_text(outer, src).trim_start_matches("::");
                (facts.generics.ruby_outer).push((node.start_byte(), outer.replace("::", ".")));
            }
            if tname == "ClassMethods"
                && let Some(owner) = cur_type
            {
                ruby_extend(facts, owner, &tname);
            }
            let mut supertypes = Vec::new();
            if let Some(sup) = node.child_by_field_name("superclass") {
                let written = node_text(sup, src).trim_start_matches('<').trim();
                let s = normalize_type_name(written);
                if !s.is_empty() {
                    (facts.generics.ruby_super).push((node.start_byte(), written.to_string()));
                    supertypes.push(s);
                }
            }
            facts.types.push(TypeDef {
                name: tname.clone(),
                // A module is a mixin: its methods reach includers' instances, never the class.
                kind: if node.kind() == "module" {
                    TypeKind::Trait
                } else {
                    TypeKind::Class
                },
                supertypes,
                span: node_span(node),
                ..Default::default()
            });
            if let Some(body) = node.child_by_field_name("body") {
                walk_ruby(body, src, Some(&tname), None, bare, facts);
            }
            return;
        }
        "method" | "singleton_method" => {
            let Some(n) = node.child_by_field_name("name") else {
                return;
            };
            let body = node.child_by_field_name("body");
            let sym_idx = facts.symbols.len();
            let mut decl = Decl::default();
            if node.kind() == "singleton_method" || in_singleton_class(node) {
                decl.modifiers = MOD_STATIC;
            }
            facts.symbols.push(SymbolDef {
                name: node_text(n, src).to_string(),
                owner_type: cur_type.map(str::to_string),
                kind: SymbolKind::function(cur_type.is_some()),
                signature: compact_signature(src, node, body.map(|b| b.start_byte())),
                span: node_span(node),
                decl,
                ..Default::default()
            });
            if let Some(p) = node.child_by_field_name("parameters") {
                walk_ruby(p, src, cur_type, Some(sym_idx), bare, facts);
            }
            if let Some(b) = body {
                walk_ruby(b, src, cur_type, Some(sym_idx), bare, facts);
            }
            return;
        }
        // `rescue Err => e`: `e` is an `Err` inside the clause.
        "rescue" => {
            let exceptions = named(node).into_iter().find(|c| c.kind() == "exceptions");
            let variable = named(node)
                .into_iter()
                .find(|c| c.kind() == "exception_variable")
                .and_then(|v| v.named_child(0));
            if let (Some(sym_idx), Some(ex), Some(var)) = (cur_sym, exceptions, variable)
                && ex.named_child_count() == 1
                && let Some(class) = ex.named_child(0)
                && matches!(class.kind(), "constant" | "scope_resolution")
            {
                facts.symbols[sym_idx].locals.push(bound_in(
                    node,
                    node_text(var, src),
                    TypeSource::Explicit(TypeRef::from_raw(node_text(class, src))),
                ));
            }
        }
        // `foo(name:)` reads `name` as `name` alone does.
        "identifier" | "hash_key_symbol" if bare.contains(&node.start_byte()) => {
            let recv = cur_type.map(|_| ReceiverExpr::This);
            ruby_site(node, node_text(node, src), recv, cur_type, cur_sym, facts);
        }
        // `Post::MAX_AGE`, `MAX_AGE`. `JSON::ParserError` only names the module.
        "constant" if is_ruby_constant(node_text(node, src)) => {
            let parent = node.parent();
            let part = |field| parent.and_then(|p| p.child_by_field_name(field)) == Some(node);
            let recv = match parent.map(|p| p.kind()) {
                Some("scope_resolution") if part("scope") => return,
                Some("assignment") if part("left") => return,
                Some("scope_resolution") => parent
                    .and_then(|p| p.child_by_field_name("scope"))
                    .and_then(|s| ruby_recv(s, src)),
                _ => cur_type.map(|_| ReceiverExpr::This),
            };
            ruby_site(node, node_text(node, src), recv, cur_type, cur_sym, facts);
        }
        // `alias enlarge grow`
        "alias" => {
            if let Some(old) = node.child_by_field_name("alias") {
                let name = node_text(old, src).trim_start_matches(':');
                let recv = cur_type.map(|_| ReceiverExpr::This);
                ruby_site(old, name, recv, cur_type, cur_sym, facts);
                facts.generics.ruby_named.push(old.start_byte());
            }
            return;
        }
        "assignment" => {
            if cur_sym.is_none()
                && let Some(l) = node.child_by_field_name("left")
                && l.kind() == "constant"
            {
                let name = node_text(l, src);
                if !is_ruby_constant(name) {
                    let value = node.child_by_field_name("right");
                    ruby_class_constant(node, name, value, src, facts);
                    if let Some(value) = value {
                        walk_ruby(value, src, Some(name), None, bare, facts);
                    }
                    return;
                }
                let def = ruby_member(name, SymbolKind::Variable, cur_type, node, src);
                facts.symbols.push(def);
            }
            let mut typed_array = false;
            // `orders = [Order.new]`: a literal array of constructed objects is a collection.
            if let (Some(sym_idx), Some(l), Some(r)) = (
                cur_sym,
                node.child_by_field_name("left"),
                node.child_by_field_name("right"),
            ) && l.kind() == "identifier"
                && r.kind() == "array"
                && let Some(first) = r.named_child(0)
                && first.kind() == "call"
                && first
                    .child_by_field_name("method")
                    .map(|m| node_text(m, src))
                    == Some("new")
                && let Some(class) = first.child_by_field_name("receiver")
            {
                facts.symbols[sym_idx].locals.push(LocalBinding::new(
                    node_text(l, src),
                    node.start_byte(),
                    find_enclosing_scope(node),
                    TypeSource::Explicit(TypeRef::from_raw(&format!(
                        "Array<{}>",
                        node_text(class, src)
                    ))),
                ));
                typed_array = true;
            }
            // `@store = Storage.new`: the instance variable becomes a typed field of the class.
            if let (Some(owner), Some(l), Some(r)) = (
                cur_type,
                node.child_by_field_name("left"),
                node.child_by_field_name("right"),
            ) && l.kind() == "instance_variable"
                && r.kind() == "call"
                && r.child_by_field_name("method").map(|m| node_text(m, src)) == Some("new")
                && let Some(rc) = r.child_by_field_name("receiver")
                && let Some(td) = facts.types.iter_mut().rev().find(|t| t.name == owner)
            {
                let name = node_text(l, src).to_string();
                if !td.fields.iter().any(|f| f.name == name) {
                    td.fields.push(FieldDef::new(
                        name,
                        Some(TypeRef::from_raw(node_text(rc, src))),
                        node_span(node),
                    ));
                }
            }
            if let Some(sym_idx) = cur_sym
                && !typed_array
                && let (Some(l), Some(r)) = (
                    node.child_by_field_name("left"),
                    node.child_by_field_name("right"),
                )
                && l.kind() == "identifier"
            {
                let meth = r.child_by_field_name("method").map(|m| node_text(m, src));
                let recv = r.child_by_field_name("receiver");
                let source = if r.kind() == "nil" {
                    Some(TypeSource::Literal(PrimitiveType::Null))
                } else if r.kind() != "call" {
                    None
                } else if meth == Some("new")
                    && let Some(rc) = recv
                {
                    Some(TypeSource::Constructed(written_type(rc, src)))
                } else {
                    meth.map(|m| TypeSource::CallReturn {
                        receiver: recv.and_then(|rc| ruby_recv(rc, src)),
                        method: m.to_string(),
                        arg_count: named_child_count(r.child_by_field_name("arguments")),
                    })
                };
                // Each assignment (re)binds the one local; one under an `if` may not have run.
                // An unread value (`[Order.new]`) only ends what an earlier one said.
                let name = node_text(l, src);
                let bound = || facts.symbols[sym_idx].locals.iter().any(|b| b.name == name);
                if let Some(source) = source.or_else(|| bound().then_some(TypeSource::Opaque)) {
                    reassign(facts, sym_idx, node, name, source);
                }
            }
        }
        "call" => {
            if let Some(m) = node.child_by_field_name("method") {
                let line = m.start_position().row + 1;
                facts.calls.push(CallSite {
                    callee_name: node_text(m, src).to_string(),
                    // An unrecognised receiver (`list[0].save`) stays unknown instead of `self`.
                    receiver: match node.child_by_field_name("receiver") {
                        Some(r) => ruby_recv(r, src),
                        None => cur_type.map(|_| ReceiverExpr::This),
                    },
                    args: node
                        .child_by_field_name("arguments")
                        .map(|a| ident_args(a, src))
                        .unwrap_or_default(),
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line,
                    byte_offset: node.start_byte(),
                    ..Default::default()
                });
                let name = node_text(m, src);
                let own_call = node.child_by_field_name("receiver").is_none();
                if let Some(block) = ruby_block_of_class(node, name, src) {
                    facts.generics.ruby_blocks.push(node_span(block));
                }
                for (sym, recv) in ruby_named_methods(node, name, src, cur_type, cur_sym) {
                    let text = node_text(sym, src).trim_matches([':', '"', '\'']);
                    ruby_site(sym, text, recv, cur_type, cur_sym, facts);
                    facts.generics.ruby_named.push(sym.start_byte());
                }
                // `orders.each { |o| o.ship }`: untyped block params are collection elements.
                if let (Some(sym_idx), Some(recv_node), Some(block)) = (
                    cur_sym,
                    node.child_by_field_name("receiver"),
                    node.child_by_field_name("block"),
                ) && let Some(recv) = ruby_recv(recv_node, src)
                {
                    let names: Vec<String> = named(block)
                        .into_iter()
                        .find(|c| c.kind() == "block_parameters")
                        .map(|bp| {
                            named(bp)
                                .into_iter()
                                .map(|p| {
                                    if p.kind() == "identifier" {
                                        node_text(p, src).to_string()
                                    } else {
                                        String::new()
                                    }
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    let locals = element_lambda_locals_in(
                        &["each", "select", "reject", "collect", "detect", "find_all"],
                        name,
                        &recv,
                        block,
                        &names,
                    );
                    facts.symbols[sym_idx].locals.extend(locals);
                }
                // Spec blocks (`it "x" do`) and top-level lambdas become a test scope so their
                // locals (`req = Rack::MockRequest.new(app)`) resolve, as TS does for `describe`.
                if cur_sym.is_none()
                    && own_call
                    && let Some(block) = node.child_by_field_name("block")
                    && (matches!(
                        name,
                        "describe"
                            | "context"
                            | "it"
                            | "specify"
                            | "before"
                            | "after"
                            | "let"
                            | "subject"
                    ) || (cur_type.is_none() && matches!(name, "lambda" | "proc")))
                {
                    let idx = facts.symbols.len();
                    let title = node
                        .child_by_field_name("arguments")
                        .and_then(|a| a.named_child(0))
                        .filter(|t| t.kind() == "string")
                        .map(|t| node_text(t, src).trim_matches(['\'', '"']).to_string())
                        .filter(|t| !t.is_empty());
                    facts.symbols.push(SymbolDef {
                        name: title.unwrap_or_else(|| name.to_string()),
                        kind: SymbolKind::Test,
                        signature: compact_signature(src, node, Some(block.start_byte())),
                        span: node_span(node),
                        ..Default::default()
                    });
                    let mut c = node.walk();
                    for child in node.named_children(&mut c) {
                        walk_ruby(child, src, cur_type, Some(idx), bare, facts);
                    }
                    return;
                }
                // Rails' `class_methods do .. end` is a module `ClassMethods` of the concern.
                if cur_sym.is_none()
                    && own_call
                    && name == "class_methods"
                    && let Some(owner) = cur_type
                    && let Some(block) = node.child_by_field_name("block")
                {
                    ruby_extend(facts, owner, "ClassMethods");
                    facts.types.push(class_methods(node));
                    walk_ruby(block, src, Some("ClassMethods"), None, bare, facts);
                    return;
                }
                if cur_sym.is_none()
                    && own_call
                    && let Some(owner) = cur_type
                    && let Some(args) = node.child_by_field_name("arguments")
                {
                    // `include Helpers`: a mixin's methods are the class's own, as a supertype's.
                    if matches!(name, "include" | "prepend" | "extend") {
                        // `extend Finders` gives the class itself the methods, not its instances.
                        let class_side = name == "extend" || in_singleton_class(node);
                        for a in named(args) {
                            if !matches!(a.kind(), "constant" | "scope_resolution") {
                                continue;
                            }
                            let s = normalize_type_name(node_text(a, src));
                            if class_side {
                                ruby_extend(facts, owner, &s);
                            } else if let Some(td) =
                                facts.types.iter_mut().rev().find(|t| t.name == owner)
                                && !td.supertypes.contains(&s)
                            {
                                let written = (td.span.start_byte, node_text(a, src).to_string());
                                facts.generics.ruby_super.push(written);
                                td.supertypes.push(s);
                            }
                        }
                    }
                    let own_class = in_singleton_class(node);
                    // `attr_reader :headers`: each name is a method of the class (`res.headers`).
                    // The writer half keeps the plain name: `res.status = 1` calls `status`.
                    // `has_many :stories, through: :taggings`: only the first name is one.
                    let named = match name {
                        "attr_reader" | "attr_accessor" | "attr_writer" => usize::MAX,
                        "has_many"
                        | "has_one"
                        | "belongs_to"
                        | "has_and_belongs_to_many"
                        | "scope"
                        | "attribute" => 1,
                        _ => 0,
                    };
                    let args = crate::lang::named(args);
                    for a in (args.iter().take(named)).filter(|a| a.kind() == "simple_symbol") {
                        let member = node_text(*a, src).trim_start_matches(':');
                        let mut def = ruby_member(member, SymbolKind::Method, cur_type, node, src);
                        // A scope is called on the class.
                        if name == "scope" || own_class {
                            def.decl.modifiers = MOD_STATIC;
                        }
                        // A concern's `included do scope :live` gives it to the including class,
                        // as `class_methods` does.
                        if name == "scope" && in_included(node, src) {
                            def.decl = Decl::default();
                            ruby_extend(facts, owner, "ClassMethods");
                            def.owner_type = Some("ClassMethods".to_string());
                            facts.types.push(class_methods(node));
                        }
                        facts.symbols.push(def);
                    }
                    let made = match name {
                        "delegate" => ruby_delegated(&args, src),
                        "enum" => ruby_enum(&args, src),
                        _ => Vec::new(),
                    };
                    for member in made {
                        let mut def = ruby_member(&member, SymbolKind::Method, cur_type, node, src);
                        if own_class {
                            def.decl.modifiers = MOD_STATIC;
                        }
                        facts.symbols.push(def);
                    }
                }
            }
        }
        _ => {}
    }
    let anonymous = ruby_anonymous_class(node, src);
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        // `Struct.new(:x) do def m .. end`: `self` there is that class, which has no name.
        let around = cur_type.filter(|_| anonymous != Some(child));
        walk_ruby(child, src, around, cur_sym, bare, facts);
    }
}

/// The block without parameters that `call` gives to the method `name` of a class, which may run
/// it on another object (`instance_eval`). ActiveRecord's `transaction` and Ruby's own classes
/// only yield.
fn ruby_block_of_class<'t>(call: Node<'t>, name: &str, src: &[u8]) -> Option<Node<'t>> {
    const YIELDING: [&str; 8] = [
        "Array",
        "Benchmark",
        "Dir",
        "Fiber",
        "File",
        "Hash",
        "Thread",
        "Timeout",
    ];
    let on = call.child_by_field_name("receiver")?;
    (call.child_by_field_name("block"))
        .filter(|b| b.child_by_field_name("parameters").is_none() && name != "transaction")
        .filter(|_| matches!(on.kind(), "constant" | "scope_resolution"))
        .filter(|_| !YIELDING.contains(&node_text(on, src)))
}

/// The block of a `Struct.new` / `Class.new` / `Module.new` no constant names.
fn ruby_anonymous_class<'t>(node: Node<'t>, src: &[u8]) -> Option<Node<'t>> {
    let text = |field| {
        node.child_by_field_name(field)
            .map(|n| node_text(n, src).trim_start_matches("::"))
    };
    let made = node.kind() == "call"
        && matches!(text("receiver"), Some("Struct" | "Class" | "Module"))
        && text("method") == Some("new");
    let named = |n: Node<'_>| {
        n.kind() == "assignment"
            && (n.child_by_field_name("left")).is_some_and(|l| l.kind() == "constant")
    };
    node.child_by_field_name("block")
        .filter(|_| made && !node.parent().is_some_and(named))
}

/// A use of `name` at `node` that the grammar does not read as a call.
fn ruby_site(
    node: Node<'_>,
    name: &str,
    receiver: Option<ReceiverExpr>,
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    facts.calls.push(CallSite {
        receiver,
        ..call_at(node, name, cur_type, cur_sym)
    });
}

/// `name` as defined by `node`, a macro call or an assignment of the class body.
fn ruby_member(
    name: &str,
    kind: SymbolKind,
    owner: Option<&str>,
    node: Node<'_>,
    src: &[u8],
) -> SymbolDef {
    SymbolDef {
        name: name.to_string(),
        owner_type: owner.map(str::to_string),
        kind,
        signature: compact_signature(src, node, None),
        span: node_span(node),
        ..Default::default()
    }
}

/// `Point = Struct.new(:x) do … end`, `Error = Class.new(Base)`, `Params = QueryParser::Params`:
/// a constant in CamelCase names a class, one that has what its base or the aliased class has.
fn ruby_class_constant(
    node: Node<'_>,
    name: &str,
    value: Option<Node<'_>>,
    src: &[u8],
    facts: &mut FileFacts,
) {
    let class = |n: &Node| matches!(n.kind(), "constant" | "scope_resolution");
    let made = value.filter(|v| v.kind() == "call");
    let base = match made {
        Some(call) => (call.child_by_field_name("receiver"))
            .filter(|r| node_text(*r, src) == "Class")
            .and_then(|_| call.child_by_field_name("arguments")?.named_child(0)),
        None => value,
    };
    facts.types.push(TypeDef {
        name: name.to_string(),
        kind: match made {
            Some(_) => TypeKind::Class,
            None => TypeKind::TypeAlias,
        },
        supertypes: (base.filter(class).into_iter())
            .map(|b| normalize_type_name(node_text(b, src)))
            .filter(|b| b != name)
            .collect(),
        span: node_span(node),
        ..Default::default()
    });
}

/// `owner`'s own class-level methods come from `module` too.
fn ruby_extend(facts: &mut FileFacts, owner: &str, module: &str) {
    if let Some(td) = facts.types.iter_mut().rev().find(|t| t.name == owner)
        && !td.supertypes.iter().any(|s| s == module)
    {
        td.supertypes.push(module.to_string());
        let edge = (owner.to_string(), module.to_string());
        facts.generics.ruby_extends.push(edge);
    }
}

/// The module `ClassMethods` of a concern, declared by `node`.
fn class_methods(node: Node<'_>) -> TypeDef {
    TypeDef {
        name: "ClassMethods".to_string(),
        kind: TypeKind::Trait,
        span: node_span(node),
        ..Default::default()
    }
}

/// Whether `node` stands in the `included do .. end` of a concern.
fn in_included(node: Node<'_>, src: &[u8]) -> bool {
    std::iter::successors(node.parent(), |n| n.parent())
        .take_while(|n| !matches!(n.kind(), "class" | "module"))
        .filter(|n| n.kind() == "call")
        .filter_map(|n| n.child_by_field_name("method"))
        .any(|m| node_text(m, src) == "included")
}

/// Whether the nearest class around `node` is a `class << self`.
fn in_singleton_class(node: Node<'_>) -> bool {
    std::iter::successors(node.parent(), |n| n.parent())
        .find(|n| matches!(n.kind(), "class" | "module" | "singleton_class"))
        .is_some_and(|n| n.kind() == "singleton_class")
}

/// `MAX_AGE`: a name that by convention is a value, not a class or module.
fn is_ruby_constant(name: &str) -> bool {
    name.len() > 1
        && name.starts_with(|c: char| c.is_ascii_uppercase())
        && (name.chars()).all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

/// The value of `key: value` among a call's arguments.
fn ruby_option<'t>(args: &[Node<'t>], key: &str, src: &[u8]) -> Option<Node<'t>> {
    (args.iter().filter(|a| a.kind() == "pair"))
        .find(|a| {
            (a.child_by_field_name("key"))
                .is_some_and(|k| node_text(k, src).trim_matches(':') == key)
        })?
        .child_by_field_name("value")
}

/// `delegate :name, to: :profile, prefix: true`: the methods it defines (`profile_name`).
fn ruby_delegated(args: &[Node<'_>], src: &[u8]) -> Vec<String> {
    let text = |n: Node<'_>| node_text(n, src).trim_start_matches(':').to_string();
    let prefix = ruby_option(args, "prefix", src)
        .filter(|p| !matches!(p.kind(), "false" | "nil"))
        .and_then(|p| match p.kind() {
            "true" => ruby_option(args, "to", src),
            _ => Some(p),
        })
        .map(|p| text(p) + "_")
        .unwrap_or_default();
    (args.iter().filter(|a| a.kind() == "simple_symbol"))
        .map(|a| format!("{prefix}{}", text(*a)))
        .collect()
}

/// `enum :status, { draft: 0 }` / `enum status: [:draft]`: the attribute, and `draft?` and
/// `draft!` of each value.
fn ruby_enum(args: &[Node<'_>], src: &[u8]) -> Vec<String> {
    let text = |n: Node<'_>| node_text(n, src).trim_matches([':', '"', '\'']).to_string();
    let Some(first) = args.first() else {
        return Vec::new();
    };
    let (name, values) = match first.kind() {
        "simple_symbol" => (Some(*first), args.get(1).copied()),
        "pair" => (
            first.child_by_field_name("key"),
            first.child_by_field_name("value"),
        ),
        _ => (None, None),
    };
    let mut out: Vec<String> = name.map(text).into_iter().collect();
    let affixed = (["prefix", "suffix", "_prefix", "_suffix"].iter())
        .any(|k| ruby_option(args, k, src).is_some());
    // shortcut: `enum :status, draft: 0` (values as options) gives the attribute only.
    if let Some(values) = values.filter(|v| !affixed && matches!(v.kind(), "array" | "hash")) {
        for v in named(values) {
            let value = match v.kind() {
                "pair" => v.child_by_field_name("key"),
                "simple_symbol" => Some(v),
                _ => None,
            };
            if let Some(v) = value.map(text) {
                out.extend([format!("{v}?"), format!("{v}!")]);
            }
        }
    }
    out
}

/// The methods the call `node` of `name` names by a symbol, with what each is called on.
fn ruby_named_methods<'t>(
    node: Node<'t>,
    name: &str,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
) -> Vec<(Node<'t>, Option<ReceiverExpr>)> {
    let args = (node.child_by_field_name("arguments"))
        .map(named)
        .unwrap_or_default();
    let recv = node.child_by_field_name("receiver");
    let this = cur_type.map(|_| ReceiverExpr::This);
    let mut out = Vec::new();
    // `titles.map(&:strip)`: called on what the block is given.
    for a in args.iter().filter(|a| a.kind() == "block_argument") {
        let sym = a.named_child(0).filter(|s| s.kind() == "simple_symbol");
        out.extend(sym.map(|s| (s, Some(ReceiverExpr::Unknown))));
    }
    if matches!(
        name,
        "send"
            | "public_send"
            | "__send__"
            | "try"
            | "try!"
            | "method"
            | "instance_method"
            | "respond_to?"
    ) {
        let on = match recv {
            Some(r) => Some(ruby_recv(r, src).unwrap_or(ReceiverExpr::Unknown)),
            None => this.clone(),
        };
        let first = (args.first()).filter(|a| matches!(a.kind(), "simple_symbol" | "string"));
        out.extend(first.map(|a| (*a, on)));
    }
    // Class-level macros: `before_action :load_post`, `validates :title, if: :published?`.
    if cur_sym.is_some() || cur_type.is_none() || recv.is_some() {
        return out;
    }
    let hook = ["skip_", "prepend_", "append_"]
        .iter()
        .find_map(|p| name.strip_prefix(p))
        .unwrap_or(name);
    let skipped = match name {
        "validate" | "helper_method" => 0,
        "alias_method" => 1,
        "set_callback" | "skip_callback" => 2,
        _ if ["before_", "after_", "around_"]
            .iter()
            .any(|p| hook.starts_with(p)) =>
        {
            0
        }
        _ => usize::MAX,
    };
    let mut syms: Vec<Node<'t>> = args.iter().skip(skipped).copied().collect();
    let with = ["with"].iter().filter(|_| name == "rescue_from");
    for key in ["if", "unless"].iter().chain(with) {
        match ruby_option(&args, key, src) {
            Some(v) if v.kind() == "array" => syms.extend(named(v)),
            v => syms.extend(v),
        }
    }
    out.extend(
        (syms.into_iter())
            .filter(|s| s.kind() == "simple_symbol")
            .map(|s| (s, this.clone())),
    );
    out
}

/// Whether some scope that `scopes` ends in holds the local `name` (a `def` or class sees none
/// of those around it).
fn ruby_local(scopes: &[(bool, HashSet<&str>)], name: &str) -> bool {
    let open = scopes.iter().rposition(|(opaque, _)| *opaque).unwrap_or(0);
    scopes[open..].iter().any(|(_, names)| names.contains(name))
}

/// Collects into `out` the bytes of the names that are method calls though nothing around them
/// says so: neither assigned earlier in the source nor a parameter, Ruby's own rule. `scopes`:
/// the locals so far, each scope with whether it hides the outer ones.
fn ruby_bare_calls<'a>(
    node: Node<'_>,
    src: &'a [u8],
    scopes: &mut Vec<(bool, HashSet<&'a str>)>,
    out: &mut HashSet<usize>,
) {
    let scope = match node.kind() {
        "identifier" => {
            let name = node_text(node, src);
            // `it`, `_1`: the block's implicit parameter.
            if name != "it" && !name.starts_with('_') && !ruby_local(scopes, name) {
                out.insert(node.start_byte());
            }
            return;
        }
        "alias" | "undef" => return,
        "class" | "module" | "singleton_class" | "method" | "singleton_method" => Some(true),
        "block" | "do_block" | "lambda" => Some(false),
        _ => None,
    };
    if let Some(opaque) = scope {
        scopes.push((opaque, HashSet::new()));
    }
    let skip = match node.kind() {
        "call" | "method" | "singleton_method" => {
            let field = if node.kind() == "call" {
                "method"
            } else {
                "name"
            };
            let name = node.child_by_field_name(field);
            // RSpec `let(:post) { .. }`: its own method, as a local is to the examples.
            if name.is_some_and(|m| {
                matches!(node_text(m, src), "let" | "let!" | "subject" | "subject!")
            }) && let Some(sym) = (node.child_by_field_name("arguments"))
                .and_then(|a| a.named_child(0))
                .filter(|a| a.kind() == "simple_symbol")
            {
                ruby_bind(sym, src, scopes, out);
            }
            name
        }
        "pair" if node.child_by_field_name("value").is_none() => {
            if let Some(k) = (node.child_by_field_name("key")).filter(|k| {
                k.kind() == "hash_key_symbol" && !ruby_local(scopes, node_text(*k, src))
            }) {
                out.insert(k.start_byte());
            }
            None
        }
        _ => None,
    };
    for (i, child) in named(node).into_iter().enumerate() {
        let field = |f| node.child_by_field_name(f) == Some(child);
        match (node.kind(), child.kind()) {
            _ if skip == Some(child) => {}
            ("assignment" | "operator_assignment", _) if field("left") => {
                ruby_bind(child, src, scopes, out);
            }
            // `/(?<year>\d+)/ =~ s` sets the local `year`.
            ("binary", "regex")
                if field("left")
                    && (node.child_by_field_name("operator"))
                        .is_some_and(|o| node_text(o, src) == "=~") =>
            {
                ruby_bare_calls(child, src, scopes, out);
                let names = (node_text(child, src).split("(?<").skip(1))
                    .filter_map(|r| r.split_once('>'))
                    .map(|(name, _)| name)
                    .filter(|n| n.chars().all(is_ident) && !n.is_empty());
                if let Some((_, locals)) = scopes.last_mut() {
                    locals.extend(names);
                }
            }
            ("for" | "in_clause" | "match_pattern" | "test_pattern", _) if field("pattern") => {
                ruby_bind(child, src, scopes, out);
            }
            ("exception_variable", _)
            | (
                "method_parameters"
                | "block_parameters"
                | "lambda_parameters"
                | "destructured_parameter",
                "identifier",
            ) => ruby_bind(child, src, scopes, out),
            (
                "optional_parameter"
                | "keyword_parameter"
                | "splat_parameter"
                | "hash_splat_parameter"
                | "block_parameter",
                "identifier",
            ) if i == 0 => ruby_bind(child, src, scopes, out),
            _ => ruby_bare_calls(child, src, scopes, out),
        }
    }
    if scope.is_some() {
        scopes.pop();
    }
}

/// Binds the names that `node`, the left side of an assignment or a pattern, introduces.
fn ruby_bind<'a>(
    node: Node<'_>,
    src: &'a [u8],
    scopes: &mut Vec<(bool, HashSet<&'a str>)>,
    out: &mut HashSet<usize>,
) {
    match node.kind() {
        "identifier" | "simple_symbol" | "hash_key_symbol" => {
            let name = node_text(node, src).trim_matches(':');
            if let Some((_, names)) = scopes.last_mut() {
                names.insert(name);
            }
        }
        "keyword_pattern" => {
            let bound = (node.child_by_field_name("value")).or(node.child_by_field_name("key"));
            if let Some(b) = bound {
                ruby_bind(b, src, scopes, out);
            }
        }
        "left_assignment_list"
        | "destructured_left_assignment"
        | "rest_assignment"
        | "array_pattern"
        | "find_pattern"
        | "hash_pattern"
        | "as_pattern"
        | "alternative_pattern"
        | "parenthesized_pattern"
        | "splat_parameter"
        | "hash_splat_parameter" => {
            for c in named(node) {
                ruby_bind(c, src, scopes, out);
            }
        }
        _ => ruby_bare_calls(node, src, scopes, out),
    }
}

fn ruby_recv(n: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    match n.kind() {
        "self" => Some(ReceiverExpr::This),
        "identifier" | "constant" => Some(ReceiverExpr::Ident(node_text(n, src).to_string())),
        "instance_variable" => Some(ReceiverExpr::FieldChain(vec![
            "this".to_string(),
            node_text(n, src).to_string(),
        ])),
        // `Rack::Utils.escape`: the constant's own name, as `normalize_type_name` keeps it.
        "scope_resolution" => n
            .child_by_field_name("name")
            .map(|c| ReceiverExpr::Ident(node_text(c, src).to_string())),
        "call" => {
            let recv = n.child_by_field_name("receiver");
            match n.child_by_field_name("method").map(|m| node_text(m, src)) {
                // `Rack::MockRequest.new(app).get("/")`
                Some("new") => recv
                    .filter(|r| matches!(r.kind(), "constant" | "scope_resolution"))
                    .map(|r| ReceiverExpr::Constructed(written_type(r, src))),
                // `self.class.helper`: kept on the enclosing class.
                Some("class") if recv.is_some_and(|r| r.kind() == "self") => {
                    Some(ReceiverExpr::This)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

// --- Swift ---

pub(super) fn walk_swift(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        // Only top-level aliases are file-wide; `typealias Element = Order` in a type is scoped.
        "typealias_declaration" => {
            let of = (node.child_by_field_name("value")).or_else(|| named(node).pop());
            if let (Some(n), Some(t)) = (node.child_by_field_name("name"), of) {
                let (name, target) = (node_text(n, src), node_text(t, src));
                if cur_type.is_none() {
                    type_alias_import(facts, name, target);
                }
                let scope = cur_type.and(node.parent());
                let before = facts.generics.aliases.len();
                named_alias(facts, node, name, target, scope);
                // One of a named type outside of any type is an answer about that type.
                if cur_type.is_some() || facts.generics.aliases.len() == before {
                    alias_def(facts, node, name, cur_type, src);
                }
            }
        }
        "class_declaration" | "protocol_declaration" => {
            let Some(n) = node.child_by_field_name("name") else {
                return;
            };
            let tname = node_text(n, src).to_string();
            let mut supertypes = Vec::new();
            let mut fields = Vec::new();
            let mut body = None;
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                match ch.kind() {
                    "inheritance_specifier" => {
                        let norm = normalize_type_name(node_text(ch, src));
                        if !norm.is_empty() {
                            supertypes.push(norm);
                        }
                    }
                    "class_body" | "enum_class_body" | "protocol_body" => body = Some(ch),
                    _ => {}
                }
            }
            for m in body.into_iter().flat_map(named) {
                fields.extend(
                    swift_members(m, src, &tname)
                        .into_iter()
                        .map(|(n, t)| FieldDef {
                            written: None,
                            init: None,
                            name: n,
                            type_ref: t,
                            span: node_span(m),
                        }),
                );
            }
            facts.types.push(TypeDef {
                name: tname.clone(),
                kind: if node.kind() == "protocol_declaration" {
                    TypeKind::Interface
                } else if body.is_some_and(|b| b.kind() == "enum_class_body") {
                    TypeKind::Enum
                } else {
                    TypeKind::Class
                },
                supertypes,
                fields,
                span: node_span(node),
                is_extension: (node.child_by_field_name("declaration_kind"))
                    .is_some_and(|k| k.kind() == "extension"),
                ..Default::default()
            });
            swift_type_params(node, src, facts);
            if let Some(b) = body {
                walk_swift(b, src, Some(&tname), None, facts);
            }
            return;
        }
        "function_declaration" | "protocol_function_declaration" | "init_declaration" => {
            let name = if node.kind() == "init_declaration" {
                "init".to_string()
            } else if let Some(n) = node.child_by_field_name("name") {
                node_text(n, src).to_string()
            } else {
                return;
            };
            let mut params = Vec::new();
            let mut return_type = None;
            let mut bounds = Vec::new();
            let mut body = None;
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                match ch.kind() {
                    "parameter" => {
                        let mut pname = String::new();
                        let mut ptr = None;
                        let mut pc = ch.walk();
                        for sub in ch.named_children(&mut pc) {
                            match sub.kind() {
                                "simple_identifier" => pname = node_text(sub, src).to_string(),
                                "parameter_modifiers" => {}
                                _ => ptr = Some(swift_type(sub, src)),
                            }
                        }
                        params.push(ParamDef {
                            name: pname,
                            type_ref: ptr,
                            ..Default::default()
                        });
                    }
                    "type_parameters" | "type_constraints" => bounds.extend(swift_bounds(ch, src)),
                    "function_body" => body = Some(ch),
                    k if k.ends_with("_type") => return_type = Some(swift_type(ch, src)),
                    _ => {}
                }
            }
            // `<S: Store>(s: S)`: used as a `Store`.
            let types = params.iter_mut().map(|p| &mut p.type_ref);
            for t in types.chain([&mut return_type]).flatten() {
                let name = normalize_type_name(&t.raw);
                if let Some((_, bound)) = bounds.iter().find(|(n, _)| *n == name) {
                    *t = bound.clone();
                }
            }
            swift_type_params(node, src, facts);
            let sym_idx = facts.symbols.len();
            facts.symbols.push(SymbolDef {
                name,
                owner_type: cur_type.map(str::to_string),
                kind: SymbolKind::function(cur_type.is_some()),
                params,
                return_type,
                signature: compact_signature(src, node, body.map(|b| b.start_byte())),
                span: node_span(node),
                ..Default::default()
            });
            if let Some(b) = body {
                walk_swift(b, src, cur_type, Some(sym_idx), facts);
            }
            return;
        }
        // A type's property or enum case: a symbol its accessors, observers and closures run in,
        // so that a closure parameter in SwiftUI's `body` hides a property.
        "property_declaration" | "enum_entry" if cur_sym.is_none() && cur_type.is_some() => {
            let from = facts.symbols.len();
            let cut = node.child_by_field_name("computed_value");
            for (name, _) in swift_members(node, src, cur_type.unwrap_or_default()) {
                facts.symbols.push(SymbolDef {
                    name,
                    owner_type: cur_type.map(str::to_string),
                    kind: SymbolKind::Variable,
                    // The field has it: `Endpoint.method(.get)` calls the function `method`.
                    signature: compact_signature(src, node, cut.map(|c| c.start_byte())),
                    span: node_span(node),
                    ..Default::default()
                });
            }
            let sym = (from < facts.symbols.len()).then_some(from);
            for ch in named(node) {
                walk_swift(ch, src, cur_type, sym, facts);
            }
            return;
        }
        "property_declaration" => {
            let scope = find_enclosing_scope(node);
            for (pat, tr, val) in swift_props(node, src) {
                let end = val.map_or(pat.end_byte(), |v| v.end_byte());
                let source = tr
                    .map(TypeSource::Explicit)
                    .or_else(|| val.and_then(|v| swift_infer(v, src)));
                swift_bind(
                    facts,
                    cur_sym,
                    &swift_bound(pat, true),
                    source,
                    end,
                    scope,
                    src,
                );
            }
        }
        "pattern" => swift_cases(node, src, cur_type, cur_sym, facts),
        "if_statement" | "guard_statement" | "while_statement" => {
            swift_cases(node, src, cur_type, cur_sym, facts);
            swift_conditions(node, src, cur_sym, facts);
        }
        "for_statement" | "switch_entry" | "catch_block" => {
            let pats = named(node)
                .into_iter()
                .filter(|k| matches!(k.kind(), "pattern" | "switch_pattern"));
            let ids: Vec<Node<'_>> = pats
                .flat_map(|p| swift_bound(p, node.kind() == "for_statement"))
                .collect();
            let source = (named(node).into_iter())
                .find(|k| k.kind() == "type_annotation")
                .map(|t| TypeSource::Explicit(swift_type(t, src)));
            // The collection is read before the variable is bound.
            let from = (node.child_by_field_name("collection"))
                .or(ids.last().copied())
                .map_or(node.start_byte(), |n| n.end_byte());
            let span = node_span(node);
            let of = node.child_by_field_name("collection");
            let tuple = (node.child_by_field_name("item"))
                .is_some_and(|p| node_text(p, src).starts_with('('));
            match (&ids[..], of) {
                ([_], Some(of)) if !tuple => {
                    let source = source.or_else(|| Some(swift_element(of, src, false)));
                    swift_bind(facts, cur_sym, &ids, source, from, span, src);
                }
                // `for (i, x) in xs.enumerated()`, `for (key, x) in dictionary`
                ([i, x], Some(of)) => {
                    let source = match swift_method(of, src) {
                        Some((xs, "enumerated")) => swift_element(xs, src, false),
                        _ => swift_element(of, src, true),
                    };
                    swift_bind(facts, cur_sym, &[*i], None, from, span, src);
                    swift_bind(facts, cur_sym, &[*x], Some(source), from, span, src);
                }
                _ => {
                    for id in &ids {
                        swift_bind(facts, cur_sym, &[*id], source.clone(), from, span, src);
                    }
                }
            }
        }
        "lambda_literal" => {
            let (at, scope) = (node.start_byte(), node_span(node));
            let mut c = node.walk();
            let captures = (node.child_by_field_name("captures").into_iter()).flat_map(named);
            for item in captures {
                if let (Some(n), Some(_)) = (
                    item.child_by_field_name("name"),
                    item.child_by_field_name("value"),
                ) {
                    swift_bind(facts, cur_sym, &[n], None, at, scope, src);
                }
            }
            let ty = node.child_by_field_name("type");
            let given = swift_given(node, src);
            let element = |i: usize| match &given {
                Some((of, takes)) if takes.contains(&i) => Some(of.clone()),
                _ => None,
            };
            if ty.is_none()
                && let Some(sym) = cur_sym.and_then(|i| facts.symbols.get_mut(i))
            {
                for (i, name) in ["$0", "$1"].into_iter().enumerate() {
                    if node_text(node, src).contains(name) {
                        let source = element(i).unwrap_or(TypeSource::Opaque);
                        sym.locals.push(LocalBinding::new(name, at, scope, source));
                    }
                }
            }
            let params: Vec<Node<'_>> = (ty.into_iter().flat_map(named).flat_map(named))
                .filter(|p| p.kind() == "lambda_parameter")
                .collect();
            // `dictionary.forEach { key, value in .. }` takes its one pair apart.
            let apart = (given.as_ref()).is_some_and(|(_, takes)| **takes == [0]);
            let apart = apart && params.len() > 1;
            for (i, p) in params.into_iter().enumerate() {
                let mut names: Vec<Node<'_>> = p.children_by_field_name("name", &mut c).collect();
                let ty = names.pop_if(|n| n.kind() != "simple_identifier");
                let source = (ty.map(|t| TypeSource::Explicit(swift_type(t, src))))
                    .or_else(|| element(i).filter(|_| !apart));
                let name = names.pop();
                swift_bind(facts, cur_sym, name.as_slice(), source, at, scope, src);
            }
        }
        // `Foo<Int>()`
        "constructor_expression" => {
            if let Some(ty) = node.child_by_field_name("constructed_type") {
                let mut call = plain_call(ty, src, cur_type, cur_sym, node);
                call.callee_name = normalize_type_name(node_text(ty, src));
                call.receiver = cur_type.map(|_| ReceiverExpr::This);
                let mut init = call.clone();
                init.receiver = Some(ReceiverExpr::Cast(call.callee_name.clone()));
                init.callee_name = "init".to_string();
                facts.calls.extend([init, call]);
            }
        }
        "call_expression" => {
            let callee = node.named_child(0).map(past_prefix);
            if let Some(target) = callee
                && target.kind() == "navigation_expression"
                && let (Some(obj), Some(suf)) = (
                    target.child_by_field_name("target"),
                    target.child_by_field_name("suffix"),
                )
            {
                let callee = node_text(suf, src).trim_start_matches('.').to_string();
                let line = suf.start_position().row + 1;
                facts.calls.push(CallSite {
                    receiver: Some(swift_receiver(obj, src)),
                    ..CallSite::new(callee, cur_type, cur_sym, line, node.start_byte())
                });
            } else if let Some(target) = callee
                && target.kind() == "simple_identifier"
            {
                // Inside a type a bare `save()` is an implicit `self.save()`, unless a local or
                // parameter has the name (`array[0]` parses as a call too).
                let mut call = plain_call(target, src, cur_type, cur_sym, node);
                let name = node_text(target, src);
                let at = node.start_byte();
                let local = cur_sym.and_then(|i| facts.symbols.get(i)).is_some_and(|s| {
                    s.params.iter().any(|p| p.name == name)
                        || s.locals.iter().any(|l| {
                            l.name == name
                                && l.decl_byte < at
                                && (l.scope_span.start_byte..=l.scope_span.end_byte).contains(&at)
                        })
                });
                call.receiver = cur_type.map(|_| ReceiverExpr::This);
                // `Order(n: 1)` also calls `Order.init`.
                if name.starts_with(|c: char| c.is_uppercase()) {
                    let mut init = call.clone();
                    init.callee_name = "init".to_string();
                    init.receiver = Some(ReceiverExpr::Cast(normalize_type_name(name)));
                    facts.calls.push(init);
                }
                if !local {
                    facts.calls.push(call);
                }
            } else if let Some(target) = callee
                && target.kind() == "prefix_expression"
                && target.child_by_field_name("operation").map(|o| o.kind()) == Some(".")
                && let Some(name) = target.child_by_field_name("target")
                && name.kind() == "simple_identifier"
            {
                let mut call = plain_call(name, src, cur_type, cur_sym, node);
                call.receiver = Some(ReceiverExpr::Implicit);
                facts.calls.push(call);
            }
        }
        _ => {}
    }
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        walk_swift(ch, src, cur_type, cur_sym, facts);
    }
}

/// Each `name[: T][ = value]` of a property declaration (`let a = 1, b: Int = 2`).
fn swift_props<'a>(
    node: Node<'a>,
    src: &[u8],
) -> Vec<(Node<'a>, Option<TypeRef>, Option<Node<'a>>)> {
    let mut out: Vec<(Node<'a>, Option<TypeRef>, Option<Node<'a>>)> = Vec::new();
    let mut c = node.walk();
    let mut more = c.goto_first_child();
    while more {
        let (n, field) = (c.node(), c.field_name());
        if field == Some("name") && n.kind() == "pattern" {
            out.push((n, None, None));
        } else if let Some(last) = out.last_mut() {
            if n.kind() == "type_annotation" {
                last.1 = Some(swift_type(n, src));
            } else if field == Some("value") {
                last.2 = Some(n);
            }
        }
        more = c.goto_next_sibling();
    }
    out
}

/// The members type-body item `node` declares, with their types: properties, and an enum's
/// cases, which are values of `owner`.
fn swift_members(node: Node<'_>, src: &[u8], owner: &str) -> Vec<(String, Option<TypeRef>)> {
    let text = |n: Node<'_>| node_text(n, src).to_string();
    match node.kind() {
        "enum_entry" => {
            let mut c = node.walk();
            (node.children_by_field_name("name", &mut c))
                .map(|n| (text(n), Some(TypeRef::from_raw(owner))))
                .collect()
        }
        "property_declaration" => (swift_props(node, src).into_iter())
            .flat_map(|(pat, tr, _)| {
                let tr = tr.or_else(|| swift_environment(node, src));
                let ids = swift_bound(pat, true);
                // `let (a, b): (A, B)`: the written type is no single name's.
                let tr = tr.filter(|_| ids.len() == 1);
                ids.into_iter().map(move |n| (text(n), tr.clone()))
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// `@Environment(Client.self) var client`: a `Client`. `@Environment(\.theme)` names no type.
fn swift_environment(property: Node<'_>, src: &[u8]) -> Option<TypeRef> {
    let of = (named(property).into_iter())
        .filter(|m| m.kind() == "modifiers")
        .flat_map(named)
        .filter(|a| a.kind() == "attribute")
        .find_map(|a| match named(a)[..] {
            [name, of] if node_text(name, src) == "Environment" => Some(of),
            _ => None,
        })?;
    Some(TypeRef::from_raw(node_text(of, src).strip_suffix(".self")?))
}

/// `xs` and `map` of `xs.map(..)`.
fn swift_method<'t, 's>(call: Node<'t>, src: &'s [u8]) -> Option<(Node<'t>, &'s str)> {
    let of = (call.kind() == "call_expression").then(|| call.named_child(0))??;
    let (on, name) = (
        of.child_by_field_name("target")?,
        of.child_by_field_name("suffix")?,
    );
    Some((on, node_text(name, src).trim_start_matches('.')))
}

/// `xs` of `xs ?? []`; what `a ?? b` is depends on both.
fn swift_or_empty(node: Node<'_>) -> Option<Node<'_>> {
    let other = node.child_by_field_name("if_nil")?;
    matches!(other.kind(), "array_literal" | "dictionary_literal")
        .then(|| node.child_by_field_name("value"))?
}

/// What a step over the collection `node` gives; `value`: of a dictionary its value, not a pair.
fn swift_element(mut node: Node<'_>, src: &[u8], mut value: bool) -> TypeSource {
    // Methods whose result holds the same elements.
    const KEEP: &[&str] = &[
        "dropFirst",
        "dropLast",
        "filter",
        "lazy",
        "prefix",
        "reversed",
        "shuffled",
        "sorted",
        "suffix",
    ];
    loop {
        let suffix = |n: Node<'_>| {
            let s = n.child_by_field_name("suffix")?;
            Some(node_text(s, src).trim_start_matches('.'))
        };
        let inner = match node.kind() {
            "nil_coalescing_expression" => swift_or_empty(node),
            "tuple_expression" if named_child_count(Some(node)) == 1 => node.named_child(0),
            "navigation_expression" if matches!(suffix(node), Some("values" | "lazy")) => {
                value |= suffix(node) == Some("values");
                node.child_by_field_name("target")
            }
            _ => (swift_method(node, src))
                .filter(|(_, m)| KEEP.contains(m))
                .map(|(on, _)| on),
        };
        let Some(inner) = inner else { break };
        node = inner;
    }
    let of = swift_receiver(node, src);
    if value {
        return TypeSource::Receiver(ReceiverExpr::Element(Arc::new(of)));
    }
    TypeSource::ElementOf(of)
}

/// What closure `node` is given where it is the argument of a collection's method or of SwiftUI's
/// `ForEach(xs) { .. }`: an element, as its parameters `.1`.
fn swift_given(node: Node<'_>, src: &[u8]) -> Option<(TypeSource, &'static [usize])> {
    let suffix = std::iter::successors(node.parent(), |n| n.parent())
        .take(3)
        .take_while(|n| {
            matches!(
                n.kind(),
                "value_argument" | "value_arguments" | "call_suffix"
            )
        })
        .find(|n| n.kind() == "call_suffix")?;
    let call = suffix.parent()?;
    let Some((on, method)) = swift_method(call, src) else {
        let name = node_text(call.named_child(0)?, src);
        let first = named(suffix.named_child(0)?).into_iter().next()?;
        let plain = first.child_by_field_name("name").is_none();
        let xs = first.child_by_field_name("value")?;
        return (plain && xs != node && matches!(name, "ForEach" | "List"))
            .then(|| (swift_element(xs, src, false), &[0][..]));
    };
    let takes: &[usize] = match method {
        "allSatisfy" | "compactMap" | "contains" | "drop" | "filter" | "first" | "firstIndex"
        | "flatMap" | "forEach" | "last" | "lastIndex" | "map" | "partition" | "prefix"
        | "removeAll" => &[0],
        "max" | "min" | "sort" | "sorted" => &[0, 1],
        "reduce" => &[1],
        _ => return None,
    };
    let mut of = swift_element(on, src, false);
    // An optional's own `map` gives what it wraps: `infer.rs` looks at the declared type.
    if let TypeSource::ElementOf(xs) = &mut of
        && matches!(method, "map" | "flatMap")
        && src.get(on.end_byte()) != Some(&b'?')
        && !node_text(on, src).ends_with(['?', '!', ')'])
    {
        let whole = std::mem::replace(xs, ReceiverExpr::Unknown);
        *xs = ReceiverExpr::call(Some(Arc::new(whole)), "map", 0);
    }
    Some((of, takes))
}

/// The receiver of a member: an expression of a form not read is `Unknown`, never none.
fn swift_receiver(node: Node<'_>, src: &[u8]) -> ReceiverExpr {
    let parse = || {
        // `client!`, `(x as! Client)`
        let inner = match node.kind() {
            "postfix_expression" => node.child_by_field_name("target"),
            "nil_coalescing_expression" => swift_or_empty(node),
            "tuple_expression" if named_child_count(Some(node)) == 1 => node.named_child(0),
            _ => None,
        };
        if let Some(inner) = inner {
            return Some(swift_receiver(inner, src));
        }
        if let Some(chain) = chain_receiver(node, src, "target", "suffix") {
            return Some(chain);
        }
        match swift_infer(node, src)? {
            TypeSource::Explicit(t) => Some(ReceiverExpr::Cast(t.raw)),
            TypeSource::Receiver(r) => Some(r),
            TypeSource::Constructed(t) => Some(ReceiverExpr::Constructed(t)),
            TypeSource::FieldAccess { receiver, field } => {
                Some(ReceiverExpr::Field(Arc::new(receiver), field))
            }
            TypeSource::CallReturn {
                receiver,
                method,
                arg_count,
            } => Some(ReceiverExpr::call(
                receiver.map(Arc::new),
                method,
                arg_count,
            )),
            _ => None,
        }
    };
    memo_receiver(node, src, 0, parse).unwrap_or(ReceiverExpr::Unknown)
}

/// A written type; `any P` and `some P` are used as a `P`.
fn swift_type(node: Node<'_>, src: &[u8]) -> TypeRef {
    let t = node_text(node, src).trim_start_matches(':').trim();
    let bare = t.trim_end_matches(['?', '!']).trim_matches(['(', ')']);
    TypeRef::from_raw(
        (bare.strip_prefix("any "))
            .or_else(|| bare.strip_prefix("some "))
            .unwrap_or(t),
    )
}

/// The type parameters `node` (`<S: Store>`, `where S: Store`) bounds, each with its bound.
fn swift_bounds(node: Node<'_>, src: &[u8]) -> Vec<(String, TypeRef)> {
    (named(node).into_iter())
        .flat_map(|c| match c.kind() {
            "type_constraint" => named(c),
            _ => vec![c],
        })
        .filter_map(|c| {
            let bound = c.child_by_field_name("name")?;
            let name = c.named_child(0).filter(|n| n.id() != bound.id())?;
            Some((node_text(name, src).to_string(), swift_type(bound, src)))
        })
        .collect()
}

/// Records the type parameters and associated types of the declaration `node`.
fn swift_type_params(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let mut lists: Vec<Node<'_>> = named(node);
    let mut declared: Vec<Node<'_>> = (lists.iter())
        .filter(|l| l.kind() == "protocol_body")
        .flat_map(|l| named(*l))
        .filter(|m| m.kind() == "associatedtype_declaration")
        .collect();
    lists.retain(|l| matches!(l.kind(), "type_parameters" | "type_constraints"));
    let bounds: Vec<_> = lists.iter().flat_map(|l| swift_bounds(*l, src)).collect();
    declared.extend(lists.iter().flat_map(|l| named(*l)));
    declared.retain(|p| p.kind() != "type_constraint" && p.kind() != "where_keyword");
    let mut names: Vec<(&str, usize)> = (declared.iter())
        .filter_map(|p| Some((node_text(p.named_child(0)?, src), p.start_byte())))
        .collect();
    // `extension Box where Elem: Conn`: declared elsewhere, bounded here.
    let known: Vec<&str> = names.iter().map(|(n, _)| *n).collect();
    let more = (bounds.iter()).filter(|(n, _)| !known.contains(&n.as_str()));
    names.extend(more.map(|(n, _)| (n.as_str(), node.start_byte())));
    for (name, at) in names {
        let own = declared
            .iter()
            .find(|p| p.kind() == "associatedtype_declaration" && p.start_byte() == at);
        let bound = (bounds
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, t)| t.raw.clone()))
        .or_else(|| Some(node_text(own?.named_child(1)?, src).to_string()));
        let scope = Some((node.start_byte(), node.end_byte()));
        let param = (name.to_string(), bound.unwrap_or_default(), at, scope);
        facts.generics.type_params.push(param);
    }
}

/// `case .paid(let x)`, `case R.paid(let x)`, whose name stands right in the pattern or the
/// condition; a case without values is found as a member read (`.none`).
fn swift_cases(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    let is = |n: Option<Node<'_>>, kind: &str| n.is_some_and(|n| n.kind() == kind);
    for name in named(node) {
        if is(name.prev_sibling(), ".") && is(name.next_sibling(), "(") {
            let mut call = plain_call(name, src, cur_type, cur_sym, name);
            let of = name.prev_sibling().and_then(|dot| dot.prev_sibling());
            call.receiver = Some(match of.filter(|t| t.kind() == "user_type") {
                Some(t) => ReceiverExpr::Ident(normalize_type_name(node_text(t, src))),
                None => (swift_matched(name, src))
                    .filter(|of| swift_declared(of, src, cur_type, cur_sym, facts))
                    .map_or(ReceiverExpr::Implicit, |of| swift_receiver(of, src)),
            });
            facts.calls.push(call);
        }
    }
}

/// What the case `name` of a pattern is compared with: `e` in `switch e { case .x(let y): .. }`
/// and `if case .x(let y) = e`; none for a case inside another one's values.
fn swift_matched<'t>(name: Node<'t>, src: &[u8]) -> Option<Node<'t>> {
    let around = name.parent()?;
    if around.kind() == "pattern" {
        let pattern = around.parent().filter(|p| p.kind() == "switch_pattern")?;
        return pattern.parent()?.parent()?.child_by_field_name("expr");
    }
    let mut next = name.next_sibling()?;
    while node_text(next, src) != "=" {
        next = next.next_sibling()?;
    }
    next.next_named_sibling()
}

/// Whether the file writes the type of the value `of`: `self`, a parameter or local, a property.
fn swift_declared(
    of: &Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &FileFacts,
) -> bool {
    if of.kind() == "self_expression" {
        return cur_type.is_some();
    }
    let name = node_text(*of, src);
    let sym = cur_sym.and_then(|i| facts.symbols.get(i));
    let locals = sym.map_or(&[][..], |s| &s.locals);
    if let Some(l) = locals.iter().rev().find(|l| l.name == name) {
        return matches!(l.source, TypeSource::Explicit(_));
    }
    (sym.iter().flat_map(|s| &s.params)).any(|p| p.name == name && p.type_ref.is_some())
        || (facts
            .types
            .iter()
            .filter(|t| Some(t.name.as_str()) == cur_type))
        .flat_map(|t| &t.fields)
        .any(|f| f.name == name && f.type_ref.is_some())
}

/// The names pattern `node` binds: `let x`, `(a, b)` and `let .f(x)` where `binds` or a `let`
/// says so; the case name of `.f(..)` and a compared expression are none.
fn swift_bound(node: Node<'_>, binds: bool) -> Vec<Node<'_>> {
    if let Some(n) = node.child_by_field_name("bound_identifier") {
        return vec![n];
    }
    let kids = named(node);
    let binds = binds || kids.iter().any(|k| k.kind() == "value_binding_pattern");
    if binds
        && node
            .child(0)
            .is_some_and(|k| k.kind() == "simple_identifier")
    {
        return kids.into_iter().take(1).collect();
    }
    (kids.into_iter())
        .filter(|k| k.kind() == "pattern")
        .flat_map(|k| swift_bound(k, binds))
        .collect()
}

/// Binds `names` from byte `at` to the end of `scope`: one of unknown type still hides a
/// property of its name.
fn swift_bind(
    facts: &mut FileFacts,
    cur_sym: Option<usize>,
    names: &[Node<'_>],
    source: Option<TypeSource>,
    at: usize,
    scope: Span,
    src: &[u8],
) {
    let Some(sym) = cur_sym.and_then(|i| facts.symbols.get_mut(i)) else {
        return;
    };
    let source = source.filter(|_| names.len() == 1);
    let [first, ..] = names else {
        return;
    };
    // `guard let x = x`: what `x` means without the binding.
    if matches!(&source, Some(TypeSource::Alias(n)) if n == node_text(*first, src)) {
        return;
    }
    for n in names {
        sym.locals.push(LocalBinding::new(
            node_text(*n, src),
            at,
            scope,
            source.clone().unwrap_or(TypeSource::Opaque),
        ));
    }
}

/// The names the conditions of an `if`, `while` or `guard` bind, each from the end of its value:
/// up to the `else`, or for a `guard` past it. `if let x` is the outer `x`, unwrapped.
fn swift_conditions(node: Node<'_>, src: &[u8], cur_sym: Option<usize>, facts: &mut FileFacts) {
    let kids: Vec<Node<'_>> = {
        let mut c = node.walk();
        node.children(&mut c).collect()
    };
    let guard = node.kind() == "guard_statement";
    let own = Span {
        end_byte: (kids.iter().find(|k| k.kind() == "else"))
            .map_or(node.end_byte(), |e| e.start_byte()),
        ..node_span(node)
    };
    let (mut names, mut binds, mut plain, mut ty) = (Vec::new(), false, true, None);
    for (i, k) in kids.iter().enumerate() {
        match k.kind() {
            "case" => (binds, plain) = (false, false),
            "value_binding_pattern" => binds = true,
            "simple_identifier"
                if node.field_name_for_child(i as u32) == Some("bound_identifier") =>
            {
                names.push(*k);
            }
            "pattern" => {
                names.extend(swift_bound(*k, binds));
                plain = false;
            }
            "type_annotation" => ty = Some(TypeSource::Explicit(swift_type(*k, src))),
            "=" => {
                let Some(v) = kids.get(i + 1) else { break };
                let source = ty.take().or_else(|| swift_infer(*v, src)).filter(|_| plain);
                let end = v.end_byte();
                swift_bind(facts, cur_sym, &names, source.clone(), end, own, src);
                if guard {
                    let (at, scope) = (node.end_byte(), find_enclosing_scope(node));
                    swift_bind(facts, cur_sym, &names, source, at, scope, src);
                }
                (binds, plain) = (false, true);
                names.clear();
            }
            "," => names.clear(),
            _ => {}
        }
    }
}

fn swift_infer(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    // `try Storage()` / `await Storage.make()` have the type of the wrapped call.
    if matches!(node.kind(), "try_expression" | "await_expression") {
        return swift_infer(node.child_by_field_name("expr")?, src);
    }
    if node.kind() == "simple_identifier" {
        return Some(TypeSource::Alias(node_text(node, src).to_string()));
    }
    if node.kind() == "navigation_expression" {
        let suffix = node.child_by_field_name("suffix")?;
        return Some(TypeSource::field(
            swift_receiver(node.child_by_field_name("target")?, src),
            node_text(suffix, src).trim_start_matches('.'),
        ));
    }
    // `x as? T`: a `T`.
    if node.kind() == "as_expression" {
        let ty = node.child_by_field_name("name")?;
        return Some(TypeSource::Explicit(swift_type(ty, src)));
    }
    // `Foo<Int>()`
    if node.kind() == "constructor_expression" {
        let ty = node.child_by_field_name("constructed_type")?;
        return Some(TypeSource::Constructed(node_text(ty, src).to_string()));
    }
    // `items[0]` parses as a call.
    if node.kind() == "call_expression"
        && let Some(args) = node.named_child(1)
        && node_text(args, src).starts_with('[')
    {
        // `items[1...]` is a part of the collection.
        if node_text(args, src).contains("..") {
            return None;
        }
        let of = swift_receiver(node.named_child(0)?, src);
        return Some(TypeSource::Receiver(ReceiverExpr::Element(Arc::new(of))));
    }
    // `Storage.create(5)`: the return type of a call on a receiver.
    if node.kind() == "call_expression"
        && let Some(nav) = node.named_child(0)
        && nav.kind() == "navigation_expression"
        && let (Some(obj), Some(suf)) = (
            nav.child_by_field_name("target"),
            nav.child_by_field_name("suffix"),
        )
    {
        // `Ed.Store()`: a type named through its outer one.
        let name = node_text(suf, src).trim_start_matches('.');
        if name.starts_with(char::is_uppercase) {
            return Some(TypeSource::Constructed(node_text(nav, src).to_string()));
        }
        return Some(TypeSource::call(Some(swift_receiver(obj, src)), name, 0));
    }
    if node.kind() == "call_expression"
        && let Some(first) = node.named_child(0)
        && first.kind() == "simple_identifier"
    {
        let name = node_text(first, src);
        if name.chars().next().is_some_and(|c| c.is_uppercase()) {
            return Some(TypeSource::Constructed(name.to_string()));
        }
        return Some(TypeSource::call(None, name, 0));
    }
    None
}

// --- Dart ---

/// Iterable methods whose closure takes an element (`xs.forEach((x) => ..)`).
const DART_ELEMENT_METHODS: &[&str] = &[
    "forEach",
    "map",
    "where",
    "any",
    "every",
    "firstWhere",
    "lastWhere",
    "singleWhere",
    "expand",
    "takeWhile",
    "skipWhile",
];

pub(super) fn walk_dart(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "class_declaration"
        | "mixin_declaration"
        | "enum_declaration"
        | "extension_type_declaration" => {
            let Some(mut n) = node.child_by_field_name("name") else {
                return;
            };
            // `extension type Id._(int value)`: the constructor's name stands behind.
            if n.kind() == "extension_type_name" {
                n = n.named_child(0).unwrap_or(n);
            }
            let tname = node_text(n, src).to_string();
            let mut types = Vec::new();
            for ch in named(node) {
                match ch.kind() {
                    // `extends A with M, N` / `implements I`: every named type is a supertype.
                    "superclass" | "interfaces" => {
                        for sub in named(ch) {
                            match sub.kind() {
                                "type" => types.push(sub),
                                "mixins" => types
                                    .extend(named(sub).into_iter().filter(|t| t.kind() == "type")),
                                _ => {}
                            }
                        }
                    }
                    // `mixin M on T`: the classes it applies to are `T`s.
                    "type" => types.push(ch),
                    _ => {}
                }
            }
            let mut supertypes = Vec::new();
            for t in types {
                let text = node_text(t, src);
                let norm = normalize_type_name(text);
                // `extends Repo<Foo>`: an inherited method returning `T` returns `Foo`.
                let args = text
                    .split_once('<')
                    .and_then(|(_, r)| r.trim_end().strip_suffix('>'))
                    .map(|a| {
                        split_top_level(a, ',')
                            .into_iter()
                            .map(|s| s.trim().to_string())
                    });
                (facts.generics.supers).push((
                    tname.clone(),
                    norm.clone(),
                    args.into_iter().flatten().collect(),
                ));
                if !norm.is_empty() && !supertypes.contains(&norm) {
                    supertypes.push(norm);
                }
            }
            if let Some(tp) = node.child_by_field_name("type_parameters") {
                let ps = (named(tp).into_iter())
                    .filter_map(|p| p.child_by_field_name("name"))
                    .map(|p| node_text(p, src).to_string())
                    .collect();
                facts.generics.params.push((tname.clone(), ps));
            }
            let mut fields = Vec::new();
            if let Some(body) = node.child_by_field_name("body") {
                for member in named(body) {
                    // Enum constants are static fields of the enum (`Color.red.paint()`).
                    if member.kind() == "enum_entry"
                        && let Some(en) = member.child_by_field_name("name")
                    {
                        fields.push(FieldDef::new(
                            node_text(en, src),
                            Some(TypeRef::from_raw(&tname)),
                            node_span(member),
                        ));
                        continue;
                    }
                    let decl = (named(member).into_iter()).find(|k| k.kind() != "annotation");
                    if let Some(decl) = decl {
                        dart_fields(decl, src, &mut fields);
                    }
                }
            }
            // `extension type Id(int value)`: a field of its own.
            if let Some(rep) = node.child_by_field_name("representation")
                && let Some(n) = rep.child_by_field_name("name")
            {
                let ty = rep.child_by_field_name("type");
                fields.push(FieldDef::new(
                    node_text(n, src),
                    ty.map(|t| TypeRef::from_raw(node_text(t, src))),
                    node_span(rep),
                ));
            }
            facts.types.push(TypeDef {
                name: tname.clone(),
                kind: match node.kind() {
                    "mixin_declaration" => TypeKind::Trait,
                    "enum_declaration" => TypeKind::Enum,
                    _ => TypeKind::Class,
                },
                supertypes,
                fields,
                span: node_span(node),
                ..Default::default()
            });
            if let Some(body) = node.child_by_field_name("body") {
                walk_dart(body, src, Some(&tname), None, facts);
            }
            return;
        }
        "extension_declaration" => {
            // `extension E on T { .. }`: members of `T` that `E` declares (as C# extension
            // methods are); a bare call in the body is on `this`, a `T`.
            let on =
                (node.child_by_field_name("class")).map(|t| normalize_type_name(node_text(t, src)));
            let ext = (node.child_by_field_name("name")).map(|n| node_text(n, src).to_string());
            if let Some(name) = &ext {
                facts.types.push(TypeDef {
                    name: name.clone(),
                    kind: TypeKind::Class,
                    span: node_span(node),
                    ..Default::default()
                });
            }
            let written = (node.child_by_field_name("class"))
                .and_then(|t| node_text(t, src).split(['<', '?']).next());
            if let (Some(on), Some(body)) = (on, node.child_by_field_name("body")) {
                let from = facts.symbols.len();
                walk_dart(body, src, Some(&on), None, facts);
                for s in facts.symbols.iter_mut().skip(from) {
                    s.trait_name = ext.clone();
                    s.decl.written_on = written.map(str::to_string);
                }
            }
            return;
        }
        "type_alias" => {
            let name = named(node)
                .into_iter()
                .find(|k| k.kind() == "type_identifier");
            facts.types.extend(name.map(|n| TypeDef {
                name: node_text(n, src).to_string(),
                kind: TypeKind::TypeAlias,
                span: node_span(node),
                ..Default::default()
            }));
        }
        "import_specification" | "library_export" | "part_directive" | "part_of_directive" => {
            dart_directive(node, src, facts);
            return;
        }
        // A top-level variable or getter, its type unknown too: it hides an inherited member
        // from a bare call.
        "top_level_variable_declaration" | "getter_declaration" if cur_type.is_none() => {
            let mut vars = Vec::new();
            dart_fields(node, src, &mut vars);
            // The symbol of a getter; one of a variable holds its initializer's closures.
            let mut sym = dart_symbol(node, src, None, facts);
            if sym.is_none() && !vars.is_empty() {
                sym = Some(facts.symbols.len());
                facts.symbols.extend(vars.iter().map(|v| SymbolDef {
                    name: v.name.clone(),
                    kind: SymbolKind::Variable,
                    return_type: v.type_ref.clone(),
                    signature: compact_signature(src, node, None),
                    span: node_span(node),
                    ..Default::default()
                }));
            }
            for v in vars {
                let source = match (v.type_ref, v.init) {
                    (Some(t), _) => TypeSource::Explicit(t),
                    (None, Some(s)) => s,
                    (None, None) => TypeSource::Opaque,
                };
                facts.top_locals.push(LocalBinding::new(
                    v.name,
                    v.span.start_byte,
                    node_span(node.parent().unwrap_or(node)),
                    source,
                ));
            }
            for ch in named(node) {
                walk_dart(ch, src, cur_type, sym, facts);
            }
            return;
        }
        "method_declaration" | "function_declaration" | "setter_declaration" | "declaration" => {
            if let Some(sym_idx) = dart_symbol(node, src, cur_type, facts) {
                for ch in named(node) {
                    walk_dart(ch, src, cur_type, Some(sym_idx), facts);
                }
                return;
            }
        }
        // A local function is a local of unknown type: it hides a member of its name.
        "local_function_declaration" => {
            let n = (named(node)
                .into_iter()
                .find(|k| k.kind() == "function_signature"))
            .and_then(|s| s.child_by_field_name("name"));
            if let (Some(n), Some(sym)) = (n, cur_sym.and_then(|i| facts.symbols.get_mut(i))) {
                sym.locals.push(LocalBinding::new(
                    node_text(n, src),
                    node.start_byte(),
                    find_enclosing_scope(node),
                    TypeSource::Opaque,
                ));
            }
        }
        "local_variable_declaration" => {
            if let Some(sym_idx) = cur_sym {
                for ch in named(node) {
                    // `Order? f = Order();`: the written type wins over the initializer; with
                    // neither known the local still hides a member of its name.
                    let declared = named(ch).into_iter().find(|t| t.kind() == "type");
                    if ch.kind() == "initialized_variable_declaration"
                        && let Some(n) = ch.child_by_field_name("name")
                        && let Some(s) = declared
                            .map(|t| {
                                dart_type(t, src).map_or(TypeSource::Opaque, TypeSource::Explicit)
                            })
                            .or_else(|| {
                                ch.child_by_field_name("value")
                                    .and_then(|val| dart_infer(val, src))
                            })
                            .or(Some(TypeSource::Opaque))
                        && let Some(sym) = facts.symbols.get_mut(sym_idx)
                    {
                        sym.locals.push(LocalBinding::new(
                            node_text(n, src),
                            ch.start_byte(),
                            find_enclosing_scope(node),
                            s,
                        ));
                    }
                }
            }
        }
        "for_statement" => {
            // `for (final x in xs)`: an element of `xs`, unless a type is written.
            if let (Some(i), Some(n), Some(v)) = (
                cur_sym,
                node.child_by_field_name("name"),
                node.child_by_field_name("value"),
            ) {
                let source = match named(node).into_iter().find(|t| t.kind() == "type") {
                    Some(t) => Some(TypeSource::Explicit(TypeRef::from_raw(node_text(t, src)))),
                    None => dart_recv(v, src).map(TypeSource::ElementOf),
                };
                if let (Some(source), Some(sym)) = (source, facts.symbols.get_mut(i)) {
                    sym.locals.push(LocalBinding::new(
                        node_text(n, src),
                        n.start_byte(),
                        node_span(node),
                        source,
                    ));
                }
            }
        }
        // `if (y is T) ..`: a local or parameter `y` is a `T` in the branch (Dart promotes no
        // public field), unless the branch assigns `y`. A `y` of a written type is promoted
        // only to a subtype of it (the rules decide); `is!` promotes the branch to nothing.
        "if_statement" => {
            let test = (node.child_by_field_name("condition"))
                .filter(|c| c.kind() == "type_test_expression");
            let name = test
                .and_then(|t| t.named_child(0))
                .filter(|n| n.kind() == "identifier");
            let tt = test.and_then(|t| named(t).into_iter().find(|k| k.kind() == "type_test"));
            let negated = tt.is_some_and(|t| {
                (named(t).into_iter())
                    .any(|k| k.kind() == "is_operator" && node_text(k, src) != "is")
            });
            let ty = tt.and_then(|t| named(t).into_iter().find(|k| k.kind() == "type"));
            let then = node.child_by_field_name("consequence");
            if let (Some(n), Some(ty), Some(then)) = (name.filter(|_| !negated), ty, then)
                && let n = node_text(n, src)
                && !dart_assigns(then, n, src)
                && let Some(sym) = cur_sym.and_then(|i| facts.symbols.get_mut(i))
            {
                let at = then.start_byte();
                // `None`: no such variable; `Some(None)`: one of no written type (`dynamic`).
                let written: Option<Option<&str>> = (sym.locals.iter().rev())
                    .find(|l| l.name == n && l.decl_byte < at && at <= l.scope_span.end_byte)
                    .map(|l| match &l.source {
                        TypeSource::Explicit(t) => Some(t.raw.as_str()),
                        _ => Some(""),
                    })
                    .or_else(|| {
                        (sym.params.iter().find(|p| p.name == n))
                            .map(|p| p.type_ref.as_ref().map(|t| t.raw.as_str()))
                    });
                let t = TypeRef::from_raw(node_text(ty, src));
                let source = match written {
                    None => None,
                    Some(None | Some("dynamic" | "Object" | "Object?")) => {
                        Some(TypeSource::Explicit(t))
                    }
                    Some(Some(_)) => Some(TypeSource::Promoted(t)),
                };
                if let Some(source) = source {
                    sym.locals
                        .push(LocalBinding::new(n, at, node_span(then), source));
                }
            }
        }
        "function_expression" => {
            if let Some(sym) = cur_sym.and_then(|i| facts.symbols.get_mut(i)) {
                sym.locals.extend(dart_closure_params(node, src));
            }
        }
        "call_expression" => {
            if let Some(func) = dart_callee(node) {
                if matches!(
                    func.kind(),
                    "member_expression" | "null_aware_member_expression"
                ) && let Some(prop) = func.child_by_field_name("property")
                {
                    facts.calls.push(CallSite {
                        receiver: dart_object(func, src),
                        args: node
                            .child_by_field_name("arguments")
                            .map(|a| ident_args(a, src))
                            .unwrap_or_default(),
                        ..CallSite::new(
                            node_text(prop, src),
                            cur_type,
                            cur_sym,
                            prop.start_position().row + 1,
                            node.start_byte(),
                        )
                    });
                } else if func.kind() == "identifier" {
                    // Inside a class a bare `save()` is an implicit `this.save()`, unless the
                    // lexical scope has a `save` (the rules decide, knowing the imports).
                    let mut call = plain_call(func, src, cur_type, cur_sym, node);
                    call.receiver = cur_type.map(|_| ReceiverExpr::This);
                    facts.calls.push(call);
                }
            }
        }
        // `const X(..)`, `new X.named(..)`: the call `X(..)`, `X.named(..)` without the keyword.
        "const_object_expression" | "new_expression" => {
            if let Some(t) = node.child_by_field_name("type") {
                let mut path: Vec<Node<'_>> = named(t);
                path.extend(node.child_by_field_name("constructor"));
                path.retain(|k| matches!(k.kind(), "type_identifier" | "identifier"));
                if let Some(last) = path.pop() {
                    let mut call = plain_call(last, src, cur_type, cur_sym, node);
                    let of: Vec<String> = path
                        .iter()
                        .map(|k| node_text(*k, src).to_string())
                        .collect();
                    call.receiver = match of.as_slice() {
                        [] => None,
                        [one] => Some(ReceiverExpr::Ident(one.clone())),
                        _ => Some(ReceiverExpr::FieldChain(of)),
                    };
                    let args = node.child_by_field_name("arguments");
                    call.args = args.map(|a| ident_args(a, src)).unwrap_or_default();
                    facts.calls.push(call);
                }
            }
        }
        "cascade" => {
            // `a..b()..c()`: every section is called on `a`; `..b().c()` calls `c` on `b()`.
            let target = node.named_child(0).and_then(|t| dart_recv(t, src));
            for sec in named(node)
                .into_iter()
                .filter(|s| s.kind() == "cascade_section")
            {
                for cc in named(sec) {
                    dart_cascade_call(cc, target.clone(), src, cur_type, cur_sym, facts);
                }
            }
        }
        _ => {}
    }
    for ch in named(node) {
        walk_dart(ch, src, cur_type, cur_sym, facts);
    }
}

/// The fields a class member `decl` declares into `out`, untyped ones with their value if its
/// type is known, and getters (read like fields: `repo.current.save()`).
fn dart_fields(decl: Node<'_>, src: &[u8], out: &mut Vec<FieldDef>) {
    if let Some(g) = dart_signature(decl).filter(|s| s.kind() == "getter_signature") {
        if let Some(name) = g.child_by_field_name("name") {
            out.push(FieldDef::new(
                node_text(name, src),
                (g.child_by_field_name("return_type"))
                    .map(|t| TypeRef::from_raw(node_text(t, src))),
                node_span(decl),
            ));
        }
        return;
    }
    let kids = named(decl);
    let ty = kids.iter().find(|k| k.kind() == "type");
    // `final store = Storage();`, `static final s = Storage();`: typed by the value.
    let lists = kids.iter().filter(|k| {
        matches!(
            k.kind(),
            "initialized_identifier_list" | "static_final_declaration_list"
        )
    });
    for id in lists.flat_map(|l| named(*l)) {
        if let Some(name) = id.child_by_field_name("name") {
            let type_ref = ty.map(|t| TypeRef::from_raw(node_text(*t, src)));
            let init = (id.child_by_field_name("value"))
                .filter(|_| type_ref.is_none())
                .and_then(|v| dart_infer(v, src));
            out.push(FieldDef {
                written: None,
                init,
                name: node_text(name, src).to_string(),
                type_ref,
                span: node_span(id),
            });
        }
    }
}

/// Whether code `node` assigns variable `n` (`n = ..`, `n ??= ..`).
fn dart_assigns(node: Node<'_>, n: &str, src: &[u8]) -> bool {
    let left = (node.kind() == "assignment_expression")
        .then(|| node.child_by_field_name("left"))
        .flatten();
    left.is_some_and(|l| node_text(l, src) == n)
        || named(node).into_iter().any(|c| dart_assigns(c, n, src))
}

/// The signature of a method, function or bodyless member declaration.
fn dart_signature(node: Node<'_>) -> Option<Node<'_>> {
    let sig = match node.kind() {
        "declaration" => named(node)
            .into_iter()
            .find(|k| k.kind().ends_with("_signature"))?,
        "method_declaration"
        | "function_declaration"
        | "getter_declaration"
        | "setter_declaration" => node.child_by_field_name("signature")?,
        _ => return None,
    };
    match sig.kind() {
        "method_signature" => sig.named_child(0),
        _ => Some(sig),
    }
}

/// Records the symbol `node` declares (a function, method, getter, setter, constructor or an
/// abstract member), returning its index.
fn dart_symbol(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    facts: &mut FileFacts,
) -> Option<usize> {
    let fsig = dart_signature(node)?;
    // `A.named(..)`, `factory A.make()`: a named constructor is named by its last identifier
    // and returns its class; an unnamed one keeps the class's name.
    let ctor = fsig.kind().contains("constructor_signature");
    let mut nc = fsig.walk();
    let names: Vec<Node<'_>> = (fsig.children_by_field_name("name", &mut nc))
        .filter(|n| n.kind() == "identifier")
        .collect();
    let n = match (ctor, names.as_slice()) {
        (true, [_, last, ..]) => *last,
        _ => fsig.child_by_field_name("name")?,
    };
    let body = node.child_by_field_name("body");
    let mut params = Vec::new();
    if let Some(pl) = dart_param_list(fsig) {
        dart_params(pl, src, &mut params);
    }
    let return_type = match (ctor, cur_type) {
        (true, Some(t)) => Some(TypeRef::from_raw(t)),
        _ => (fsig.child_by_field_name("return_type"))
            .filter(|t| node_text(*t, src) != "dynamic")
            .map(|t| TypeRef::from_raw(node_text(t, src))),
    };
    let sym_idx = facts.symbols.len();
    facts.symbols.push(SymbolDef {
        name: node_text(n, src).to_string(),
        owner_type: cur_type.map(str::to_string),
        // An accessor is read and written like a field, never called.
        kind: match fsig.kind() {
            "getter_signature" | "setter_signature" => SymbolKind::Variable,
            _ => SymbolKind::function(cur_type.is_some()),
        },
        params,
        return_type,
        signature: compact_signature(src, node, body.map(|b| b.start_byte())),
        span: node_span(node),
        ..Default::default()
    });
    Some(sym_idx)
}

/// The parameter list; `f<T>(T x)` has its type parameters under the same field.
fn dart_param_list(node: Node<'_>) -> Option<Node<'_>> {
    let mut c = node.walk();
    (node.children_by_field_name("parameters", &mut c)).find(|p| p.kind() != "type_parameters")
}

/// The written type `t` of a variable: a type parameter in scope is its bound, or not known.
fn dart_type(t: Node<'_>, src: &[u8]) -> Option<TypeRef> {
    let name = node_text(t, src).trim_end_matches('?');
    let mut up = t.parent().filter(|_| name.chars().all(is_ident));
    while let Some(n) = up {
        let mut c = n.walk();
        let of_fn = dart_signature(n).into_iter().flat_map(named);
        let own = n
            .child_by_field_name("type_parameters")
            .into_iter()
            .chain(of_fn);
        let param = (own.chain(n.children_by_field_name("parameters", &mut c)))
            .filter(|k| k.kind() == "type_parameters")
            .flat_map(named)
            .find(|p| {
                p.child_by_field_name("name")
                    .is_some_and(|n| node_text(n, src) == name)
            });
        if let Some(p) = param {
            let bound = named(p).into_iter().find(|k| k.kind() == "type")?;
            return Some(TypeRef::from_raw(node_text(bound, src)));
        }
        up = n.parent();
    }
    Some(TypeRef::from_raw(node_text(t, src)))
}

/// `context.read<T>()`: provider, bloc and Riverpod look `T` up by type; the rules read the call
/// itself where the repository declares a generic method of that name.
// shortcut: by name, `read`, `watch` and `Provider.of` only; other generic calls need a declaration.
fn dart_lookup(call: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let f = call
        .child_by_field_name("function")
        .filter(|f| f.kind() == "instantiation_expression")?;
    let args = named(f.child_by_field_name("type_arguments")?);
    let f = f.child_by_field_name("function")?;
    let method = node_text(f.child_by_field_name("property")?, src);
    let receiver = dart_object(f, src);
    let by_type = match method {
        "read" | "watch" => true,
        // `ModalRoute.of<T>(context)` gives a `ModalRoute<T>`.
        "of" => (f.child_by_field_name("object"))
            .is_some_and(|o| node_text(o, src).ends_with("Provider")),
        _ => false,
    };
    let [class] = args[..] else {
        return None;
    };
    by_type.then(|| ReceiverExpr::Lookup {
        receiver: receiver.map(Arc::new),
        method: method.to_string(),
        arg_count: named_child_count(call.child_by_field_name("arguments")),
        class: node_text(class, src).to_string(),
    })
}

/// Typed and untyped parameters, the optional `[..]` and named `{..}` ones included; a
/// `this.f` parameter is the field itself, left to the field.
fn dart_params(list: Node<'_>, src: &[u8], out: &mut Vec<ParamDef>) {
    for p in named(list) {
        match p.kind() {
            "formal_parameter" => {
                // A closure's untyped `(o)` leaves its name unnamed.
                let pn = (p.child_by_field_name("name"))
                    .or_else(|| p.named_child(0).filter(|c| c.kind() == "identifier"));
                let Some(pn) = pn else {
                    continue;
                };
                out.push(ParamDef {
                    name: node_text(pn, src).to_string(),
                    type_ref: (p.named_child(0).filter(|c| c.kind() == "type"))
                        .filter(|t| node_text(*t, src).trim_end_matches('?') != "dynamic")
                        .and_then(|t| dart_type(t, src)),
                    ..Default::default()
                });
            }
            "optional_formal_parameters" => {
                let from = out.len();
                dart_params(p, src, out);
                // shortcut: a `required` one counts as optional; read it if arity must be exact.
                out[from..].iter_mut().for_each(|p| p.is_optional = true);
            }
            "ERROR" => dart_params(p, src, out),
            _ => {}
        }
    }
}

/// A closure's parameters; an untyped one nothing types still hides outer names (a top-level
/// getter `context`).
fn dart_closure_params(lambda: Node<'_>, src: &[u8]) -> Vec<LocalBinding> {
    let mut out = dart_closure_typed(lambda, src);
    let mut params = Vec::new();
    if let Some(pl) = dart_param_list(lambda) {
        dart_params(pl, src, &mut params);
    }
    for p in params {
        if !out.iter().any(|l| l.name == p.name) {
            out.push(bound_in(lambda, p.name, TypeSource::Opaque));
        }
    }
    out
}

/// A closure's typed parameters: a written type, else an element of the receiver of an iterating
/// call (`xs.forEach((x) => ..)`), else the callee's declared callback parameter.
fn dart_closure_typed(lambda: Node<'_>, src: &[u8]) -> Vec<LocalBinding> {
    let mut params = Vec::new();
    if let Some(pl) = dart_param_list(lambda) {
        dart_params(pl, src, &mut params);
    }
    // By position, a typed parameter's left empty: the callee's callback type numbers them so.
    let names: Vec<String> = (params.iter())
        .map(|p| match p.type_ref {
            Some(_) => String::new(),
            None => p.name.clone(),
        })
        .collect();
    let count = params.len();
    let mut out: Vec<LocalBinding> = (params.into_iter())
        .filter_map(|p| Some(bound_in(lambda, p.name, TypeSource::Explicit(p.type_ref?))))
        .collect();
    // The call the closure is an argument of.
    let Some(args) = lambda.parent().filter(|a| a.kind() == "arguments") else {
        return out;
    };
    let Some(call) = args.parent().filter(|c| c.kind() == "call_expression") else {
        return out;
    };
    let arg_index = named(args)
        .iter()
        .position(|a| a.id() == lambda.id())
        .unwrap_or(0);
    let Some(func) = dart_callee(call) else {
        return out;
    };
    let (receiver, method) = match func.kind() {
        "member_expression" | "null_aware_member_expression" => (
            dart_object(func, src),
            func.child_by_field_name("property")
                .map(|p| node_text(p, src)),
        ),
        "identifier" => (None, Some(node_text(func, src))),
        _ => (None, None),
    };
    let Some(method) = method else {
        return out;
    };
    // `m.forEach((k, v) => ..)` takes a map's key and value (the rules read the receiver's two
    // type arguments); a closure of another arity takes no element.
    let map_pair = count == 2 && matches!(method, "forEach" | "map");
    match receiver.as_ref() {
        Some(r) if DART_ELEMENT_METHODS.contains(&method) && !map_pair => {
            let one = names.first().filter(|p| count == 1 && !p.is_empty());
            out.extend(one.map(|p| LocalBinding {
                name: p.clone(),
                decl_byte: lambda.start_byte(),
                scope_span: node_span(lambda),
                source: TypeSource::ElementOf(r.clone()),
            }));
        }
        _ => out.extend(callback_param_locals(
            receiver.as_ref(),
            method,
            named_child_count(Some(args)),
            arg_index,
            lambda,
            &names,
        )),
    }
    out
}

/// The type source of a value.
fn dart_infer(val: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    let val = unwrap_parens(val);
    match val.kind() {
        // `Order()..add(x)` is the order; `x!` is `x`.
        "cascade" | "null_assertion_expression" => dart_infer(val.named_child(0)?, src),
        // `await f()`: what the future completes with; the type functions see through
        // `Future<T>` as a wrapper, so the operand's type is it.
        "unary_expression" => {
            let a = val
                .named_child(0)
                .filter(|a| a.kind() == "await_expression")?;
            dart_recv(a.named_child(0)?, src).map(TypeSource::Receiver)
        }
        // `new Order()`, `const Order()`.
        "new_expression" | "const_object_expression" | "call_expression" => {
            dart_recv(val, src)?.value()
        }
        "type_cast_expression" => {
            let t = named(val).into_iter().find(|k| k.kind() == "type_cast")?;
            let t = named(t).into_iter().find(|k| k.kind() == "type")?;
            Some(TypeSource::Explicit(TypeRef::from_raw(node_text(t, src))))
        }
        "identifier" => Some(TypeSource::Alias(node_text(val, src).to_string())),
        "member_expression" | "null_aware_member_expression" => Some(TypeSource::field(
            dart_object(val, src)?,
            node_text(val.child_by_field_name("property")?, src),
        )),
        _ => None,
    }
}

/// The receiver of member access `m` (`o.f`, `o?.f`): its object, `this` and `super` included.
fn dart_object(m: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    match m.child_by_field_name("object") {
        Some(o) => dart_recv(o, src),
        // `this.f` and `super.f` leave the keyword unnamed.
        None => match m.child(0).map(|k| k.kind()) {
            Some("this") => Some(ReceiverExpr::This),
            Some("super") => Some(ReceiverExpr::Ident("super".to_string())),
            _ => None,
        },
    }
}

/// A call's receiver: a name chain, past `x!`, `(x)` and `await`, a cast, a construction, a
/// call's result (`A.named().run()`) or an element (`m[k]`).
fn dart_recv(n: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    memo_receiver(n, src, 0, || dart_recv_uncached(n, src))
}

fn dart_recv_uncached(n: Node<'_>, src: &[u8]) -> Option<ReceiverExpr> {
    let n = unwrap_parens(n);
    match n.kind() {
        "null_assertion_expression" | "cascade" => dart_recv(n.named_child(0)?, src),
        // `await f`: as `f` (see `dart_infer`).
        "unary_expression" => {
            let a = n
                .named_child(0)
                .filter(|a| a.kind() == "await_expression")?;
            dart_recv(a.named_child(0)?, src)
        }
        "type_cast_expression" => {
            let t = named(n).into_iter().find(|k| k.kind() == "type_cast")?;
            let t = named(t).into_iter().find(|k| k.kind() == "type")?;
            Some(ReceiverExpr::Cast(normalize_type_name(node_text(t, src))))
        }
        "new_expression" | "const_object_expression" => Some(ReceiverExpr::Constructed(
            written_type(n.child_by_field_name("type")?, src),
        )),
        "index_expression" => {
            let b = dart_recv(n.child_by_field_name("object")?, src)?;
            Some(ReceiverExpr::Element(Arc::new(b)))
        }
        "call_expression" => {
            if let Some(lookup) = dart_lookup(n, src) {
                return Some(lookup);
            }
            let f = dart_callee(n)?;
            let arg_count = named_child_count(n.child_by_field_name("arguments"));
            let (receiver, method) = match f.kind() {
                "member_expression" | "null_aware_member_expression" => {
                    (dart_object(f, src), f.child_by_field_name("property")?)
                }
                // `Foo().save()`: a construction.
                "identifier" if node_text(f, src).starts_with(char::is_uppercase) => {
                    let t = dart_constructed(n, node_text(f, src), src);
                    return Some(ReceiverExpr::Constructed(t));
                }
                "identifier" => (None, f),
                _ => return None,
            };
            Some(ReceiverExpr::call(
                receiver.map(Arc::new),
                node_text(method, src),
                arg_count,
            ))
        }
        "member_expression" | "null_aware_member_expression" => {
            let b = dart_object(n, src)?;
            let p = node_text(n.child_by_field_name("property")?, src).to_string();
            Some(match b {
                ReceiverExpr::This => ReceiverExpr::FieldChain(vec!["this".to_string(), p]),
                ReceiverExpr::Ident(i) => ReceiverExpr::FieldChain(vec![i, p]),
                ReceiverExpr::FieldChain(mut v) => {
                    v.push(p);
                    ReceiverExpr::FieldChain(v)
                }
                b => ReceiverExpr::Field(Arc::new(b), p),
            })
        }
        // `[1].m()`, `<T>[].m()`.
        "list_literal" => {
            let targs = named(n).into_iter().find(|k| k.kind() == "type_arguments");
            let targs = targs.map_or("", |a| node_text(a, src));
            Some(ReceiverExpr::Constructed(format!("List{targs}")))
        }
        "this" => Some(ReceiverExpr::This),
        // `super.m()`: the keyword is the object, an unnamed node.
        "super" => Some(ReceiverExpr::Ident("super".to_string())),
        "identifier" => Some(ReceiverExpr::Ident(node_text(n, src).to_string())),
        _ => None,
    }
}

/// One cascade section's call on `target`, innermost first; returns the section's call as a
/// receiver for the call written after it (`..e().f()`).
fn dart_cascade_call(
    cc: Node<'_>,
    target: Option<ReceiverExpr>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) -> Option<ReceiverExpr> {
    if cc.kind() != "cascade_call_expression" {
        return None;
    }
    let (recv, prop) = match cc.child_by_field_name("function") {
        Some(f) => {
            let inner = f.child_by_field_name("object")?;
            // `..b.c()`: `c` on the target's `b`.
            let r = match inner.kind() {
                "cascade_selector" => {
                    let fld = node_text(inner.named_child(0)?, src).to_string();
                    target.map(|t| match t {
                        ReceiverExpr::Ident(i) => ReceiverExpr::FieldChain(vec![i, fld]),
                        ReceiverExpr::FieldChain(mut v) => {
                            v.push(fld);
                            ReceiverExpr::FieldChain(v)
                        }
                        t => ReceiverExpr::Field(Arc::new(t), fld),
                    })
                }
                _ => dart_cascade_call(inner, target, src, cur_type, cur_sym, facts),
            };
            (r, f.child_by_field_name("property")?)
        }
        None => (target, cc.child_by_field_name("property")?),
    };
    let args = cc.child_by_field_name("arguments");
    let method = node_text(prop, src).to_string();
    facts.calls.push(CallSite {
        callee_name: method.clone(),
        receiver: recv.clone(),
        args: args.map(|a| ident_args(a, src)).unwrap_or_default(),
        enclosing_symbol: cur_sym,
        enclosing_type: cur_type.map(str::to_string),
        line: prop.start_position().row + 1,
        // At the `.` of `..b()`: a call on a value, not a bare one.
        byte_offset: prop.start_byte().saturating_sub(1),
        ..Default::default()
    });
    Some(ReceiverExpr::call(
        recv.map(Arc::new),
        method,
        named_child_count(args),
    ))
}

/// `import 'u' as p show A hide B;`, `export 'u';`, `part 'u';`, `part of 'u';` as imports:
/// `local_name` is the prefix, `*` (unprefixed), `*export`, `*part` or `*partof`;
/// `original_name` `*` or its combinators in order (`show:A,b;hide:A`); `module_path` the URI. A conditional import
/// (`import 'a.dart' if (dart.library.io) 'b.dart'`) is one import per URI.
fn dart_directive(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let mut uris = Vec::new();
    for k in named(node) {
        match k.kind() {
            "uri" => uris.push(k),
            "configurable_uri" => uris.extend(named(k).into_iter().filter(|u| u.kind() == "uri")),
            _ => {}
        }
    }
    let local_name = match node.kind() {
        "library_export" => "*export".to_string(),
        "part_directive" => "*part".to_string(),
        "part_of_directive" => "*partof".to_string(),
        _ => (node.child_by_field_name("alias"))
            .map_or("*".to_string(), |a| node_text(a, src).to_string()),
    };
    let mut combs = Vec::new();
    for c in named(node).into_iter().filter(|c| c.kind() == "combinator") {
        let ids: Vec<&str> = (named(c).into_iter())
            .filter(|i| i.kind() == "identifier")
            .map(|i| node_text(i, src))
            .collect();
        let kw = if node_text(c, src).starts_with("show") {
            "show"
        } else {
            "hide"
        };
        combs.push(format!("{kw}:{}", ids.join(",")));
    }
    let original_name = match combs.is_empty() {
        true => "*".to_string(),
        false => combs.join(";"),
    };
    // `part of old;` names its library, not its file: the session finds the file whose `part`
    // names this one.
    if uris.is_empty() && node.kind() == "part_of_directive" {
        facts
            .imports
            .push(Import::new(local_name, original_name, String::new()));
        return;
    }
    for uri in uris {
        facts.imports.push(Import::new(
            local_name.clone(),
            original_name.clone(),
            node_text(uri, src).trim_matches(|c| c == '\'' || c == '"'),
        ));
    }
}

/// The type `Foo()` or `Foo<T>()` (call `call` of `name`) constructs, its type arguments kept:
/// an inherited member returning `T` returns the argument.
fn dart_constructed(call: Node<'_>, name: &str, src: &[u8]) -> String {
    let f = call.child_by_field_name("function").map(unwrap_parens);
    let targs = (f.filter(|f| f.kind() == "instantiation_expression"))
        .and_then(|f| f.child_by_field_name("type_arguments"));
    format!("{name}{}", targs.map_or("", |a| node_text(a, src)))
}

/// Callee of a call, past `(f)` and explicit type arguments (`f<T>()`, `o.read<T>()`).
fn dart_callee(call: Node<'_>) -> Option<Node<'_>> {
    let f = unwrap_parens(call.child_by_field_name("function")?);
    if f.kind() == "instantiation_expression" {
        return f.child_by_field_name("function").map(unwrap_parens);
    }
    Some(f)
}

// --- Lua ---

pub(super) fn walk_lua(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "function_declaration" | "assignment_statement" => {
            // Assigned functions are defs only at module level: inside a body, `self.cb = function`
            // and `local cb = function` are closures whose calls belong to the enclosing function.
            if let Some((n, fn_node, stmt)) = lua_fn_def(node)
                .filter(|_| node.kind() == "function_declaration" || cur_sym.is_none())
            {
                let (owner, name) = match n.kind() {
                    "method_index_expression" => (
                        n.child_by_field_name("table")
                            .map(|t| node_text(t, src).to_string()),
                        n.child_by_field_name("method")
                            .map(|m| node_text(m, src).to_string())
                            .unwrap_or_default(),
                    ),
                    "dot_index_expression" => (
                        n.child_by_field_name("table")
                            .map(|t| node_text(t, src).to_string()),
                        n.child_by_field_name("field")
                            .map(|m| node_text(m, src).to_string())
                            .unwrap_or_default(),
                    ),
                    _ => (cur_type.map(str::to_string), node_text(n, src).to_string()),
                };
                if let Some(o) = &owner
                    && !facts.types.iter().any(|t| t.name == *o)
                {
                    facts.types.push(TypeDef {
                        name: o.clone(),
                        kind: TypeKind::Class,
                        span: node_span(stmt),
                        ..Default::default()
                    });
                }
                let body = fn_node.child_by_field_name("body");
                let sym_idx = facts.symbols.len();
                let owner_clone = owner.clone();
                facts.symbols.push(SymbolDef {
                    name,
                    owner_type: owner,
                    kind: SymbolKind::function(owner_clone.is_some()),
                    signature: compact_signature(src, stmt, body.map(|b| b.start_byte())),
                    span: node_span(stmt),
                    ..Default::default()
                });
                if let Some(b) = body {
                    walk_lua(b, src, owner_clone.as_deref(), Some(sym_idx), facts);
                }
                return;
            }
            if let Some(sym_idx) = cur_sym
                && node.kind() == "assignment_statement"
                && let (Some(vl), Some(el)) = (node.named_child(0), node.named_child(1))
                && let (Some(var), Some(val)) = (vl.named_child(0), el.named_child(0))
                && var.kind() == "identifier"
                && val.kind() == "function_call"
                && let Some(fn_node) = val.child_by_field_name("name")
            {
                let source = match fn_node.kind() {
                    "dot_index_expression" | "method_index_expression" => {
                        let tbl = fn_node
                            .child_by_field_name("table")
                            .map(|t| node_text(t, src));
                        let meth = fn_node
                            .child_by_field_name("field")
                            .or_else(|| fn_node.child_by_field_name("method"))
                            .map(|m| node_text(m, src));
                        if meth == Some("new")
                            && let Some(t) = tbl
                        {
                            Some(TypeSource::Constructed(t.to_string()))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(s) = source {
                    facts.symbols[sym_idx].locals.push(LocalBinding::new(
                        node_text(var, src),
                        node.start_byte(),
                        find_enclosing_scope(node),
                        s,
                    ));
                }
            }
        }
        "function_call" => {
            if let Some(n) = node.child_by_field_name("name")
                && matches!(n.kind(), "method_index_expression" | "dot_index_expression")
                && let (Some(tbl), Some(meth)) = (
                    n.child_by_field_name("table"),
                    n.child_by_field_name("method")
                        .or_else(|| n.child_by_field_name("field")),
                )
            {
                let line = meth.start_position().row + 1;
                facts.calls.push(CallSite {
                    receiver: Some(lua_receiver(tbl, src)),
                    ..CallSite::new(
                        node_text(meth, src),
                        cur_type,
                        cur_sym,
                        line,
                        node.start_byte(),
                    )
                });
            } else if let Some(n) = node.child_by_field_name("name")
                && n.kind() == "identifier"
            {
                facts
                    .calls
                    .push(plain_call(n, src, cur_type, cur_sym, node));
            }
        }
        _ => {}
    }
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        walk_lua(ch, src, cur_type, cur_sym, facts);
    }
}

/// The receiver of a member: an expression of a form not read is `Unknown`, never none.
fn lua_receiver(node: Node<'_>, src: &[u8]) -> ReceiverExpr {
    let parse = || {
        if node.kind() == "function_call"
            && let Some(f) = node.child_by_field_name("name")
        {
            let of = f.child_by_field_name("table");
            let name = (f.child_by_field_name("method")).or(f.child_by_field_name("field"));
            // `Conn.new()` makes a `Conn`.
            if let Some(t) = of
                && name.is_some_and(|n| node_text(n, src) == "new")
            {
                return Some(ReceiverExpr::Constructed(node_text(t, src).to_string()));
            }
            return Some(ReceiverExpr::call(
                of.map(|t| Arc::new(lua_receiver(t, src))),
                node_text(name.unwrap_or(f), src).to_string(),
                named_child_count(node.child_by_field_name("arguments")),
            ));
        }
        chain_receiver(node, src, "table", "field")
    };
    memo_receiver(node, src, 0, parse).unwrap_or(ReceiverExpr::Unknown)
}

/// Name, function and statement nodes of `function M.f()`, `local f = function()` or
/// `M.f = function()`.
fn lua_fn_def(node: Node<'_>) -> Option<(Node<'_>, Node<'_>, Node<'_>)> {
    if node.kind() == "function_declaration" {
        return node.child_by_field_name("name").map(|n| (n, node, node));
    }
    let var = node.named_child(0)?.named_child(0)?;
    let val = node.named_child(1)?.named_child(0)?;
    // Include `local` so the signature reads like `local function f`.
    let stmt = node
        .parent()
        .filter(|p| p.kind() == "variable_declaration")
        .unwrap_or(node);
    (matches!(var.kind(), "identifier" | "dot_index_expression")
        && val.kind() == "function_definition")
        .then_some((var, val, stmt))
}

// --- Elixir ---

pub(super) fn walk_elixir(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    if node.kind() == "call"
        && let Some(target) = node.child_by_field_name("target")
    {
        match target.kind() {
            "identifier" => {
                let kw = node_text(target, src);
                let mut args = None;
                let mut do_block = None;
                let mut c = node.walk();
                for ch in node.named_children(&mut c) {
                    match ch.kind() {
                        "arguments" => args = Some(ch),
                        "do_block" => do_block = Some(ch),
                        _ => {}
                    }
                }
                if kw == "defmodule"
                    && let Some(mname) = args.and_then(|a| a.named_child(0))
                {
                    let mod_name = normalize_type_name(node_text(mname, src));
                    facts.types.push(TypeDef {
                        name: mod_name.clone(),
                        kind: TypeKind::Class,
                        span: node_span(node),
                        ..Default::default()
                    });
                    if let Some(b) = do_block {
                        walk_elixir(b, src, Some(&mod_name), None, facts);
                    }
                    return;
                }
                // `def f(x) when guard`: the head is the left side of the `when` operator.
                let (head, guard) = match args.and_then(|a| a.named_child(0)) {
                    Some(h)
                        if h.kind() == "binary_operator"
                            && h.child_by_field_name("operator")
                                .is_some_and(|o| node_text(o, src) == "when") =>
                    {
                        (
                            h.child_by_field_name("left"),
                            h.child_by_field_name("right"),
                        )
                    }
                    h => (h, None),
                };
                if matches!(
                    kw,
                    "def" | "defp" | "defmacro" | "defmacrop" | "defguard" | "defguardp"
                ) && let Some(head) = head
                    // `def f do`: a zero-arity head is a bare identifier.
                    && let Some(fn_name_node) = head
                        .child_by_field_name("target")
                        .or_else(|| (head.kind() == "identifier").then_some(head))
                {
                    let sym_idx = facts.symbols.len();
                    facts.symbols.push(SymbolDef {
                        name: node_text(fn_name_node, src).to_string(),
                        owner_type: cur_type.map(str::to_string),
                        kind: SymbolKind::Method,
                        signature: compact_signature(src, node, do_block.map(|b| b.start_byte())),
                        span: node_span(node),
                        ..Default::default()
                    });
                    if let Some(g) = guard {
                        walk_elixir(g, src, cur_type, Some(sym_idx), facts);
                    }
                    if let Some(b) = do_block {
                        walk_elixir(b, src, cur_type, Some(sym_idx), facts);
                    } else if let Some(a) = args {
                        // `def f(x), do: body`: the body sits in the keyword list after the head.
                        let mut ac = a.walk();
                        for ch in a.named_children(&mut ac).skip(1) {
                            walk_elixir(ch, src, cur_type, Some(sym_idx), facts);
                        }
                    }
                    return;
                }
                const SPECIAL_FORMS: &[&str] = &[
                    "def",
                    "defp",
                    "defmacro",
                    "defmacrop",
                    "defstruct",
                    "defimpl",
                    "defprotocol",
                    "defdelegate",
                    "defguard",
                    "alias",
                    "import",
                    "require",
                    "use",
                    "if",
                    "unless",
                    "case",
                    "cond",
                    "with",
                    "for",
                    "fn",
                    "quote",
                    "unquote",
                    "receive",
                    "try",
                    "raise",
                ];
                if !SPECIAL_FORMS.contains(&kw) {
                    facts
                        .calls
                        .push(plain_call(target, src, cur_type, cur_sym, node));
                }
                if kw == "alias"
                    && let Some(a) = args
                    && let Some(first) = a.named_child(0)
                {
                    let full = node_text(first, src).to_string();
                    let orig = normalize_type_name(&full);
                    let mut alias_name = orig.clone();
                    let mut ac = a.walk();
                    for ch in a.named_children(&mut ac) {
                        if ch.kind() == "keywords" {
                            let mut kc = ch.walk();
                            for pair in ch.named_children(&mut kc) {
                                if pair.kind() == "pair"
                                    && let Some(val) = pair.child_by_field_name("value")
                                {
                                    alias_name = normalize_type_name(node_text(val, src));
                                }
                            }
                        }
                    }
                    facts.imports.push(Import::new(alias_name, orig, full));
                }
            }
            "dot" => {
                if let (Some(left), Some(right)) = (
                    target.child_by_field_name("left"),
                    target.child_by_field_name("right"),
                ) {
                    let line = right.start_position().row + 1;
                    facts.calls.push(CallSite {
                        receiver: Some(ReceiverExpr::Ident(normalize_type_name(node_text(
                            left, src,
                        )))),
                        ..CallSite::new(
                            node_text(right, src),
                            cur_type,
                            cur_sym,
                            line,
                            node.start_byte(),
                        )
                    });
                }
            }
            _ => {}
        }
    }
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        walk_elixir(ch, src, cur_type, cur_sym, facts);
    }
}

// --- Zig ---

pub(super) fn walk_zig(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "variable_declaration" => {
            let mut ident = None;
            let mut ty_node = None;
            let mut struct_node = None;
            let mut value_node = None;
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                match ch.kind() {
                    "identifier" if ident.is_none() => ident = Some(node_text(ch, src).to_string()),
                    "struct_declaration" | "enum_declaration" => struct_node = Some(ch),
                    _ if node.child_by_field_name("type").map(|t| t.id()) == Some(ch.id()) => {
                        ty_node = Some(ch);
                    }
                    _ => value_node = Some(ch),
                }
            }
            if let (Some(tname), Some(snode)) = (&ident, struct_node) {
                let mut fields = Vec::new();
                let mut sc = snode.walk();
                for ch in snode.named_children(&mut sc) {
                    if ch.kind() == "container_field"
                        && let Some(fn_node) = ch.child_by_field_name("name")
                    {
                        fields.push(FieldDef {
                            written: None,
                            init: None,
                            name: node_text(fn_node, src).to_string(),
                            // An enum value `.red` is a `Color`.
                            type_ref: ch
                                .child_by_field_name("type")
                                .map(|t| TypeRef::from_raw(node_text(t, src)))
                                .or_else(|| {
                                    (snode.kind() == "enum_declaration")
                                        .then(|| TypeRef::from_raw(tname))
                                }),
                            span: node_span(ch),
                        });
                    }
                }
                facts.types.push(TypeDef {
                    name: tname.clone(),
                    kind: if snode.kind() == "enum_declaration" {
                        TypeKind::Enum
                    } else {
                        TypeKind::Struct
                    },
                    fields,
                    span: node_span(node),
                    ..Default::default()
                });
                walk_zig(snode, src, Some(tname), None, facts);
                return;
            }
            if let (Some(sym_idx), Some(vname)) = (cur_sym, ident) {
                let source = if let Some(t) = ty_node {
                    Some(TypeSource::Explicit(zig_type(node_text(t, src))))
                } else if let Some(val) = value_node
                    && val.kind() == "struct_initializer"
                    && let Some(t) = val.named_child(0)
                {
                    // `Order{ .x = 1 }`.
                    Some(TypeSource::Constructed(written_type(t, src)))
                } else {
                    (value_node.map(|v| zig_receiver(v, src)))
                        .filter(|r| !matches!(r, ReceiverExpr::Unknown))
                        .map(TypeSource::Receiver)
                };
                if let Some(s) = source {
                    facts.symbols[sym_idx].locals.push(LocalBinding::new(
                        vname,
                        node.start_byte(),
                        find_enclosing_scope(node),
                        s,
                    ));
                }
            }
        }
        // `test "name" { ... }`: in-file tests, so their calls list as tests.
        "test_declaration" => {
            let Some(block) = node
                .named_children(&mut node.walk())
                .find(|c| c.kind() == "block")
            else {
                return;
            };
            let sym_idx = facts.symbols.len();
            // Named by the title, so a query for `test` does not list every test block.
            let title = node
                .named_children(&mut node.walk())
                .find(|c| matches!(c.kind(), "string" | "identifier"))
                .map(|c| node_text(c, src).trim_matches('"').to_string())
                .filter(|t| !t.is_empty());
            facts.symbols.push(SymbolDef {
                name: title.unwrap_or_else(|| "test".to_string()),
                owner_type: cur_type.map(str::to_string),
                kind: SymbolKind::Test,
                signature: compact_signature(src, node, Some(block.start_byte())),
                span: node_span(node),
                ..Default::default()
            });
            walk_zig(block, src, cur_type, Some(sym_idx), facts);
            return;
        }
        "function_declaration" => {
            let mut fn_name = None;
            let mut params = Vec::new();
            let mut body = None;
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                match ch.kind() {
                    "identifier" if fn_name.is_none() => {
                        fn_name = Some(node_text(ch, src).to_string())
                    }
                    "parameters" => {
                        let mut pc = ch.walk();
                        for p in ch.named_children(&mut pc) {
                            if p.kind() == "parameter"
                                && let Some(pn) = p.child_by_field_name("name")
                            {
                                params.push(ParamDef {
                                    name: node_text(pn, src).to_string(),
                                    type_ref: p
                                        .child_by_field_name("type")
                                        .map(|t| zig_type(node_text(t, src))),
                                    ..Default::default()
                                });
                            }
                        }
                    }
                    "block" => body = Some(ch),
                    _ => {}
                }
            }
            let Some(name) = fn_name else { return };
            let ret = node
                .child_by_field_name("type")
                .map(|t| zig_type(node_text(t, src)));
            let sym_idx = facts.symbols.len();
            facts.symbols.push(SymbolDef {
                name,
                owner_type: cur_type.map(str::to_string),
                kind: SymbolKind::function(cur_type.is_some()),
                params,
                return_type: ret,
                signature: compact_signature(src, node, body.map(|b| b.start_byte())),
                span: node_span(node),
                ..Default::default()
            });
            if let Some(b) = body {
                walk_zig(b, src, cur_type, Some(sym_idx), facts);
            }
            return;
        }
        // `if (o) |c|`, `while (it.next()) |c|`, `for (all, 0..) |c, i|`
        "if_statement" | "if_expression" | "while_statement" | "for_statement" => {
            let named: Vec<_> = node.named_children(&mut node.walk()).collect();
            if let Some(sym_idx) = cur_sym
                && let Some(at) = named.iter().position(|n| n.kind() == "payload")
            {
                for (name, of) in named[at].named_children(&mut named[at].walk()).zip(&named) {
                    let of = zig_receiver(*of, src);
                    facts.symbols[sym_idx].locals.push(LocalBinding::new(
                        node_text(name, src),
                        name.start_byte(),
                        node_span(node),
                        if node.kind() == "for_statement" {
                            TypeSource::ElementOf(of)
                        } else {
                            TypeSource::Receiver(of)
                        },
                    ));
                }
            }
        }
        "call_expression" => {
            if let Some(func) = node.child_by_field_name("function")
                && func.kind() == "field_expression"
                && let (Some(obj), Some(mem)) = (
                    func.child_by_field_name("object"),
                    func.child_by_field_name("member"),
                )
            {
                let line = mem.start_position().row + 1;
                facts.calls.push(CallSite {
                    receiver: Some(zig_receiver(obj, src)),
                    ..CallSite::new(
                        node_text(mem, src),
                        cur_type,
                        cur_sym,
                        line,
                        node.start_byte(),
                    )
                });
            } else if let Some(func) = node.child_by_field_name("function")
                && func.kind() == "identifier"
            {
                facts
                    .calls
                    .push(plain_call(func, src, cur_type, cur_sym, node));
            }
        }
        _ => {}
    }
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        walk_zig(ch, src, cur_type, cur_sym, facts);
    }
}

/// Receiver of `a.b.c.method()`: the `a.b.c` part, for grammars that nest an object field and
/// a member field (`self.store` becomes a this-rooted field chain).
/// `?*Order`, `!Order`: optional, pointer and error-union markers are not part of the type name.
fn zig_type(raw: &str) -> TypeRef {
    TypeRef::from_raw(raw.trim_start_matches(['?', '*', '!', '&']))
}

/// The receiver of a member: an expression of a form not read is `Unknown`, never none.
fn zig_receiver(node: Node<'_>, src: &[u8]) -> ReceiverExpr {
    let of = |field: &str| {
        let of = node.child_by_field_name(field);
        of.map_or(ReceiverExpr::Unknown, |n| zig_receiver(n, src))
    };
    let parse = || match node.kind() {
        // `(o)`, `try f()`, `f() catch return`, `o.?`, `p.*`
        "parenthesized_expression"
        | "try_expression"
        | "catch_expression"
        | "null_coercion_expression"
        | "dereference_expression" => Some(zig_receiver(node.named_child(0)?, src)),
        "binary_expression" if node.child_by_field_name("operator")?.kind() == "orelse" => {
            Some(of("left"))
        }
        // `&all[0]`
        "unary_expression" if node_text(node, src).starts_with('&') => {
            Some(zig_receiver(node.named_child(0)?, src))
        }
        "index_expression" => {
            // `all[1..]` is still the collection.
            let part = node.child_by_field_name("index")?.kind() == "range_expression";
            Some(match of("object") {
                ReceiverExpr::Unknown => ReceiverExpr::Unknown,
                all if part => all,
                all => ReceiverExpr::Element(Arc::new(all)),
            })
        }
        // `@as(Conn, x)`
        "builtin_function" => {
            let ty = node.named_child(1)?.named_child(0)?;
            (node_text(node.named_child(0)?, src) == "@as")
                .then(|| zig_type(node_text(ty, src)).raw)
                .map(ReceiverExpr::Cast)
        }
        "call_expression" => {
            let args = named_child_count(Some(node)).saturating_sub(1);
            let f = node.child_by_field_name("function")?;
            let (recv, name) = match f.child_by_field_name("member") {
                Some(m) => {
                    let of = zig_receiver(f.child_by_field_name("object")?, src);
                    (Some(Arc::new(of)), m)
                }
                None if f.kind() == "identifier" => (None, f),
                None => return None,
            };
            let name = node_text(name, src).to_string();
            Some(ReceiverExpr::call(recv, name, args))
        }
        "struct_initializer" => {
            let of = written_type(node.named_child(0)?, src);
            Some(ReceiverExpr::Constructed(of))
        }
        // `httpz.Request`: a type of an imported file, by the capital every Zig type has.
        "field_expression"
            if let Some(ty) = node.child_by_field_name("member")
                && node_text(ty, src).starts_with(|c: char| c.is_ascii_uppercase()) =>
        {
            Some(ReceiverExpr::Ident(node_text(ty, src).to_string()))
        }
        _ => chain_receiver(node, src, "object", "member").or_else(|| {
            let name = node.child_by_field_name("member")?;
            let of = Arc::new(of("object"));
            Some(ReceiverExpr::Field(of, node_text(name, src).to_string()))
        }),
    };
    memo_receiver(node, src, 0, parse).unwrap_or(ReceiverExpr::Unknown)
}

fn chain_receiver(node: Node<'_>, src: &[u8], obj: &str, member: &str) -> Option<ReceiverExpr> {
    fn parts(n: Node<'_>, src: &[u8], obj: &str, member: &str, out: &mut Vec<String>) -> bool {
        // Zig `p.?` unwraps an optional: the same receiver.
        let n = if n.kind() == "null_coercion_expression" {
            n.named_child(0).unwrap_or(n)
        } else {
            n
        };
        if let (Some(o), Some(m)) = (n.child_by_field_name(obj), n.child_by_field_name(member)) {
            let ok = parts(o, src, obj, member, out);
            out.push(node_text(m, src).trim_start_matches('.').to_string());
            return ok;
        }
        let t = node_text(n, src);
        let t = if matches!(t, "self" | "this") {
            "this"
        } else {
            t
        };
        out.push(t.to_string());
        // Swift `$0`
        let t = t.strip_prefix('$').filter(|n| n.len() == 1).unwrap_or(t);
        !t.is_empty() && t.chars().all(is_ident)
    }
    let mut chain = Vec::new();
    if !parts(node, src, obj, member, &mut chain) {
        return None;
    }
    Some(match chain.as_slice() {
        [one] if one == "this" => ReceiverExpr::This,
        [one] => ReceiverExpr::Ident(one.clone()),
        _ => ReceiverExpr::FieldChain(chain),
    })
}

fn plain_call(
    callee: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    call: Node<'_>,
) -> CallSite {
    CallSite::new(
        node_text(callee, src),
        cur_type,
        cur_sym,
        callee.start_position().row + 1,
        call.start_byte(),
    )
}

fn ident_args(args_node: Node<'_>, src: &[u8]) -> Vec<ArgExpr> {
    let mut out = Vec::new();
    let mut c = args_node.walk();
    for ch in args_node.named_children(&mut c) {
        if ch.kind() == "identifier" {
            out.push(ArgExpr::Ident(node_text(ch, src).to_string()));
        } else {
            out.push(ArgExpr::Unknown);
        }
    }
    out
}

// --- Bash ---

/// Shell builtins and ubiquitous utilities: calling them says nothing about the project's own
/// functions, and they would bury those in call lists.
const BASH_NOISE: &[&str] = &[
    "echo", "printf", "cd", "pwd", "test", "[", "[[", "exit", "return", "export", "local", "set",
    "unset", "read", "shift", "eval", "exec", "source", ".", "true", "false", ":", "trap", "wait",
    "declare", "readonly", "type", "command", "alias", "cat", "ls", "rm", "cp", "mv", "mkdir",
    "grep", "sed", "awk", "find", "sort", "head", "tail", "cut", "tr", "wc", "xargs", "tee",
    "touch", "chmod", "sleep", "date", "env", "basename", "dirname", "curl", "git",
];

/// Functions are defs; a command is a call, so `deploy` finds `deploy staging` call sites.
// shortcut: no `source file` imports and no argument typing; add when scripts need it.
pub(super) fn walk_bash(node: Node<'_>, src: &[u8], cur_sym: Option<usize>, facts: &mut FileFacts) {
    let mut cur_sym = cur_sym;
    match node.kind() {
        "function_definition" => {
            if let Some(n) = node.child_by_field_name("name") {
                let body = node.child_by_field_name("body");
                cur_sym = Some(facts.symbols.len());
                facts.symbols.push(SymbolDef {
                    name: node_text(n, src).to_string(),
                    kind: SymbolKind::Function,
                    signature: compact_signature(src, node, body.map(|b| b.start_byte())),
                    span: node_span(node),
                    ..Default::default()
                });
            }
        }
        "command" => {
            if let Some(n) = node
                .child_by_field_name("name")
                .and_then(|n| n.named_child(0))
                .filter(|n| n.kind() == "word" && !BASH_NOISE.contains(&node_text(*n, src)))
            {
                facts.calls.push(plain_call(n, src, None, cur_sym, node));
            }
        }
        _ => {}
    }
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        walk_bash(ch, src, cur_sym, facts);
    }
}

// --- Markdown ---

/// Each heading is a def named by its text, so an outline of a README is its table of contents.
// shortcut: flat list (no section nesting), no links or code-block languages; add when docs
// queries need them.
pub(super) fn walk_markdown(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    if matches!(node.kind(), "atx_heading" | "setext_heading") {
        let name = node
            .child_by_field_name("heading_content")
            .map_or("", |c| node_text(c, src).trim());
        if !name.is_empty() {
            let mut span = node_span(node);
            // An ATX heading owns its newline, which would end it on the next line.
            if node_text(node, src).ends_with('\n') && span.end_line > span.start_line {
                span.end_line -= 1;
            }
            facts.symbols.push(SymbolDef {
                name: name.to_string(),
                kind: SymbolKind::Variable,
                signature: node_text(node, src)
                    .lines()
                    .next()
                    .unwrap_or("")
                    .trim()
                    .to_string(),
                span,
                ..Default::default()
            });
        }
        return;
    }
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        walk_markdown(ch, src, facts);
    }
}

// --- Protobuf ---

/// Messages are classes, enums enums and a service an interface whose `rpc`s are methods, so a
/// message name finds its definition next to the code that generated stubs use.
// shortcut: no `import` resolution and no `extend` or `group` fields.
pub(super) fn walk_proto(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let name_of = |n: Node<'_>, kind: &str| {
        named(n)
            .into_iter()
            .find(|c| c.kind() == kind)
            .map(|c| node_text(c, src).to_string())
    };
    match node.kind() {
        "message" | "enum" | "service" => {
            let (name_kind, kind) = match node.kind() {
                "message" => ("message_name", TypeKind::Class),
                "enum" => ("enum_name", TypeKind::Enum),
                _ => ("service_name", TypeKind::Interface),
            };
            let Some(name) = name_of(node, name_kind) else {
                return;
            };
            let mut fields = Vec::new();
            let mut nested = Vec::new();
            // A service lists its `rpc`s directly; messages and enums use a `*_body` node, and a
            // `oneof` holds fields of the message around it.
            let members = named(node)
                .into_iter()
                .flat_map(|c| {
                    if matches!(c.kind(), "message_body" | "enum_body") {
                        named(c)
                    } else {
                        vec![c]
                    }
                })
                .flat_map(|m| {
                    if m.kind() == "oneof" {
                        named(m)
                    } else {
                        vec![m]
                    }
                });
            {
                for member in members {
                    match member.kind() {
                        "field" | "oneof_field" | "map_field" | "enum_field" => {
                            if let Some(id) =
                                named(member).into_iter().find(|c| c.kind() == "identifier")
                            {
                                fields.push(FieldDef::new(
                                    node_text(id, src),
                                    named(member)
                                        .into_iter()
                                        .find(|c| c.kind() == "type")
                                        .map(|t| TypeRef::from_raw(node_text(t, src))),
                                    node_span(member),
                                ));
                            }
                        }
                        "message" | "enum" => nested.push(member),
                        "rpc" => {
                            if let Some(rpc_name) = name_of(member, "rpc_name") {
                                let mut io = named(member)
                                    .into_iter()
                                    .filter(|c| c.kind() == "message_or_enum_type");
                                let _request = io.next();
                                facts.symbols.push(SymbolDef {
                                    name: rpc_name,
                                    owner_type: Some(name.clone()),
                                    kind: SymbolKind::Method,
                                    return_type: io
                                        .next()
                                        .map(|t| TypeRef::from_raw(node_text(t, src))),
                                    signature: compact_signature(src, member, None),
                                    span: node_span(member),
                                    ..Default::default()
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
            facts.types.push(TypeDef {
                name,
                kind,
                fields,
                span: node_span(node),
                ..Default::default()
            });
            for n in nested {
                walk_proto(n, src, facts);
            }
        }
        _ => {
            for ch in named(node) {
                walk_proto(ch, src, facts);
            }
        }
    }
}
