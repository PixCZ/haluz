use std::path::Path;

use tree_sitter::{Language, Node, Tree};

use crate::ir::{
    ArgExpr, CallSite, FieldDef, FileFacts, Import, LangId, LocalBinding, ParamDef, PrimitiveType,
    ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    normalize_type_name,
};
use crate::lang::{
    LanguageLayer, compact_signature, element_lambda_locals_in, find_enclosing_scope, named,
    named_child_count, node_span, node_text, reassign, type_alias_import, unwrap_parens,
};

pub struct RubyLayer;
pub struct SwiftLayer;
pub struct DartLayer;
pub struct LuaLayer;
pub struct ElixirLayer;
pub struct ZigLayer;
pub struct BashLayer;
pub struct MarkdownLayer;
pub struct ProtoLayer;

impl LanguageLayer for RubyLayer {
    fn id(&self) -> LangId {
        LangId::Ruby
    }
    fn extensions(&self) -> &'static [&'static str] {
        &["rb"]
    }
    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_ruby::LANGUAGE.into())
    }
    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = empty_facts(path, LangId::Ruby);
        walk_ruby(tree.root_node(), source, None, None, &mut facts);
        facts
    }
}

impl LanguageLayer for SwiftLayer {
    fn id(&self) -> LangId {
        LangId::Swift
    }
    fn extensions(&self) -> &'static [&'static str] {
        &["swift"]
    }
    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_swift::LANGUAGE.into())
    }
    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = empty_facts(path, LangId::Swift);
        walk_swift(tree.root_node(), source, None, None, &mut facts);
        facts
    }
}

impl LanguageLayer for DartLayer {
    fn id(&self) -> LangId {
        LangId::Dart
    }
    fn extensions(&self) -> &'static [&'static str] {
        &["dart"]
    }
    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_dart::LANGUAGE.into())
    }
    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = empty_facts(path, LangId::Dart);
        walk_dart(tree.root_node(), source, None, None, &mut facts);
        facts
    }
}

impl LanguageLayer for LuaLayer {
    fn id(&self) -> LangId {
        LangId::Lua
    }
    fn extensions(&self) -> &'static [&'static str] {
        &["lua"]
    }
    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_lua::LANGUAGE.into())
    }
    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = empty_facts(path, LangId::Lua);
        walk_lua(tree.root_node(), source, None, None, &mut facts);
        facts
    }
}

impl LanguageLayer for ElixirLayer {
    fn id(&self) -> LangId {
        LangId::Elixir
    }
    fn extensions(&self) -> &'static [&'static str] {
        &["ex", "exs"]
    }
    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_elixir::LANGUAGE.into())
    }
    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = empty_facts(path, LangId::Elixir);
        walk_elixir(tree.root_node(), source, None, None, &mut facts);
        facts
    }
}

impl LanguageLayer for ZigLayer {
    fn id(&self) -> LangId {
        LangId::Zig
    }
    fn extensions(&self) -> &'static [&'static str] {
        &["zig"]
    }
    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_zig::LANGUAGE.into())
    }
    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = empty_facts(path, LangId::Zig);
        walk_zig(tree.root_node(), source, None, None, &mut facts);
        facts
    }
}

impl LanguageLayer for BashLayer {
    fn id(&self) -> LangId {
        LangId::Bash
    }
    fn extensions(&self) -> &'static [&'static str] {
        &["sh", "bash", "zsh"]
    }
    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_bash::LANGUAGE.into())
    }
    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = empty_facts(path, LangId::Bash);
        walk_bash(tree.root_node(), source, None, &mut facts);
        facts
    }
}

impl LanguageLayer for MarkdownLayer {
    fn id(&self) -> LangId {
        LangId::Markdown
    }
    fn extensions(&self) -> &'static [&'static str] {
        &["md", "markdown"]
    }
    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_md::LANGUAGE.into())
    }
    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = empty_facts(path, LangId::Markdown);
        walk_markdown(tree.root_node(), source, &mut facts);
        facts
    }
}

impl LanguageLayer for ProtoLayer {
    fn id(&self) -> LangId {
        LangId::Proto
    }
    fn extensions(&self) -> &'static [&'static str] {
        &["proto"]
    }
    fn ts_language(&self, _ext: &str) -> Option<Language> {
        Some(tree_sitter_proto::LANGUAGE.into())
    }
    fn extract(&self, path: &Path, source: &[u8], tree: &Tree) -> FileFacts {
        let mut facts = empty_facts(path, LangId::Proto);
        walk_proto(tree.root_node(), source, &mut facts);
        facts
    }
}

fn empty_facts(path: &Path, lang: LangId) -> FileFacts {
    FileFacts {
        path: path.to_path_buf(),
        lang,
        imports: Vec::new(),
        types: Vec::new(),
        symbols: Vec::new(),
        calls: Vec::new(),
        method_refs: Vec::new(),
        top_locals: Vec::new(),
        fn_aliases: Vec::new(),
        generics: crate::ir::Generics::default(),
    }
}

// --- Ruby ---

fn walk_ruby(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "class" | "module" => {
            let Some(n) = node.child_by_field_name("name") else {
                return;
            };
            let tname = normalize_type_name(node_text(n, src));
            let mut supertypes = Vec::new();
            if let Some(sup) = node.child_by_field_name("superclass") {
                let s = normalize_type_name(node_text(sup, src).trim_start_matches('<'));
                if !s.is_empty() {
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
                fields: Vec::new(),
                span: node_span(node),
            });
            if let Some(body) = node.child_by_field_name("body") {
                walk_ruby(body, src, Some(&tname), None, facts);
            }
            return;
        }
        "method" | "singleton_method" => {
            let Some(n) = node.child_by_field_name("name") else {
                return;
            };
            let body = node.child_by_field_name("body");
            let sym_idx = facts.symbols.len();
            facts.symbols.push(SymbolDef {
                name: node_text(n, src).to_string(),
                owner_type: cur_type.map(str::to_string),
                trait_name: None,
                kind: if cur_type.is_some() {
                    SymbolKind::Method
                } else {
                    SymbolKind::Function
                },
                params: Vec::new(),
                return_type: None,
                signature: compact_signature(src, node, body.map(|b| b.start_byte())),
                span: node_span(node),
                locals: Vec::new(),
            });
            if let Some(b) = body {
                walk_ruby(b, src, cur_type, Some(sym_idx), facts);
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
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(var, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: node_span(node),
                    source: TypeSource::Explicit(TypeRef::from_raw(node_text(class, src))),
                });
            }
        }
        "assignment" => {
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
                facts.symbols[sym_idx].locals.push(LocalBinding {
                    name: node_text(l, src).to_string(),
                    decl_byte: node.start_byte(),
                    scope_span: find_enclosing_scope(node),
                    source: TypeSource::Explicit(TypeRef::from_raw(&format!(
                        "Array<{}>",
                        node_text(class, src)
                    ))),
                });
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
                    td.fields.push(FieldDef {
                        init: None,
                        name,
                        type_ref: Some(TypeRef::from_raw(node_text(rc, src))),
                        span: node_span(node),
                    });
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
                    Some(TypeSource::Constructed(normalize_type_name(node_text(
                        rc, src,
                    ))))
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
                });
                let name = node_text(m, src);
                let bare = node.child_by_field_name("receiver").is_none();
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
                    && bare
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
                        owner_type: None,
                        trait_name: None,
                        kind: SymbolKind::Test,
                        params: Vec::new(),
                        return_type: None,
                        signature: compact_signature(src, node, Some(block.start_byte())),
                        span: node_span(node),
                        locals: Vec::new(),
                    });
                    let mut c = node.walk();
                    for child in node.named_children(&mut c) {
                        walk_ruby(child, src, cur_type, Some(idx), facts);
                    }
                    return;
                }
                if cur_sym.is_none()
                    && bare
                    && let Some(owner) = cur_type
                    && let Some(args) = node.child_by_field_name("arguments")
                {
                    // `include Helpers`: a mixin's methods are the class's own, as a supertype's.
                    if matches!(name, "include" | "prepend" | "extend")
                        && let Some(td) = facts.types.iter_mut().rev().find(|t| t.name == owner)
                    {
                        let mut c = args.walk();
                        for a in args.named_children(&mut c) {
                            let s = normalize_type_name(node_text(a, src));
                            if matches!(a.kind(), "constant" | "scope_resolution")
                                && !td.supertypes.contains(&s)
                            {
                                td.supertypes.push(s);
                            }
                        }
                    }
                    // `attr_reader :headers`: each name is a method of the class (`res.headers`).
                    // The writer half keeps the plain name: `res.status = 1` calls `status`.
                    if matches!(name, "attr_reader" | "attr_accessor" | "attr_writer") {
                        let mut c = args.walk();
                        for a in args
                            .named_children(&mut c)
                            .filter(|a| a.kind() == "simple_symbol")
                        {
                            facts.symbols.push(SymbolDef {
                                name: node_text(a, src).trim_start_matches(':').to_string(),
                                owner_type: Some(owner.to_string()),
                                trait_name: None,
                                kind: SymbolKind::Method,
                                params: Vec::new(),
                                return_type: None,
                                signature: compact_signature(src, node, None),
                                span: node_span(node),
                                locals: Vec::new(),
                            });
                        }
                    }
                }
            }
        }
        _ => {}
    }
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        walk_ruby(child, src, cur_type, cur_sym, facts);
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
                    .map(|r| ReceiverExpr::Constructed(normalize_type_name(node_text(r, src)))),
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

fn walk_swift(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        // Only top-level aliases are file-wide; `typealias Element = Order` in a type is scoped.
        "typealias_declaration" if cur_type.is_none() => {
            if let (Some(n), Some(t)) = (
                node.child_by_field_name("name"),
                node.child_by_field_name("value"),
            ) {
                type_alias_import(facts, node_text(n, src), node_text(t, src));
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
                    "class_body" | "protocol_body" => body = Some(ch),
                    _ => {}
                }
            }
            if let Some(b) = body {
                let mut bc = b.walk();
                for m in b.named_children(&mut bc) {
                    if m.kind() == "property_declaration"
                        && let Some((fn_name, tr, _)) = swift_prop(m, src)
                    {
                        fields.push(FieldDef {
                            init: None,
                            name: fn_name,
                            type_ref: tr,
                            span: node_span(m),
                        });
                    }
                }
            }
            facts.types.push(TypeDef {
                name: tname.clone(),
                kind: if node.kind() == "protocol_declaration" {
                    TypeKind::Interface
                } else {
                    TypeKind::Class
                },
                supertypes,
                fields,
                span: node_span(node),
            });
            if let Some(b) = body {
                walk_swift(b, src, Some(&tname), None, facts);
            }
            return;
        }
        "function_declaration" | "init_declaration" => {
            let name = if node.kind() == "init_declaration" {
                "init".to_string()
            } else if let Some(n) = node.child_by_field_name("name") {
                node_text(n, src).to_string()
            } else {
                return;
            };
            let mut params = Vec::new();
            let mut return_type = None;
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
                                "user_type" => ptr = Some(TypeRef::from_raw(node_text(sub, src))),
                                _ => {}
                            }
                        }
                        params.push(ParamDef {
                            name: pname,
                            type_ref: ptr,
                            is_variadic: false,
                            is_optional: false,
                        });
                    }
                    "user_type" => return_type = Some(TypeRef::from_raw(node_text(ch, src))),
                    "function_body" => body = Some(ch),
                    _ => {}
                }
            }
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
                signature: compact_signature(src, node, body.map(|b| b.start_byte())),
                span: node_span(node),
                locals: Vec::new(),
            });
            if let Some(b) = body {
                walk_swift(b, src, cur_type, Some(sym_idx), facts);
            }
            return;
        }
        "property_declaration" => {
            if let Some(sym_idx) = cur_sym
                && let Some((name, tr, val)) = swift_prop(node, src)
            {
                let source = if let Some(t) = tr {
                    Some(TypeSource::Explicit(t))
                } else {
                    val.and_then(|v| swift_infer(v, src))
                };
                if let Some(s) = source {
                    facts.symbols[sym_idx].locals.push(LocalBinding {
                        name,
                        decl_byte: node.start_byte(),
                        scope_span: find_enclosing_scope(node),
                        source: s,
                    });
                }
            }
        }
        "call_expression" => {
            if let Some(target) = node.named_child(0)
                && target.kind() == "navigation_expression"
                && let (Some(obj), Some(suf)) = (
                    target.child_by_field_name("target"),
                    target.child_by_field_name("suffix"),
                )
            {
                let callee = node_text(suf, src).trim_start_matches('.').to_string();
                let line = suf.start_position().row + 1;
                let recv = chain_receiver(obj, src, "target", "suffix");
                facts.calls.push(CallSite {
                    callee_name: callee,
                    receiver: recv,
                    args: Vec::new(),
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line,
                    byte_offset: node.start_byte(),
                });
            } else if let Some(target) = node.named_child(0)
                && target.kind() == "simple_identifier"
            {
                // Inside a type a bare `save()` is an implicit `self.save()`.
                let mut call = plain_call(target, src, cur_type, cur_sym, node);
                call.receiver = cur_type.map(|_| ReceiverExpr::This);
                // `Order(n: 1)` also calls `Order.init`.
                let name = node_text(target, src);
                if name.starts_with(|c: char| c.is_uppercase()) {
                    let mut init = call.clone();
                    init.callee_name = "init".to_string();
                    init.receiver = Some(ReceiverExpr::Cast(normalize_type_name(name)));
                    facts.calls.push(init);
                }
                facts.calls.push(call);
            } else if let Some(target) = node.named_child(0)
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

fn swift_prop<'a>(
    node: Node<'a>,
    src: &[u8],
) -> Option<(String, Option<TypeRef>, Option<Node<'a>>)> {
    let name = node
        .child_by_field_name("name")
        .map(|n| node_text(n, src).to_string())?;
    let mut tr = None;
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        if ch.kind() == "type_annotation" {
            tr = Some(TypeRef::from_raw(
                node_text(ch, src).trim_start_matches(':').trim(),
            ));
        }
    }
    let val = node.child_by_field_name("value");
    Some((name, tr, val))
}

fn swift_infer(node: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    // `try Storage()` / `await Storage.make()` have the type of the wrapped call.
    if matches!(node.kind(), "try_expression" | "await_expression") {
        return swift_infer(node.child_by_field_name("expr")?, src);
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
        return Some(TypeSource::CallReturn {
            receiver: chain_receiver(obj, src, "target", "suffix"),
            method: node_text(suf, src).trim_start_matches('.').to_string(),
            arg_count: 0,
        });
    }
    if node.kind() == "call_expression"
        && let Some(first) = node.named_child(0)
        && first.kind() == "simple_identifier"
    {
        let name = node_text(first, src);
        if name.chars().next().is_some_and(|c| c.is_uppercase()) {
            return Some(TypeSource::Constructed(name.to_string()));
        }
        return Some(TypeSource::CallReturn {
            receiver: None,
            method: name.to_string(),
            arg_count: 0,
        });
    }
    None
}

// --- Dart ---

fn walk_dart(
    node: Node<'_>,
    src: &[u8],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    facts: &mut FileFacts,
) {
    match node.kind() {
        "class_declaration" | "mixin_declaration" | "enum_declaration" => {
            let Some(n) = node.child_by_field_name("name") else {
                return;
            };
            let tname = node_text(n, src).to_string();
            let mut supertypes = Vec::new();
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                if matches!(ch.kind(), "superclass" | "interfaces") {
                    // `extends A with M, N` / `implements I`: every named type is a supertype.
                    let mut types = Vec::new();
                    for sub in named(ch) {
                        match sub.kind() {
                            "type" => types.push(sub),
                            "mixins" => {
                                types.extend(named(sub).into_iter().filter(|t| t.kind() == "type"))
                            }
                            _ => {}
                        }
                    }
                    for t in types {
                        let norm = normalize_type_name(node_text(t, src));
                        if !norm.is_empty() && !supertypes.contains(&norm) {
                            supertypes.push(norm);
                        }
                    }
                }
            }
            // `final Storage store = ...;` / `Storage other;`: typed fields, for `this.store.x()`.
            let mut fields = Vec::new();
            if let Some(body) = node.child_by_field_name("body") {
                let mut bc = body.walk();
                for member in body.named_children(&mut bc) {
                    // Enum constants are static fields of the enum (`Color.red.paint()`).
                    if member.kind() == "enum_entry"
                        && let Some(en) = member.child_by_field_name("name")
                    {
                        fields.push(FieldDef {
                            init: None,
                            name: node_text(en, src).to_string(),
                            type_ref: Some(TypeRef::from_raw(&tname)),
                            span: node_span(member),
                        });
                        continue;
                    }
                    let Some(decl) = member.named_child(0).filter(|d| d.kind() == "declaration")
                    else {
                        continue;
                    };
                    let mut dc = decl.walk();
                    let kids: Vec<Node<'_>> = decl.named_children(&mut dc).collect();
                    let Some(ty) = kids.iter().find(|k| k.kind() == "type") else {
                        continue;
                    };
                    for list in kids
                        .iter()
                        .filter(|k| k.kind() == "initialized_identifier_list")
                    {
                        let mut lc = list.walk();
                        for id in list.named_children(&mut lc) {
                            if let Some(name) = id.child_by_field_name("name") {
                                fields.push(FieldDef {
                                    init: None,
                                    name: node_text(name, src).to_string(),
                                    type_ref: Some(TypeRef::from_raw(node_text(*ty, src))),
                                    span: node_span(id),
                                });
                            }
                        }
                    }
                }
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
            });
            if let Some(body) = node.child_by_field_name("body") {
                walk_dart(body, src, Some(&tname), None, facts);
            }
            return;
        }
        "method_declaration" | "function_declaration" => {
            if let Some(sig_outer) = node.child_by_field_name("signature") {
                let fsig = if sig_outer.kind() == "function_signature" {
                    sig_outer
                } else {
                    sig_outer.named_child(0).unwrap_or(sig_outer)
                };
                if let Some(n) = fsig.child_by_field_name("name") {
                    let body = node.child_by_field_name("body");
                    let sym_idx = facts.symbols.len();
                    let mut params = Vec::new();
                    if let Some(pl) = fsig.child_by_field_name("parameters") {
                        let mut pc = pl.walk();
                        for p in pl.named_children(&mut pc) {
                            if p.kind() == "formal_parameter"
                                && let Some(pn) = p.child_by_field_name("name")
                            {
                                let ptr = p
                                    .named_child(0)
                                    .filter(|c| c.kind() == "type")
                                    .map(|t| TypeRef::from_raw(node_text(t, src)));
                                params.push(ParamDef {
                                    name: node_text(pn, src).to_string(),
                                    type_ref: ptr,
                                    is_variadic: false,
                                    is_optional: false,
                                });
                            }
                        }
                    }
                    let ret = fsig
                        .child_by_field_name("return_type")
                        .map(|t| TypeRef::from_raw(node_text(t, src)));
                    facts.symbols.push(SymbolDef {
                        name: node_text(n, src).to_string(),
                        owner_type: cur_type.map(str::to_string),
                        trait_name: None,
                        kind: if cur_type.is_some() {
                            SymbolKind::Method
                        } else {
                            SymbolKind::Function
                        },
                        params,
                        return_type: ret,
                        signature: compact_signature(src, node, body.map(|b| b.start_byte())),
                        span: node_span(node),
                        locals: Vec::new(),
                    });
                    if let Some(b) = body {
                        walk_dart(b, src, cur_type, Some(sym_idx), facts);
                    }
                    return;
                }
            }
        }
        "local_variable_declaration" => {
            if let Some(sym_idx) = cur_sym {
                let mut c = node.walk();
                for ch in node.named_children(&mut c) {
                    // `Order? f = Order();`: the written type wins over the initializer.
                    let declared = named(ch).into_iter().find(|t| t.kind() == "type");
                    if ch.kind() == "initialized_variable_declaration"
                        && let Some(n) = ch.child_by_field_name("name")
                        && let Some(s) = declared
                            .map(|t| TypeSource::Explicit(TypeRef::from_raw(node_text(t, src))))
                            .or_else(|| {
                                ch.child_by_field_name("value")
                                    .and_then(|val| dart_infer(val, src))
                            })
                    {
                        facts.symbols[sym_idx].locals.push(LocalBinding {
                            name: node_text(n, src).to_string(),
                            decl_byte: ch.start_byte(),
                            scope_span: find_enclosing_scope(node),
                            source: s,
                        });
                    }
                }
            }
        }
        "call_expression" => {
            if let Some(func) = dart_callee(node) {
                if matches!(
                    func.kind(),
                    "member_expression" | "null_aware_member_expression"
                ) && let Some(prop) = func.child_by_field_name("property")
                {
                    let line = prop.start_position().row + 1;
                    let recv = func
                        .child_by_field_name("object")
                        .and_then(|o| chain_receiver(o, src, "object", "property"));
                    facts.calls.push(CallSite {
                        callee_name: node_text(prop, src).to_string(),
                        receiver: recv,
                        args: node
                            .child_by_field_name("arguments")
                            .map(|a| ident_args(a, src))
                            .unwrap_or_default(),
                        enclosing_symbol: cur_sym,
                        enclosing_type: cur_type.map(str::to_string),
                        line,
                        byte_offset: node.start_byte(),
                    });
                } else if func.kind() == "identifier" {
                    // Inside a class a bare `save()` is an implicit `this.save()`.
                    let mut call = plain_call(func, src, cur_type, cur_sym, node);
                    call.receiver = cur_type.map(|_| ReceiverExpr::This);
                    facts.calls.push(call);
                }
            }
        }
        _ => {}
    }
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        walk_dart(ch, src, cur_type, cur_sym, facts);
    }
}

fn dart_infer(val: Node<'_>, src: &[u8]) -> Option<TypeSource> {
    // `new Order()`.
    if val.kind() == "new_expression"
        && let Some(t) = val.child_by_field_name("type")
    {
        return Some(TypeSource::Constructed(normalize_type_name(node_text(
            t, src,
        ))));
    }
    // `Storage.create(5)`: the return type of a call on a receiver.
    if val.kind() == "call_expression"
        && let Some(f) = dart_callee(val)
        && f.kind() == "member_expression"
        && let (Some(obj), Some(prop)) = (
            f.child_by_field_name("object"),
            f.child_by_field_name("property"),
        )
    {
        return Some(TypeSource::CallReturn {
            receiver: chain_receiver(obj, src, "object", "property"),
            method: node_text(prop, src).to_string(),
            arg_count: named_child_count(val.child_by_field_name("arguments")),
        });
    }
    if val.kind() == "call_expression"
        && let Some(f) = dart_callee(val)
        && f.kind() == "identifier"
    {
        let name = node_text(f, src);
        if name.chars().next().is_some_and(|c| c.is_uppercase()) {
            return Some(TypeSource::Constructed(name.to_string()));
        }
        return Some(TypeSource::CallReturn {
            receiver: None,
            method: name.to_string(),
            arg_count: named_child_count(val.child_by_field_name("arguments")),
        });
    }
    None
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

fn walk_lua(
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
                        supertypes: Vec::new(),
                        fields: Vec::new(),
                        span: node_span(stmt),
                    });
                }
                let body = fn_node.child_by_field_name("body");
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
                    params: Vec::new(),
                    return_type: None,
                    signature: compact_signature(src, stmt, body.map(|b| b.start_byte())),
                    span: node_span(stmt),
                    locals: Vec::new(),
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
                    facts.symbols[sym_idx].locals.push(LocalBinding {
                        name: node_text(var, src).to_string(),
                        decl_byte: node.start_byte(),
                        scope_span: find_enclosing_scope(node),
                        source: s,
                    });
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
                    callee_name: node_text(meth, src).to_string(),
                    receiver: chain_receiver(tbl, src, "table", "field"),
                    args: Vec::new(),
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line,
                    byte_offset: node.start_byte(),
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

fn walk_elixir(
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
                        supertypes: Vec::new(),
                        fields: Vec::new(),
                        span: node_span(node),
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
                        trait_name: None,
                        kind: SymbolKind::Method,
                        params: Vec::new(),
                        return_type: None,
                        signature: compact_signature(src, node, do_block.map(|b| b.start_byte())),
                        span: node_span(node),
                        locals: Vec::new(),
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
                    facts.imports.push(Import {
                        local_name: alias_name,
                        original_name: orig,
                        module_path: full,
                    });
                }
            }
            "dot" => {
                if let (Some(left), Some(right)) = (
                    target.child_by_field_name("left"),
                    target.child_by_field_name("right"),
                ) {
                    let line = right.start_position().row + 1;
                    facts.calls.push(CallSite {
                        callee_name: node_text(right, src).to_string(),
                        receiver: Some(ReceiverExpr::Ident(normalize_type_name(node_text(
                            left, src,
                        )))),
                        args: Vec::new(),
                        enclosing_symbol: cur_sym,
                        enclosing_type: cur_type.map(str::to_string),
                        line,
                        byte_offset: node.start_byte(),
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

fn walk_zig(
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
                    supertypes: Vec::new(),
                    fields,
                    span: node_span(node),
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
                    Some(TypeSource::Constructed(normalize_type_name(node_text(
                        t, src,
                    ))))
                } else if let Some(val) = value_node
                    && val.kind() == "call_expression"
                    && let Some(f) = val.child_by_field_name("function")
                {
                    Some(TypeSource::CallReturn {
                        receiver: None,
                        method: normalize_type_name(node_text(f, src)),
                        arg_count: 0,
                    })
                } else {
                    None
                };
                if let Some(s) = source {
                    facts.symbols[sym_idx].locals.push(LocalBinding {
                        name: vname,
                        decl_byte: node.start_byte(),
                        scope_span: find_enclosing_scope(node),
                        source: s,
                    });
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
                trait_name: None,
                kind: SymbolKind::Test,
                params: Vec::new(),
                return_type: None,
                signature: compact_signature(src, node, Some(block.start_byte())),
                span: node_span(node),
                locals: Vec::new(),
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
                                    is_variadic: false,
                                    is_optional: false,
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
                .map(|t| TypeRef::from_raw(node_text(t, src)));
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
                return_type: ret,
                signature: compact_signature(src, node, body.map(|b| b.start_byte())),
                span: node_span(node),
                locals: Vec::new(),
            });
            if let Some(b) = body {
                walk_zig(b, src, cur_type, Some(sym_idx), facts);
            }
            return;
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
                let recv = chain_receiver(obj, src, "object", "member");
                facts.calls.push(CallSite {
                    callee_name: node_text(mem, src).to_string(),
                    receiver: recv,
                    args: Vec::new(),
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line,
                    byte_offset: node.start_byte(),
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
        !t.is_empty() && t.chars().all(|c| c.is_alphanumeric() || c == '_')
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
    CallSite {
        callee_name: node_text(callee, src).to_string(),
        receiver: None,
        args: Vec::new(),
        enclosing_symbol: cur_sym,
        enclosing_type: cur_type.map(str::to_string),
        line: callee.start_position().row + 1,
        byte_offset: call.start_byte(),
    }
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
fn walk_bash(node: Node<'_>, src: &[u8], cur_sym: Option<usize>, facts: &mut FileFacts) {
    let mut cur_sym = cur_sym;
    match node.kind() {
        "function_definition" => {
            if let Some(n) = node.child_by_field_name("name") {
                let body = node.child_by_field_name("body");
                cur_sym = Some(facts.symbols.len());
                facts.symbols.push(SymbolDef {
                    name: node_text(n, src).to_string(),
                    owner_type: None,
                    trait_name: None,
                    kind: SymbolKind::Function,
                    params: Vec::new(),
                    return_type: None,
                    signature: compact_signature(src, node, body.map(|b| b.start_byte())),
                    span: node_span(node),
                    locals: Vec::new(),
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
fn walk_markdown(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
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
                owner_type: None,
                trait_name: None,
                kind: SymbolKind::Variable,
                params: Vec::new(),
                return_type: None,
                signature: node_text(node, src)
                    .lines()
                    .next()
                    .unwrap_or("")
                    .trim()
                    .to_string(),
                span,
                locals: Vec::new(),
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
fn walk_proto(node: Node<'_>, src: &[u8], facts: &mut FileFacts) {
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
                                fields.push(FieldDef {
                                    init: None,
                                    name: node_text(id, src).to_string(),
                                    type_ref: named(member)
                                        .into_iter()
                                        .find(|c| c.kind() == "type")
                                        .map(|t| TypeRef::from_raw(node_text(t, src))),
                                    span: node_span(member),
                                });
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
                                    trait_name: None,
                                    kind: SymbolKind::Method,
                                    params: Vec::new(),
                                    return_type: io
                                        .next()
                                        .map(|t| TypeRef::from_raw(node_text(t, src))),
                                    signature: compact_signature(src, member, None),
                                    span: node_span(member),
                                    locals: Vec::new(),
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
                supertypes: Vec::new(),
                fields,
                span: node_span(node),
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
