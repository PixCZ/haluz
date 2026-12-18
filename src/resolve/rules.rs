//! Receiver-typing rules as Datalog, evaluated with `datafrog`: an add-on to the hand-written
//! call matching (`calls.rs`), switched per language by [`LangId::rules_mode`].
//!
//! The facts are the extractors' `FileFacts`, flattened into relations over ids: strings are
//! interned per run, receiver and type-source trees become expression nodes (`E*` relations).
//! The string functions the rules call (`head`, `targ`, `elem`, `is_type_name`) are relations
//! precomputed over every interned string. Each rule's Datalog text stands above the code that
//! implements it; `datafrog` has no rule syntax, so a rule is a join, an antijoin or a filter.
//! Negation is stratified by hand: a negated relation is complete before any rule reads it.
//!
//! Types are raw type texts, compared by their last path segment (`head`) like the resolver.

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

use datafrog::{Iteration, Relation};

use super::Confidence;
use crate::ir::{
    CallSite, FileFacts, LangId, RETURN_LOCAL, ReceiverExpr, SymbolKind, TypeKind, TypeSource,
    split_top_level,
};

type Id = u32;
/// A relation keyed by a pair of interned strings, ready to join on it.
type ByPair<V> = Relation<((Id, Id), V)>;

const WRAPPERS: &[&str] = &[
    "Option",
    "Result",
    "Box",
    "Arc",
    "Rc",
    "RefCell",
    "Cell",
    "Mutex",
    "RwLock",
    "Cow",
    "Ref",
    "RefMut",
    "MutexGuard",
    "RwLockReadGuard",
    "RwLockWriteGuard",
    "Pin",
    "Optional",
    "Task",
    "ValueTask",
    "Nullable",
    "Lazy",
    "Promise",
    "Readonly",
    "Partial",
    "Required",
    "shared_ptr",
    "unique_ptr",
    "weak_ptr",
    "optional",
    "Mono",
    "CompletableFuture",
    "Future",
    "Awaitable",
];
const PASSTHROUGH: &[&str] = &[
    "unwrap",
    "expect",
    "unwrap_or",
    "unwrap_or_else",
    "unwrap_or_default",
    "clone",
    "cloned",
    "copied",
    "as_ref",
    "as_mut",
    "as_deref",
    "as_deref_mut",
    "borrow",
    "borrow_mut",
    "lock",
    "read",
    "write",
    "to_owned",
    "deref",
    "deref_mut",
    "iter",
    "iter_mut",
    "into_iter",
    "ok",
    "take",
    "by_ref",
    "orElse",
    "orElseThrow",
    "orElseGet",
    "stream",
    "filter",
    "sorted",
    "distinct",
    "limit",
    "skip",
    "Where",
    "OrderBy",
    "OrderByDescending",
    "ToList",
    "ToArray",
    "AsEnumerable",
    "Skip",
    "Take",
    "Distinct",
    "slice",
    "concat",
    "reverse",
    "sort",
    "Value",
    "GetAwaiter",
    "GetResult",
    "ConfigureAwait",
];
const ELEM_METHODS: &[&str] = &[
    "get",
    "get_mut",
    "first",
    "last",
    "pop",
    "next",
    "first_mut",
    "findFirst",
    "findAny",
    "First",
    "FirstOrDefault",
    "Single",
    "SingleOrDefault",
    "Last",
    "LastOrDefault",
    "ElementAt",
    "find",
    "at",
    "shift",
    "iterator",
];
const NULLS: &[&str] = &["null", "undefined", "None", "nil", "void"];

fn targ_open(t: &str) -> Option<usize> {
    let lt = t.find('<');
    let br = t.find('[').filter(|&i| i > 0);
    match (lt, br) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

fn base_name(t: &str) -> &str {
    let end = targ_open(t).unwrap_or(t.len());
    let t = t
        .get(..end)
        .unwrap_or(t)
        .trim_end_matches(['?', '*', '&', '!', ' ']);
    t.rsplit("::")
        .next()
        .unwrap_or("")
        .rsplit('.')
        .next()
        .unwrap_or("")
        .trim()
}

fn targ_raw(t: &str, i: usize) -> Option<&str> {
    let open = targ_open(t)?;
    let close = if t.as_bytes().get(open) == Some(&b'<') {
        t.rfind('>')?
    } else {
        t.rfind(']')?
    };
    let args = split_top_level(t.get(open + 1..close)?, ',');
    args.into_iter()
        .map(str::trim)
        .filter(|a| !a.starts_with('\''))
        .nth(i)
}

fn peel(mut t: &str) -> &str {
    loop {
        let before = t;
        t = t.trim();
        for p in [
            "&",
            "mut ",
            "dyn ",
            "impl ",
            "*const ",
            "*mut ",
            "*",
            "const ",
            "readonly ",
        ] {
            t = t.strip_prefix(p).unwrap_or(t).trim_start();
        }
        t = t.trim_end_matches(['?', '*', '&', '!', ' ']);
        if let Some(r) = t.strip_prefix('\'') {
            t = r.trim_start_matches(|c: char| c.is_alphanumeric() || c == '_');
        }
        if t.contains('|') && targ_open(t).is_none_or(|o| t.find('|').is_some_and(|b| b < o)) {
            t = t
                .split('|')
                .map(str::trim)
                .find(|a| !NULLS.contains(a))
                .unwrap_or(t);
        }
        if WRAPPERS.contains(&base_name(t))
            && let Some(a) = targ_raw(t, 0)
        {
            t = a;
        }
        if t == before {
            return t;
        }
    }
}

fn head(t: &str) -> &str {
    let p = peel(t);
    if p.starts_with('[') || p.ends_with("[]") {
        return "";
    }
    base_name(p)
}

fn elem(t: &str) -> Option<&str> {
    let t = peel(t);
    if let Some(r) = t.strip_prefix("[]") {
        return Some(r);
    }
    if let Some(r) = t.strip_suffix("[]") {
        return Some(r);
    }
    if t.starts_with("map[") {
        return t.find(']').and_then(|i| t.get(i + 1..));
    }
    match t.strip_prefix('[') {
        Some(r) => r.trim_end_matches(']').split(';').next().map(str::trim),
        None => {
            let n = targ_open(t).map_or(0, |_| {
                (0..8).take_while(|&i| targ_raw(t, i).is_some()).count()
            });
            targ_raw(t, n.checked_sub(1)?)
        }
    }
}

/// Strings of one run, and what the rules' string functions give for each.
#[derive(Default)]
struct Strings<'a> {
    ids: HashMap<&'a str, Id>,
    strs: Vec<&'a str>,
}

impl<'a> Strings<'a> {
    fn id(&mut self, s: &'a str) -> Id {
        if let Some(&i) = self.ids.get(s) {
            return i;
        }
        let i = self.strs.len() as Id;
        self.strs.push(s);
        self.ids.insert(s, i);
        i
    }
}

/// The input relations: the facts of every loaded file of the query's language family.
#[derive(Default)]
struct Input {
    /// `CallRecv(c, e)`: call `c` (named like the query) has receiver expression `e`.
    call_recv: Vec<(Id, Id)>,
    /// `CallBare(c)`: call `c` has no receiver.
    call_bare: Vec<Id>,
    /// `CallIn(c, t)`: call `c` is inside type `t`.
    call_in: Vec<(Id, Id)>,
    /// `CallFile(c, fi)`, `TypeIn(fi, t)`: the file of a call, the types a file declares.
    call_file: Vec<(Id, Id)>,
    type_in: Vec<(Id, Id)>,
    /// `ESelf(e)`, `ESuper(e)`: `self`/`this`, `super`/`base`.
    e_self: Vec<Id>,
    e_super: Vec<Id>,
    /// `EName(e, n)`: a name; `EField(e, b, f)`: `b.f`; `ECall(e, b, m)`: `b.m()`;
    /// `ECallFree(e, m)`: `m()`; `ETy(e, t)`: a value of written type `t` (`new T`, a cast,
    /// a literal); `EElem(e, b)`: an element of `b`; `EAlt(e, b)`: one of several values.
    e_name: Vec<(Id, Id)>,
    e_field: Vec<(Id, Id, Id)>,
    e_call: Vec<(Id, Id, Id)>,
    e_call_free: Vec<(Id, Id)>,
    e_ty: Vec<(Id, Id)>,
    e_elem: Vec<(Id, Id)>,
    e_alt: Vec<(Id, Id)>,
    /// `EAt(e, s, at)`: the symbol and byte offset an expression is in.
    e_at: Vec<(Id, Id, usize)>,
    /// `Local(s, n, d, hi, v)`: a local `n` of symbol `s` declared at `d`, in scope until `hi`,
    /// bound to value `v` (a file's top-level scope is a symbol too, see `SymTop`).
    local: Vec<(Id, Id, usize, usize, Id)>,
    /// `Param(s, n, t)`: a typed parameter; `ParamName(s, n)`: any parameter.
    param: Vec<(Id, Id, Id)>,
    param_name: Vec<(Id, Id)>,
    /// `ExtOf(cls, m, x)`: static class `cls` declares extension method `m` of type `x`.
    ext_of: Vec<(Id, Id, Id)>,
    /// `SymOwner(s, o)`: symbol `s` is a member of `o`; `SymTop(s, t)`: `t` is its file's top
    /// level; `SymBound(s, p, b)`: type parameter `p` is bounded by `b` in `s`.
    sym_owner: Vec<(Id, Id)>,
    sym_top: Vec<(Id, Id)>,
    sym_bound: Vec<(Id, Id, Id)>,
    /// `Method(o, m, r, s)`: `o` declares method `m` returning `r` (`""` when unwritten).
    method: Vec<(Id, Id, Id, Id)>,
    /// `RetVal(m, s, v)`: unannotated function `m` (symbol `s`) returns value `v`.
    ret_val: Vec<(Id, Id, Id)>,
    /// `FnDef(m, r)`: a free function and its return type.
    fn_def: Vec<(Id, Id)>,
    /// `TypeDecl(t)`, `Implements(t, s)`, `TraitDef(t)`: declared types, supertypes, interfaces.
    type_decl: Vec<Id>,
    implements: Vec<(Id, Id)>,
    /// `SuperArg(t, s, i, a)`: `t` extends `s<.., a (i-th), ..>`; `TypeParam(t, i, p)`.
    super_arg: Vec<(Id, Id, usize, Id)>,
    type_param: Vec<(Id, usize, Id)>,
    /// `Field(o, f, t)`: a typed field; `FieldInit(o, f, v)`: an untyped one's initial value.
    field: Vec<(Id, Id, Id)>,
    field_init: Vec<(Id, Id, Id)>,
    /// `Alias(a, t)`: `type a = t`, `use t as a`; `ImportName(n)`: an imported name.
    alias: Vec<(Id, Id)>,
    import_name: Vec<Id>,
    trait_def: Vec<Id>,
}

/// Flattens receiver and type-source trees into expression facts.
struct Builder<'a> {
    s: Strings<'a>,
    i: Input,
    next: Id,
}

impl<'a> Builder<'a> {
    fn node(&mut self, s: Id, at: usize) -> Id {
        let e = self.next;
        self.next += 1;
        self.i.e_at.push((e, s, at));
        e
    }

    fn name(&mut self, n: &'a str, s: Id, at: usize) -> Id {
        let e = self.node(s, at);
        if matches!(n, "self" | "this" | "Self" | "Me" | "MyClass" | "static") {
            self.i.e_self.push(e);
        } else if matches!(n, "super" | "base" | "MyBase" | "parent") {
            self.i.e_super.push(e);
        } else {
            let n = self.s.id(n);
            self.i.e_name.push((e, n));
        }
        e
    }

    fn ty(&mut self, t: &'a str, s: Id, at: usize) -> Id {
        let e = self.node(s, at);
        let t = self.s.id(t);
        self.i.e_ty.push((e, t));
        e
    }

    fn field(&mut self, b: Id, f: &'a str, s: Id, at: usize) -> Id {
        let e = self.node(s, at);
        let f = self.s.id(f);
        self.i.e_field.push((e, b, f));
        e
    }

    fn elem(&mut self, b: Id, s: Id, at: usize) -> Id {
        let e = self.node(s, at);
        self.i.e_elem.push((e, b));
        e
    }

    fn call(&mut self, recv: Option<&'a ReceiverExpr>, m: &'a str, s: Id, at: usize) -> Id {
        let b = recv.map(|r| self.recv(r, s, at));
        let e = self.node(s, at);
        let m = self.s.id(m);
        match b {
            Some(b) => self.i.e_call.push((e, b, m)),
            None => self.i.e_call_free.push((e, m)),
        }
        e
    }

    fn recv(&mut self, r: &'a ReceiverExpr, s: Id, at: usize) -> Id {
        match r {
            ReceiverExpr::This => self.name("self", s, at),
            ReceiverExpr::Ident(n) => self.name(n, s, at),
            ReceiverExpr::FieldChain(v) => {
                let mut e = self.name(v.first().map_or("", String::as_str), s, at);
                for f in v.iter().skip(1) {
                    e = self.field(e, f, s, at);
                }
                e
            }
            ReceiverExpr::Constructed(t)
            | ReceiverExpr::Cast(t)
            | ReceiverExpr::Lookup { class: t, .. } => self.ty(t, s, at),
            ReceiverExpr::CallChain {
                receiver, method, ..
            } => self.call(receiver.as_deref(), method, s, at),
            ReceiverExpr::Element(b) => {
                let b = self.recv(b, s, at);
                self.elem(b, s, at)
            }
            ReceiverExpr::Field(b, f) => {
                let b = self.recv(b, s, at);
                self.field(b, f, s, at)
            }
            _ => self.node(s, at),
        }
    }

    fn source(&mut self, src: &'a TypeSource, s: Id, at: usize) -> Id {
        match src {
            TypeSource::Explicit(t) => self.ty(&t.raw, s, at),
            TypeSource::Constructed(t) => self.ty(t, s, at),
            TypeSource::Literal(p) => self.ty(p.canonical_name(), s, at),
            TypeSource::CallReturn {
                receiver, method, ..
            } => self.call(receiver.as_ref(), method, s, at),
            TypeSource::FieldAccess { receiver, field } => {
                let b = self.recv(receiver, s, at);
                self.field(b, field, s, at)
            }
            TypeSource::Alias(n) => self.name(n, s, at),
            TypeSource::ElementOf(r) => {
                let b = self.recv(r, s, at);
                self.elem(b, s, at)
            }
            TypeSource::Receiver(r) => self.recv(r, s, at),
            TypeSource::Branch(b) => self.source(b, s, at),
            TypeSource::OneOf(v) => {
                let e = self.node(s, at);
                for x in v {
                    let x = self.source(x, s, at);
                    self.i.e_alt.push((e, x));
                }
                e
            }
            _ => self.node(s, at),
        }
    }

    fn load_file(&mut self, f: &'a FileFacts, base: Id, hot: &[bool], fi: Id) {
        let top = base + f.symbols.len() as Id;
        for l in &f.top_locals {
            let v = self.source(&l.source, top, l.decl_byte);
            let n = self.s.id(&l.name);
            self.i
                .local
                .push((top, n, l.decl_byte, l.scope_span.end_byte, v));
        }
        for t in &f.types {
            let tn = self.s.id(&t.name);
            if matches!(t.kind, TypeKind::Trait | TypeKind::Interface) {
                self.i.trait_def.push(tn);
            }
            self.i.type_decl.push(tn);
            self.i.type_in.push((fi, tn));
            for sup in &t.supertypes {
                let h = self.s.id(head(sup));
                self.i.implements.push((tn, h));
            }
            for fd in &t.fields {
                let name = self.s.id(&fd.name);
                if let Some(tr) = &fd.type_ref {
                    let ty = self.s.id(&tr.raw);
                    self.i.field.push((tn, name, ty));
                } else if let Some(init) = &fd.init {
                    let v = self.source(init, top, fd.span.start_byte);
                    self.i.field_init.push((tn, name, v));
                }
            }
        }
        for (t, sup, args) in &f.generics.supers {
            let (t, sup) = (self.s.id(t), self.s.id(head(sup)));
            for (i, a) in args.iter().enumerate() {
                let a = self.s.id(a);
                self.i.super_arg.push((t, sup, i, a));
            }
        }
        for (t, ps) in &f.generics.params {
            let t = self.s.id(t);
            for (i, p) in ps.iter().enumerate() {
                let p = self.s.id(p);
                self.i.type_param.push((t, i, p));
            }
        }
        for (i, p, bd) in &f.generics.sym_bounds {
            let (p, bd) = (self.s.id(p), self.s.id(bd));
            self.i.sym_bound.push((base + *i as Id, p, bd));
        }
        for im in &f.imports {
            let l = self.s.id(&im.local_name);
            self.i.import_name.push(l);
            if im.local_name != im.original_name && im.local_name != "*" {
                let o = self.s.id(&im.original_name);
                self.i.alias.push((l, o));
            }
        }
        for (i, s) in f.symbols.iter().enumerate() {
            let id = base + i as Id;
            self.i.sym_top.push((id, top));
            let ret = self
                .s
                .id(s.return_type.as_ref().map_or("", |t| t.raw.as_str()));
            let name = self.s.id(&s.name);
            match &s.owner_type {
                Some(o) => {
                    let o = self.s.id(o);
                    if let Some(cls) = &s.trait_name {
                        let cls = self.s.id(cls);
                        self.i.ext_of.push((cls, name, o));
                    }
                    self.i.sym_owner.push((id, o));
                    self.i.method.push((o, name, ret, id));
                }
                None if s.kind != SymbolKind::Variable => self.i.fn_def.push((name, ret)),
                None => {}
            }
            if s.return_type.is_none()
                && let Some(l) = s.locals.iter().find(|l| l.name == RETURN_LOCAL)
            {
                let v = self.source(&l.source, id, l.decl_byte);
                self.i.ret_val.push((name, id, v));
            }
            if !hot.get(i).copied().unwrap_or(false) {
                continue;
            }
            for p in &s.params {
                let n = self.s.id(&p.name);
                self.i.param_name.push((id, n));
                if let Some(t) = &p.type_ref {
                    let t = self.s.id(&t.raw);
                    self.i.param.push((id, n, t));
                }
            }
            for l in s.locals.iter().filter(|l| l.name != RETURN_LOCAL) {
                let v = self.source(&l.source, id, l.decl_byte);
                let n = self.s.id(&l.name);
                self.i
                    .local
                    .push((id, n, l.decl_byte, l.scope_span.end_byte, v));
            }
        }
    }
}

fn method_call(src: &str, at: usize, name: &str) -> bool {
    let rest = src.get(at..).unwrap_or("");
    rest.find(name)
        .is_some_and(|i| rest[..i].trim_end().ends_with('.'))
}

/// The languages one query's rules see together, and their switches.
pub(super) fn family(l: LangId) -> (&'static [LangId], Flags) {
    use LangId::*;
    let (this, structural, ext) = (true, true, true);
    let f = |implicit_this, structural, extensions| Flags {
        implicit_this,
        structural,
        extensions,
        trait_supers: l == Rust,
    };
    match l {
        TypeScript | JavaScript => (&[TypeScript, JavaScript], f(false, false, false)),
        C | Cpp => (&[C, Cpp], f(this, false, false)),
        Java => (&[Java], f(this, false, false)),
        CSharp => (&[CSharp], f(this, false, ext)),
        VisualBasic => (&[VisualBasic], f(this, false, ext)),
        Kotlin => (&[Kotlin], f(this, false, false)),
        Ruby => (&[Ruby], f(this, false, false)),
        Go => (&[Go], f(false, structural, false)),
        Python => (&[Python], f(false, false, false)),
        Rust => (&[Rust], f(false, false, false)),
        _ => (&[], f(false, false, false)),
    }
}

/// Language switches: a bare call means `this.m()` (`implicit_this`), interfaces are satisfied
/// by their method sets (`structural`, Go), C#/VB extension methods (`extensions`), only a trait
/// is a supertype (`trait_supers`, Rust: `impl std::error::Error for E` names no repo `Error`).
#[derive(Debug, Clone, Copy)]
pub(super) struct Flags {
    implicit_this: bool,
    structural: bool,
    extensions: bool,
    trait_supers: bool,
}

/// A call the rules found: file index, call index, label.
type Hit = (usize, usize, Confidence);

/// Calls of `owner.name` (`owner` empty for a free function) among `files` (facts, source):
/// `(file index, call index, label)`, plus the type and function names whose declarations the
/// rules looked up (the next round loads the files declaring them), and the receiver types
/// they looked up as aliases only.
pub(super) fn callers(
    files: &[(&FileFacts, &str)],
    owner: &str,
    name: &str,
    flags: Flags,
    skip: &HashSet<(PathBuf, usize)>,
) -> (Vec<Hit>, Vec<String>, Vec<String>) {
    let mut b = Builder {
        s: Strings::default(),
        i: Input::default(),
        next: 0,
    };
    let mut sites = Vec::new();
    let mut sym_base: Id = 0;
    for (fi, (f, src)) in files.iter().enumerate() {
        let site =
            |c: &&CallSite| c.callee_name == name && !skip.contains(&(f.path.clone(), c.line));
        let mut hot = vec![false; f.symbols.len()];
        for c in f.calls.iter().filter(site) {
            if let Some(h) = c.enclosing_symbol.and_then(|i| hot.get_mut(i)) {
                *h = true;
            }
        }
        b.load_file(f, sym_base, &hot, fi as Id);
        for (ci, c) in f.calls.iter().enumerate().filter(|(_, c)| site(c)) {
            let id = sites.len() as Id;
            let top = sym_base + f.symbols.len() as Id;
            let s = c.enclosing_symbol.map_or(top, |i| sym_base + i as Id);
            b.i.call_file.push((id, fi as Id));
            if let Some(t) = &c.enclosing_type {
                let t = b.s.id(t);
                b.i.call_in.push((id, t));
            }
            match &c.receiver {
                Some(r) => {
                    let e = b.recv(r, s, c.byte_offset);
                    b.i.call_recv.push((id, e));
                }
                None if method_call(src, c.byte_offset, name) => {
                    let e = b.node(s, c.byte_offset);
                    b.i.call_recv.push((id, e));
                }
                None => b.i.call_bare.push(id),
            }
            sites.push((fi, ci));
        }
        sym_base += f.symbols.len() as Id + 1;
    }
    let (o, m) = (b.s.id(owner), b.s.id(name));
    let consts = Consts {
        o,
        m,
        empty: b.s.id(""),
        passthrough: PASSTHROUGH.iter().map(|p| b.s.id(p)).collect(),
        elem_methods: ELEM_METHODS.iter().map(|p| b.s.id(p)).collect(),
        f1: flags.implicit_this,
        f2: flags.structural,
        f3: flags.extensions,
        f4: flags.trait_supers,
    };
    let funcs = Funcs::new(&mut b.s);
    let (hits, wants, aliases) = solve(&b.i, &funcs, &consts);
    let label = |l: u8| match l {
        0 => Confidence::Exact,
        1 => Confidence::Hierarchy,
        2 => Confidence::Unresolved,
        _ => Confidence::Probable,
    };
    let out = hits
        .into_iter()
        .filter_map(|(c, l)| sites.get(c as usize).map(|&(fi, ci)| (fi, ci, label(l))))
        .collect();
    let names = |v: Vec<Id>| -> Vec<String> {
        (v.into_iter())
            .filter_map(|w| b.s.strs.get(w as usize))
            .map(|w| w.to_string())
            .collect()
    };
    (out, names(wants), names(aliases))
}

struct Consts {
    o: Id,
    m: Id,
    empty: Id,
    passthrough: HashSet<Id>,
    elem_methods: HashSet<Id>,
    f1: bool,
    f2: bool,
    f3: bool,
    f4: bool,
}

/// The string functions as relations over every interned string, closed under themselves
/// (`elem(elem(t))`, `head(targ(t, i))`).
struct Funcs {
    head: Relation<(Id, Id)>,
    head_pair: ByPair<()>,
    targ: Relation<((Id, usize), Id)>,
    elem: Relation<(Id, Id)>,
    has_elem: Relation<Id>,
    self_head: Relation<(Id, ())>,
    type_name: HashSet<Id>,
}

impl Funcs {
    fn new(s: &mut Strings) -> Self {
        let (mut head_v, mut targ_v, mut elem_v, mut type_name) =
            (Vec::new(), Vec::new(), Vec::new(), HashSet::new());
        let mut i = 0;
        while let Some(&t) = s.strs.get(i) {
            let id = i as Id;
            let h = head(t);
            if h.starts_with(|c: char| c.is_ascii_uppercase()) {
                type_name.insert(id);
            }
            head_v.push((id, s.id(h)));
            if let Some(el) = elem(t) {
                elem_v.push((id, s.id(el)));
            }
            let p = peel(t);
            for j in 0.. {
                let Some(a) = targ_raw(p, j) else { break };
                targ_v.push(((id, j), s.id(a)));
            }
            i += 1;
        }
        let self_ty = s.ids.get("Self").copied();
        let head = Relation::from_vec(head_v);
        Self {
            head_pair: Relation::from_iter(head.iter().map(|&(t, h)| ((t, h), ()))),
            self_head: Relation::from_iter(
                head.iter()
                    .filter(|&&(_, h)| Some(h) == self_ty)
                    .map(|&(t, _)| (t, ())),
            ),
            has_elem: Relation::from_iter(elem_v.iter().map(|&(t, _)| t)),
            head,
            targ: Relation::from_vec(targ_v),
            elem: Relation::from_vec(elem_v),
            type_name,
        }
    }
}

fn set<T: Ord + Copy>(r: &Relation<T>, x: T) -> bool {
    r.binary_search(&x).is_ok()
}

/// The values of key `k` in a relation sorted by key.
fn get<K: Ord + Copy, V: Ord + Copy>(r: &Relation<(K, V)>, k: K) -> impl Iterator<Item = V> + '_ {
    let from = r.partition_point(|(x, _)| *x < k);
    r.get(from..)
        .unwrap_or(&[])
        .iter()
        .take_while(move |(x, _)| *x == k)
        .map(|&(_, v)| v)
}

/// Runs the program to its fixpoint, stratum by stratum: each negated relation is complete
/// before a rule reads its complement. Returns each call's strongest label and the `Want` names.
fn solve(inp: &Input, f: &Funcs, k: &Consts) -> (Vec<(Id, u8)>, Vec<Id>, Vec<Id>) {
    let (o, m) = (k.o, k.m);
    let e_at: HashMap<Id, (Id, usize)> = inp.e_at.iter().map(|&(e, s, at)| (e, (s, at))).collect();
    let sym_owner = Relation::from_iter(inp.sym_owner.iter().copied());
    let owner_of = |s: Id| get(&sym_owner, s);
    // `EName(e, n), EAt(e, s, at)` keyed by `(s, n)`.
    let name_at: ByPair<(Id, usize)> = Relation::from_iter(
        inp.e_name
            .iter()
            .filter_map(|&(e, n)| e_at.get(&e).map(|&(s, at)| ((s, n), (e, at)))),
    );
    let local_by_sn: ByPair<(usize, usize, Id)> = Relation::from_iter(
        inp.local
            .iter()
            .map(|&(s, n, d, hi, v)| ((s, n), (d, hi, v))),
    );

    // ---- Scope: which local binding a name means.
    // Vis(e, d, v) <- EName(e, n), EAt(e, s, at), Local(s, n, d, hi, v), (d < at && at <= hi).
    let vis1 = Relation::from_join(&name_at, &local_by_sn, |_, &(e, at), &(d, hi, v)| {
        (e, d, v, at, hi)
    });
    // Vis(e, d, v) <- EName(e, n), EAt(e, s, at), SymTop(s, t), Local(t, n, d, hi, v),
    //     (d < at && at <= hi).
    let name_at_s: Relation<(Id, (Id, Id, usize))> =
        Relation::from_iter(name_at.iter().map(|&((s, n), (e, at))| (s, (n, e, at))));
    let sym_top = Relation::from_iter(inp.sym_top.iter().copied());
    let name_at_top: ByPair<(Id, usize)> =
        Relation::from_join(&name_at_s, &sym_top, |_, &(n, e, at), &t| ((t, n), (e, at)));
    let vis2 = Relation::from_join(&name_at_top, &local_by_sn, |_, &(e, at), &(d, hi, v)| {
        (e, d, v, at, hi)
    });
    let vis: Relation<(Id, usize, Id)> = Relation::from_iter(
        vis1.iter()
            .chain(vis2.iter())
            .filter(|&&(_, d, _, at, hi)| d < at && at <= hi)
            .map(|&(e, d, v, _, _)| (e, d, v)),
    );
    // Hidden(e, d) <- Vis(e, d, _), Vis(e, d2, _), (d2 > d).
    let vis_by_e: Relation<(Id, usize)> = Relation::from_iter(vis.iter().map(|&(e, d, _)| (e, d)));
    let hidden: Relation<(Id, usize)> = Relation::from_iter(
        Relation::from_join(&vis_by_e, &vis_by_e, |&e, &d, &d2| (e, d, d2))
            .iter()
            .filter(|&&(_, d, d2)| d2 > d)
            .map(|&(e, d, _)| (e, d)),
    );
    // Bound(e, v) <- Vis(e, d, v), !Hidden(e, d).
    let vis_by_ed: Relation<((Id, usize), Id)> =
        Relation::from_iter(vis.iter().map(|&(e, d, v)| ((e, d), v)));
    // (Filtered by hand: datafrog 2.0.1's `Relation::from_antijoin` reads only a relation's
    // "recent" tuples, which are always empty, and so returns nothing.)
    let bound: Relation<(Id, Id)> = Relation::from_iter(
        vis_by_ed
            .iter()
            .filter(|&&(ed, _)| !set(&hidden, ed))
            .map(|&((e, _), v)| (e, v)),
    );
    // HasLocal(e) <- Vis(e, _, _).
    let has_local: Relation<Id> = Relation::from_iter(vis.iter().map(|&(e, _, _)| e));
    // ParamHit(e) <- EName(e, n), EAt(e, s, _), ParamName(s, n).
    let param_name: ByPair<()> = Relation::from_iter(inp.param_name.iter().map(|&p| (p, ())));
    let param_hit: Relation<Id> = Relation::from_join(&name_at, &param_name, |_, &(e, _), _| e);

    // ---- Hierarchy: declared supertypes and, with structural interfaces (Go), every interface
    // whose methods the queried owner all defines.
    // Defines(o, m) <- Method(o, m, _, _).
    let defines: Relation<(Id, Id)> =
        Relation::from_iter(inp.method.iter().map(|&(o, m, _, _)| (o, m)));
    let trait_def: Relation<Id> = Relation::from_iter(inp.trait_def.iter().copied());
    let mut supers: Vec<(Id, Id)> = Vec::new();
    // Super(t, s) <- Implements(t, s).
    supers.extend(inp.implements.iter().copied());
    if k.f2 {
        // Lacks(o, i) <- Flag(2), Query(o, _), TraitDef(i), Method(i, m, _, _), !Defines(o, m).
        let lacks: Relation<Id> = Relation::from_iter(
            inp.method
                .iter()
                .filter(|&&(i, mm, _, _)| set(&trait_def, i) && !set(&defines, (o, mm)))
                .map(|&(i, _, _, _)| i),
        );
        // Super(o, i) <- Flag(2), Query(o, _), (!o.is_empty()), TraitDef(i), Method(i, _, _, _),
        //     !Lacks(o, i), (o != i).
        if o != k.empty {
            supers.extend(
                inp.method
                    .iter()
                    .map(|&(i, _, _, _)| i)
                    .filter(|&i| set(&trait_def, i) && !set(&lacks, i) && o != i)
                    .map(|i| (o, i)),
            );
        }
    }
    let supers = Relation::from_vec(supers);
    // Sub(t, s) <- Super(t, s).
    // Sub(t, s) <- Sub(t, x), Super(x, s).
    // (`sub_rev` holds `(s, t)`, keyed by the supertype the next step extends.)
    let sub: Relation<(Id, Id)> = {
        let mut it = Iteration::new();
        let sub_rev = it.variable::<(Id, Id)>("sub_rev");
        sub_rev.extend(supers.iter().map(|&(t, s)| (s, t)));
        while it.changed() {
            sub_rev.from_join(&sub_rev, &supers, |_, &t, &s| (s, t));
        }
        Relation::from_iter(sub_rev.complete().iter().map(|&(s, t)| (t, s)))
    };
    let sub_by_s: Relation<(Id, Id)> = Relation::from_iter(sub.iter().map(|&(t, s)| (s, t)));
    // FieldT(o, f, t) <- Field(o, f, t).
    // FieldT(o, f, t) <- Sub(o, s), Field(s, f, t).
    let field_by_o: Relation<(Id, (Id, Id))> =
        Relation::from_iter(inp.field.iter().map(|&(o, fl, t)| (o, (fl, t))));
    let field_t: ByPair<Id> = Relation::from_iter(
        field_by_o.iter().map(|&(o, (fl, t))| ((o, fl), t)).chain(
            Relation::from_join(&sub_by_s, &field_by_o, |_, &o, &(fl, t)| ((o, fl), t))
                .iter()
                .copied(),
        ),
    );
    // FieldV(o, f, v) <- FieldInit(o, f, v).
    // FieldV(o, f, v) <- Sub(o, s), FieldInit(s, f, v).
    let init_by_o: Relation<(Id, (Id, Id))> =
        Relation::from_iter(inp.field_init.iter().map(|&(o, fl, v)| (o, (fl, v))));
    let field_v: ByPair<Id> = Relation::from_iter(
        init_by_o.iter().map(|&(o, (fl, v))| ((o, fl), v)).chain(
            Relation::from_join(&sub_by_s, &init_by_o, |_, &o, &(fl, v)| ((o, fl), v))
                .iter()
                .copied(),
        ),
    );
    // FieldName(o, f) <- FieldT(o, f, _).
    // FieldName(o, f) <- FieldV(o, f, _).
    let field_name: ByPair<()> = Relation::from_iter(
        field_t
            .iter()
            .chain(field_v.iter())
            .map(|&(of, _)| (of, ())),
    );
    // HasField(e) <- Flag(1), EName(e, n), !HasLocal(e), !ParamHit(e), EAt(e, s, _),
    //     SymOwner(s, o), FieldName(o, n).
    let has_field: Relation<Id> = if k.f1 {
        let by_s: Relation<(Id, (Id, Id))> =
            Relation::from_iter(name_at.iter().map(|&((s, n), (e, _))| (s, (n, e))));
        let by_on = Relation::from_join(&by_s, &sym_owner, |_, &(n, e), &ow| ((ow, n), e));
        Relation::from_iter(
            Relation::from_join(&by_on, &field_name, |_, &e, _| e)
                .iter()
                .copied()
                .filter(|&e| !set(&has_local, e) && !set(&param_hit, e)),
        )
    } else {
        Relation::from_vec(Vec::new())
    };
    // MethodOf(o, m, r, s) <- Method(o, m, r, s).
    // MethodOf(t, m, r, s) <- Sub(t, tr), Method(tr, m, r, s).    (inherited and default methods)
    let method_by_o: Relation<(Id, (Id, Id, Id))> =
        Relation::from_iter(inp.method.iter().map(|&(ow, mm, r, s)| (ow, (mm, r, s))));
    let method_of: Relation<(Id, Id, Id, Id)> = Relation::from_iter(
        inp.method.iter().copied().chain(
            Relation::from_join(&sub_by_s, &method_by_o, |_, &t, &(mm, r, s)| (t, mm, r, s))
                .iter()
                .copied(),
        ),
    );

    // ---- Demand (magic set): type only the receivers of calls named like the query.
    // Need(e) <- Query(_, m), Call(c, m), CallRecv(c, e).    (every listed call is named `m`)
    // Need(b) <- Need(e), EField(e, b, _).
    // Need(b) <- Need(e), ECall(e, b, _).
    // Need(b) <- Need(e), EElem(e, b).
    // Need(b) <- Need(e), EAlt(e, b).
    // Need(v) <- Need(e), Bound(e, v).
    // Need(v) <- Need(e), EField(e, _, f), FieldInit(_, f, v).
    // Need(v) <- Need(e), EName(e, n), FieldInit(_, n, v).
    // Need(v) <- Need(e), ECall(e, _, m), RetVal(m, _, v).
    // Need(v) <- Need(e), ECallFree(e, m), RetVal(m, _, v).
    let init_by_f: Relation<(Id, Id)> =
        Relation::from_iter(inp.field_init.iter().map(|&(_, fl, v)| (fl, v)));
    let ret_by_m: Relation<(Id, Id)> =
        Relation::from_iter(inp.ret_val.iter().map(|&(mm, _, v)| (mm, v)));
    let field_by_f: Relation<(Id, Id)> =
        Relation::from_iter(inp.e_field.iter().map(|&(e, _, fl)| (fl, e)));
    let name_by_n: Relation<(Id, Id)> =
        Relation::from_iter(inp.e_name.iter().map(|&(e, n)| (n, e)));
    let call_by_m: Relation<(Id, Id)> =
        Relation::from_iter(inp.e_call.iter().map(|&(e, _, mm)| (mm, e)));
    let free_by_m: Relation<(Id, Id)> =
        Relation::from_iter(inp.e_call_free.iter().map(|&(e, mm)| (mm, e)));
    let step: Relation<(Id, Id)> = Relation::from_iter(
        inp.e_field
            .iter()
            .map(|&(e, b, _)| (e, b))
            .chain(inp.e_call.iter().map(|&(e, b, _)| (e, b)))
            .chain(inp.e_elem.iter().copied())
            .chain(inp.e_alt.iter().copied())
            .chain(bound.iter().copied())
            .chain(
                Relation::from_join(&field_by_f, &init_by_f, |_, &e, &v| (e, v))
                    .iter()
                    .copied(),
            )
            .chain(
                Relation::from_join(&name_by_n, &init_by_f, |_, &e, &v| (e, v))
                    .iter()
                    .copied(),
            )
            .chain(
                Relation::from_join(&call_by_m, &ret_by_m, |_, &e, &v| (e, v))
                    .iter()
                    .copied(),
            )
            .chain(
                Relation::from_join(&free_by_m, &ret_by_m, |_, &e, &v| (e, v))
                    .iter()
                    .copied(),
            ),
    );
    let need: Relation<Id> = {
        let mut it = Iteration::new();
        let need = it.variable::<(Id, ())>("need");
        need.extend(inp.call_recv.iter().map(|&(_, e)| (e, ())));
        while it.changed() {
            need.from_join(&need, &step, |_, _, &b| (b, ()));
        }
        Relation::from_iter(need.complete().iter().map(|&(e, ())| e))
    };
    let needed = |e: &Id| set(&need, *e);

    // `util::is_cross()`: a lowercase name that is no local, parameter or field is a module path.
    // ModPath(e) <- EName(e, n), !HasLocal(e), !ParamHit(e), !HasField(e), (!is_type_name(n)).
    let bare_name = |e: Id| !set(&has_local, e) && !set(&param_hit, e) && !set(&has_field, e);
    let mod_path: Relation<Id> = Relation::from_iter(
        inp.e_name
            .iter()
            .filter(|&&(e, n)| bare_name(e) && !f.type_name.contains(&n))
            .map(|&(e, _)| e),
    );

    // ---- Expression types.
    let param_by_sn: ByPair<Id> =
        Relation::from_iter(inp.param.iter().map(|&(s, n, t)| ((s, n), t)));
    let fn_def: Relation<(Id, Id)> = Relation::from_iter(inp.fn_def.iter().copied());
    let fn_ret = |mm: Id| get(&fn_def, mm).filter(|&r| r != k.empty);
    let type_decl: Relation<Id> = Relation::from_iter(inp.type_decl.iter().copied());
    let mut seeds: Vec<(Id, Id)> = Vec::new();
    for &(e, t) in inp.e_ty.iter().filter(|(e, _)| needed(e)) {
        // ExprType(e, t) <- Need(e), ETy(e, t), (head(t) != "Self").
        if !set(&f.self_head, (t, ())) {
            seeds.push((e, t));
        // ExprType(e, t) <- Need(e), ETy(e, x), (head(x) == "Self"), EAt(e, s, _), SymOwner(s, t).
        } else if let Some(&(s, _)) = e_at.get(&e) {
            seeds.extend(owner_of(s).map(|t| (e, t)));
        }
    }
    // ExprType(e, t) <- Need(e), ESelf(e), EAt(e, s, _), SymOwner(s, t).
    for &e in inp.e_self.iter().filter(|e| needed(e)) {
        if let Some(&(s, _)) = e_at.get(&e) {
            seeds.extend(owner_of(s).map(|t| (e, t)));
        }
    }
    // ExprType(e, t) <- Need(e), ESuper(e), EAt(e, s, _), SymOwner(s, o), Super(o, t).
    for &e in inp.e_super.iter().filter(|e| needed(e)) {
        if let Some(&(s, _)) = e_at.get(&e) {
            for ow in owner_of(s) {
                seeds.extend(get(&supers, ow).map(|t| (e, t)));
            }
        }
    }
    for &(e, n) in inp.e_name.iter().filter(|(e, _)| needed(e)) {
        let Some(&(s, _)) = e_at.get(&e) else {
            continue;
        };
        // ExprType(e, t) <- Need(e), EName(e, n), !HasLocal(e), EAt(e, s, _), Param(s, n, t).
        if !set(&has_local, e) {
            seeds.extend(get(&param_by_sn, (s, n)).map(|t| (e, t)));
        }
        // ExprType(e, t) <- Need(e), HasField(e), EName(e, n), EAt(e, s, _), SymOwner(s, o),
        //     FieldT(o, n, t).
        if set(&has_field, e) {
            for ow in owner_of(s) {
                seeds.extend(get(&field_t, (ow, n)).map(|t| (e, t)));
            }
        }
        // ExprType(e, n) <- Need(e), EName(e, n), !HasLocal(e), !ParamHit(e), !HasField(e),
        //     (is_type_name(n)).
        if bare_name(e) && f.type_name.contains(&n) {
            seeds.push((e, n));
        }
    }
    for &(e, mm) in inp.e_call_free.iter().filter(|(e, _)| needed(e)) {
        // ExprType(e, r) <- Need(e), ECallFree(e, m), FnDef(m, r), (!r.is_empty()).
        seeds.extend(fn_ret(mm).map(|r| (e, r)));
        // `Foo()` constructs in Python, Kotlin, Swift, Scala.
        // ExprType(e, m) <- Need(e), ECallFree(e, m), TypeDecl(m).
        if set(&type_decl, mm) {
            seeds.push((e, mm));
        }
    }
    // `service.New()`, `utils.load()`: a function called through a module or package name.
    // ExprType(e, r) <- Need(e), ECall(e, b, m), ModPath(b), FnDef(m, r), (!r.is_empty()).
    for &(e, b, mm) in inp.e_call.iter().filter(|(e, _, _)| needed(e)) {
        if set(&mod_path, b) {
            seeds.extend(fn_ret(mm).map(|r| (e, r)));
        }
    }

    // Static join inputs of the recursive rules, keyed by the expression whose type they read.
    let need_bound: Relation<(Id, Id)> = Relation::from_iter(
        bound
            .iter()
            .filter(|(e, _)| needed(e))
            .map(|&(e, v)| (v, e)),
    );
    let need_alt: Relation<(Id, Id)> = Relation::from_iter(
        inp.e_alt
            .iter()
            .filter(|(e, _)| needed(e))
            .map(|&(e, x)| (x, e)),
    );
    let need_field: Relation<(Id, (Id, Id))> = Relation::from_iter(
        inp.e_field
            .iter()
            .filter(|(e, _, _)| needed(e))
            .map(|&(e, b, fl)| (b, (e, fl))),
    );
    let need_elem: Relation<(Id, Id)> = Relation::from_iter(
        inp.e_elem
            .iter()
            .filter(|(e, _)| needed(e))
            .map(|&(e, b)| (b, e)),
    );
    let need_call: Relation<(Id, (Id, Id))> = Relation::from_iter(
        inp.e_call
            .iter()
            .filter(|(e, _, _)| needed(e))
            .map(|&(e, b, mm)| (b, (e, mm))),
    );
    let need_call_e: Relation<(Id, Id)> =
        Relation::from_iter(need_call.iter().map(|&(b, (e, _))| (b, e)));
    let need_elem_call: Relation<(Id, Id)> = Relation::from_iter(
        need_call
            .iter()
            .filter(|(_, (_, mm))| k.elem_methods.contains(mm))
            .map(|&(b, (e, _))| (b, e)),
    );
    let need_pass: Relation<(Id, Id)> = Relation::from_iter(
        need_call
            .iter()
            .filter(|(_, (_, mm))| k.passthrough.contains(mm))
            .map(|&(b, (e, _))| (b, e)),
    );
    // `ECallFree(e, m), RetVal(m, s, v), !SymOwner(s, _)`, keyed by `v`.
    let owned: HashSet<Id> = sym_owner.iter().map(|&(s, _)| s).collect();
    let free_ret: Relation<(Id, Id)> = Relation::from_iter(
        inp.ret_val
            .iter()
            .filter(|(_, s, _)| !owned.contains(s))
            .map(|&(mm, _, v)| (mm, v)),
    );
    let need_free_ret: Relation<(Id, Id)> = Relation::from_iter(
        Relation::from_join(
            &Relation::from_iter(
                inp.e_call_free
                    .iter()
                    .filter(|(e, _)| needed(e))
                    .map(|&(e, mm)| (mm, e)),
            ),
            &free_ret,
            |_, &e, &v| (v, e),
        )
        .iter()
        .copied(),
    );
    // `HasField(e), EName(e, n), EAt(e, s, _), SymOwner(s, o), FieldV(o, n, v)`, keyed by `v`.
    let mut need_field_v: Vec<(Id, Id)> = Vec::new();
    for &(e, n) in inp
        .e_name
        .iter()
        .filter(|(e, _)| needed(e) && set(&has_field, *e))
    {
        if let Some(&(s, _)) = e_at.get(&e) {
            for ow in owner_of(s) {
                need_field_v.extend(get(&field_v, (ow, n)).map(|v| (v, e)));
            }
        }
    }
    let need_field_v = Relation::from_vec(need_field_v);
    let field_direct: ByPair<Id> =
        Relation::from_iter(inp.field.iter().map(|&(h, fl, ft)| ((h, fl), ft)));
    // `Field(h, f, ft), TypeParam(h, i, p), (head(ft) == p)`: the field's type is parameter `i`.
    let type_param_by_t: Relation<(Id, (usize, Id))> =
        Relation::from_iter(inp.type_param.iter().map(|&(t, i, p)| (t, (i, p))));
    let field_tp: ByPair<usize> = Relation::from_iter(
        Relation::from_join(
            &Relation::from_iter(field_direct.iter().map(|&((h, fl), ft)| (h, (fl, ft)))),
            &type_param_by_t,
            |&h, &(fl, ft), &(i, p)| ((ft, p), (h, fl, i)),
        )
        .iter()
        .filter(|&&(fp, _)| set(&f.head_pair, (fp, ())))
        .map(|&(_, (h, fl, i))| ((h, fl), i)),
    );
    // Method returns with a non-empty return type, and those without one but a returned value.
    let method_ret: ByPair<(Id, Id)> = Relation::from_iter(
        method_of
            .iter()
            .filter(|&&(_, _, r, _)| r != k.empty)
            .map(|&(h, mm, r, s)| ((h, mm), (r, s))),
    );
    let ret_val_by_ms: ByPair<Id> =
        Relation::from_iter(inp.ret_val.iter().map(|&(mm, s, v)| ((mm, s), v)));
    let method_ret_val: ByPair<Id> = Relation::from_join(
        &Relation::from_iter(
            method_of
                .iter()
                .filter(|&&(_, _, r, _)| r == k.empty)
                .map(|&(h, mm, _, s)| ((mm, s), h)),
        ),
        &ret_val_by_ms,
        |&(mm, _), &h, &v| ((h, mm), v),
    );
    // `SymOwner(s, d), TypeParam(d, i, p), (head(r) == p)` for each method's `(r, s)`.
    let rs: Relation<(Id, Id)> = Relation::from_iter(method_ret.iter().map(|&(_, (r, s))| (s, r)));
    let rs_d = Relation::from_join(&rs, &sym_owner, |&s, &r, &d| (d, (r, s)));
    let ret_tp: ByPair<(Id, usize)> = Relation::from_iter(
        Relation::from_join(&rs_d, &type_param_by_t, |&d, &(r, s), &(i, p)| {
            ((r, p), (s, d, i))
        })
        .iter()
        .filter(|&&(rp, _)| set(&f.head_pair, (rp, ())))
        .map(|&((r, _), (s, d, i))| ((r, s), (d, i))),
    );
    // `p = head(r), SymBound(s, p, b)` for each method's `(r, s)`.
    let bound_by_sp: ByPair<Id> =
        Relation::from_iter(inp.sym_bound.iter().map(|&(s, p, b)| ((s, p), b)));
    let rs_p = Relation::from_join(
        &Relation::from_iter(rs.iter().map(|&(s, r)| (r, s))),
        &f.head,
        |&r, &s, &p| ((s, p), r),
    );
    let ret_bound: ByPair<Id> =
        Relation::from_join(&rs_p, &bound_by_sp, |&(s, _), &r, &b| ((r, s), b));
    let super_arg: Relation<((Id, Id, usize), Id)> =
        Relation::from_iter(inp.super_arg.iter().map(|&(t, s, i, a)| ((t, s, i), a)));
    let alias: Relation<(Id, Id)> = Relation::from_iter(inp.alias.iter().copied());

    let self_heads: Relation<Id> = Relation::from_iter(f.self_head.iter().map(|&(t, ())| t));
    let mut it = Iteration::new();
    let et = it.variable::<(Id, Id)>("expr_type");
    let et_by_t = it.variable::<(Id, Id)>("expr_type_by_type");
    let field_at = it.variable::<(Id, (Id, Id))>("field_of_type");
    let field_at_h = it.variable::<((Id, Id), (Id, Id))>("field_of_head");
    let field_tp_at = it.variable::<((Id, usize), Id)>("field_type_param");
    let field_v_at = it.variable::<(Id, Id)>("field_value");
    let elem_at = it.variable::<(Id, Id)>("element_of_type");
    let elem_call_at = it.variable::<(Id, Id)>("element_call_of_type");
    let call_at = it.variable::<(Id, (Id, Id))>("call_on_type");
    let call_at_h = it.variable::<((Id, Id), (Id, Id))>("call_on_head");
    let ret_val_at = it.variable::<(Id, Id)>("returned_value");
    let ret_of = it.variable::<((Id, Id), (Id, Id))>("ret_of");
    let ret_of_r = it.variable::<(Id, (Id, Id))>("ret_of_by_return");
    let ret_tp_at = it.variable::<((Id, Id), (Id, usize))>("ret_type_param");
    let ret_tp_t = it.variable::<(Id, (Id, Id, usize))>("ret_type_param_by_type");
    let ret_tp_arg = it.variable::<((Id, usize), Id)>("ret_type_arg");
    let ret_super_arg = it.variable::<((Id, Id, usize), Id)>("ret_super_arg");
    let alias_at = it.variable::<(Id, Id)>("alias_of_head");
    let erased = it.variable::<(Id, ())>("erased");
    et.extend(seeds);
    while it.changed() {
        // ExprType(e, t) <- Need(e), Bound(e, v), ExprType(v, t).
        et.from_join(&et, &need_bound, |_, &t, &e| (e, t));
        // ExprType(e, t) <- Need(e), HasField(e), EName(e, n), EAt(e, s, _), SymOwner(s, o),
        //     FieldV(o, n, v), ExprType(v, t).
        et.from_join(&et, &need_field_v, |_, &t, &e| (e, t));
        // ExprType(e, t) <- Need(e), EAlt(e, x), ExprType(x, t).
        et.from_join(&et, &need_alt, |_, &t, &e| (e, t));
        // Fields of a typed receiver, by the head of its type:
        field_at.from_join(&et, &need_field, |_, &t, &(e, fl)| (t, (e, fl)));
        field_at_h.from_join(&field_at, &f.head, |&t, &(e, fl), &h| ((h, fl), (e, t)));
        // ExprType(e, ft) <- Need(e), EField(e, b, f), ExprType(b, t), let h = head(t),
        //     FieldT(h, f, ft).
        et.from_join(&field_at_h, &field_t, |_, &(e, _), &ft| (e, ft));
        // A field typed by a type parameter takes the receiver's argument (`SutProvider<T>.Sut`).
        // ExprType(e, a) <- Need(e), EField(e, b, f), ExprType(b, t), let h = head(t),
        //     Field(h, f, ft), TypeParam(h, i, p), (head(ft) == p), let Some(a) = targ(t, i).
        field_tp_at.from_join(&field_at_h, &field_tp, |_, &(e, t), &i| ((t, i), e));
        et.from_join(&field_tp_at, &f.targ, |_, &e, &a| (e, a));
        // ExprType(e, ft) <- Need(e), EField(e, b, f), ExprType(b, t), let h = head(t),
        //     FieldV(h, f, v), ExprType(v, ft).
        field_v_at.from_join(&field_at_h, &field_v, |_, &(e, _), &v| (v, e));
        et.from_join(&field_v_at, &et, |_, &e, &ft| (e, ft));
        // ExprType(e, el) <- Need(e), EElem(e, b), ExprType(b, t), let Some(el) = elem(t).
        elem_at.from_join(&et, &need_elem, |_, &t, &e| (t, e));
        et.from_join(&elem_at, &f.elem, |_, &e, &el| (e, el));
        // Go's extractor records `[]*T{}` and `map[K]*T{}` literals as `T`.
        // ExprType(e, t) <- Flag(2), Need(e), EElem(e, b), ExprType(b, t), (elem(t).is_none()).
        if k.f2 {
            et.from_antijoin(&elem_at, &f.has_elem, |&t, &e| (e, t));
        }
        // ExprType(e, el) <- Need(e), ECall(e, b, m), ElemMethod(m), ExprType(b, t),
        //     let Some(el) = elem(t).
        elem_call_at.from_join(&et, &need_elem_call, |_, &t, &e| (t, e));
        et.from_join(&elem_call_at, &f.elem, |_, &e, &el| (e, el));
        // ExprType(e, t) <- Need(e), ECall(e, b, m), Passthrough(m), ExprType(b, t).
        et.from_join(&et, &need_pass, |_, &t, &e| (e, t));
        // ExprType(e, t) <- Need(e), ECallFree(e, m), RetVal(m, s, v), !SymOwner(s, _),
        //     ExprType(v, t).
        et.from_join(&et, &need_free_ret, |_, &t, &e| (e, t));
        // Method returns: `Self` is the receiver, a type parameter the receiver's argument for it
        // (or the subtype's argument for an inherited method), else the parameter's bound.
        // RetOf(e, t, r, s) <- Need(e), ECall(e, b, m), ExprType(b, t), let h = head(t),
        //     MethodOf(h, m, r, s), (!r.is_empty()).
        call_at.from_join(&et, &need_call, |_, &t, &(e, mm)| (t, (e, mm)));
        call_at_h.from_join(&call_at, &f.head, |&t, &(e, mm), &h| ((h, mm), (e, t)));
        ret_of.from_join(&call_at_h, &method_ret, |_, &(e, t), &(r, s)| {
            ((r, s), (e, t))
        });
        ret_of_r.from_map(&ret_of, |&((r, _), (e, t))| (r, (e, t)));
        // ExprType(e, r) <- RetOf(e, _, r, _), (head(r) != "Self").
        et.from_antijoin(&ret_of_r, &self_heads, |&r, &(e, _)| (e, r));
        // ExprType(e, t) <- RetOf(e, t, r, _), (head(r) == "Self").
        et.from_join(&ret_of_r, &f.self_head, |_, &(e, t), _| (e, t));
        // ExprType(e, a) <- RetOf(e, t, r, s), SymOwner(s, d), TypeParam(d, i, p),
        //     (head(r) == p), (head(t) == d), let Some(a) = targ(t, i).
        ret_tp_at.from_join(&ret_of, &ret_tp, |_, &(e, t), &(d, i)| ((t, d), (e, i)));
        ret_tp_arg.from_join(&ret_tp_at, &f.head_pair, |&(t, _), &(e, i), _| ((t, i), e));
        et.from_join(&ret_tp_arg, &f.targ, |_, &e, &a| (e, a));
        // ExprType(e, a) <- RetOf(e, t, r, s), SymOwner(s, d), TypeParam(d, i, p),
        //     (head(r) == p), let h = head(t), SuperArg(h, d, i, a).
        ret_tp_t.from_map(&ret_tp_at, |&((t, d), (e, i))| (t, (e, d, i)));
        ret_super_arg.from_join(&ret_tp_t, &f.head, |_, &(e, d, i), &h| ((h, d, i), e));
        et.from_join(&ret_super_arg, &super_arg, |_, &e, &a| (e, a));
        // ExprType(e, b) <- RetOf(e, _, r, s), let p = head(r), SymBound(s, p, b).
        et.from_join(&ret_of, &ret_bound, |_, &(e, _), &b| (e, b));
        // ExprType(e, rt) <- Need(e), ECall(e, b, m), ExprType(b, t), let h = head(t),
        //     MethodOf(h, m, r, s), (r.is_empty()), RetVal(m, s, v), ExprType(v, rt).
        ret_val_at.from_join(&call_at_h, &method_ret_val, |_, &(e, _), &v| (v, e));
        et.from_join(&ret_val_at, &et, |_, &e, &rt| (e, rt));
        // Typed only by a bound: the concrete type was lost, the call dispatches through the trait.
        // Erased(e) <- RetOf(e, _, r, s), let p = head(r), SymBound(s, p, _).
        erased.from_join(&ret_of, &ret_bound, |_, &(e, _), _| (e, ()));
        // Erased(e) <- Need(e), Bound(e, v), Erased(v).
        erased.from_join(&erased, &need_bound, |_, _, &e| (e, ()));
        // Erased(e) <- Need(e), ECall(e, b, _), Erased(b).
        erased.from_join(&erased, &need_call_e, |_, _, &e| (e, ()));
        // Erased(e) <- Need(e), EField(e, b, _), Erased(b).
        erased.from_join(&erased, &need_field, |_, _, &(e, _)| (e, ()));
        // `type A = B` and `use x::B as A` (re-exports included), chained.
        // ExprType(e, a) <- ExprType(e, t), let h = head(t), Alias(h, a).
        et_by_t.from_map(&et, |&(e, t)| (t, e));
        alias_at.from_join(&et_by_t, &f.head, |_, &e, &h| (h, e));
        et.from_join(&alias_at, &alias, |_, &e, &a| (e, a));
    }
    let expr_type: Relation<(Id, Id)> = et.complete();
    let erased: Relation<Id> = Relation::from_iter(erased.complete().iter().map(|&(e, ())| e));
    // `ExprType(e, t), h = head(t)`.
    let expr_head: Relation<(Id, Id)> = Relation::from_join(
        &Relation::from_iter(expr_type.iter().map(|&(e, t)| (t, e))),
        &f.head,
        |_, &e, &h| (e, h),
    );

    // ---- Receivers from outside: a receiver reached through a function or type the repository
    // does not declare has a type from outside, so it is no candidate for an untyped call.
    // LocalName(s, n) <- Local(s, n, _, _, _).
    let local_name: HashSet<(Id, Id)> = inp.local.iter().map(|&(s, n, ..)| (s, n)).collect();
    let param_names: HashSet<(Id, Id)> = inp.param_name.iter().copied().collect();
    let fn_names: HashSet<Id> = fn_def.iter().map(|&(mm, _)| mm).collect();
    let import_name: Relation<Id> = Relation::from_iter(inp.import_name.iter().copied());
    let undeclared_head = |b: Id| get(&expr_head, b).any(|h| !set(&type_decl, h));
    let mut ext_seed: Vec<(Id, ())> = Vec::new();
    // Ext(e) <- Need(e), ECallFree(e, m), EAt(e, s, _), !LocalName(s, m), !ParamName(s, m),
    //     !FnDef(m, _), !TypeDecl(m).
    for &(e, mm) in inp.e_call_free.iter().filter(|(e, _)| needed(e)) {
        if let Some(&(s, _)) = e_at.get(&e)
            && !local_name.contains(&(s, mm))
            && !param_names.contains(&(s, mm))
            && !fn_names.contains(&mm)
            && !set(&type_decl, mm)
        {
            ext_seed.push((e, ()));
        }
    }
    // Ext(e) <- Need(e), ECall(e, b, _), ExprType(b, t), let h = head(t), !TypeDecl(h).
    for &(e, b, _) in inp.e_call.iter().filter(|(e, _, _)| needed(e)) {
        if undeclared_head(b) {
            ext_seed.push((e, ()));
        }
    }
    // Ext(e) <- Need(e), EName(e, n), !HasLocal(e), !ParamHit(e), !HasField(e), ImportName(n),
    //     !TypeDecl(n).
    for &(e, n) in inp.e_name.iter().filter(|(e, _)| needed(e)) {
        if bare_name(e) && set(&import_name, n) && !set(&type_decl, n) {
            ext_seed.push((e, ()));
        }
    }
    // Ext(e) <- Need(e), EField(e, b, _), ExprType(b, t), let h = head(t), !TypeDecl(h).
    for &(e, b, _) in inp.e_field.iter().filter(|(e, _, _)| needed(e)) {
        if undeclared_head(b) {
            ext_seed.push((e, ()));
        }
    }
    let ext: Relation<Id> = {
        let mut it = Iteration::new();
        let ext = it.variable::<(Id, ())>("ext");
        ext.extend(ext_seed);
        while it.changed() {
            // Ext(e) <- Need(e), ECall(e, b, _), Ext(b).
            ext.from_join(&ext, &need_call_e, |_, _, &e| (e, ()));
            // Ext(e) <- Need(e), EField(e, b, _), Ext(b).
            ext.from_join(&ext, &need_field, |_, _, &(e, _)| (e, ()));
            // Ext(e) <- Need(e), Bound(e, v), Ext(v).
            ext.from_join(&ext, &need_bound, |_, _, &e| (e, ()));
        }
        Relation::from_iter(ext.complete().iter().map(|&(e, ())| e))
    };

    // ---- The receiver type of each call.
    // RecvTy(c, h) <- Query(_, m), Call(c, m), CallRecv(c, e), ExprType(e, t), let h = head(t),
    //     (!h.is_empty()).
    let recv_by_e: Relation<(Id, Id)> =
        Relation::from_iter(inp.call_recv.iter().map(|&(c, e)| (e, c)));
    let mut recv_ty: Vec<(Id, Id)> =
        Relation::from_join(&recv_by_e, &expr_head, |_, &c, &h| (c, h))
            .iter()
            .copied()
            .filter(|&(_, h)| h != k.empty)
            .collect();
    let call_in: Relation<(Id, Id)> = Relation::from_iter(inp.call_in.iter().copied());
    let defines_m = |t: Id| set(&defines, (t, m));
    if k.f1 && o != k.empty {
        // Implicit `this`: a bare call inside a class calls its own (or an inherited) method.
        // RecvTy(c, t) <- Flag(1), Query(o, m), (!o.is_empty()), Call(c, m), CallBare(c),
        //     CallIn(c, t).
        // ... or, when that type has no such method, an outer type of the same file that does.
        // InnerHas(c) <- CallBare(c), Call(c, m), CallIn(c, t), MethodOf(t, m, _, _).
        // RecvTy(c, t) <- Flag(1), Query(o, m), (!o.is_empty()), Call(c, m), CallBare(c),
        //     !InnerHas(c), CallFile(c, fi), TypeIn(fi, t), Defines(t, m).
        let method_of_m: HashSet<Id> = method_of
            .iter()
            .filter(|&&(_, mm, _, _)| mm == m)
            .map(|&(t, ..)| t)
            .collect();
        let type_in: Relation<(Id, Id)> = Relation::from_iter(inp.type_in.iter().copied());
        let call_file: Relation<(Id, Id)> = Relation::from_iter(inp.call_file.iter().copied());
        for &c in &inp.call_bare {
            let ins: Vec<Id> = get(&call_in, c).collect();
            recv_ty.extend(ins.iter().map(|&t| (c, t)));
            if ins.iter().any(|t| method_of_m.contains(t)) {
                continue;
            }
            for fi in get(&call_file, c) {
                let types = get(&type_in, fi).filter(|&t| defines_m(t));
                recv_ty.extend(types.map(|t| (c, t)));
            }
        }
    }
    let recv_ty = Relation::from_vec(recv_ty);
    // Typed(c) <- RecvTy(c, _).
    let typed: HashSet<Id> = recv_ty.iter().map(|&(c, _)| c).collect();

    // ---- Hits: 0 exact, 1 hierarchy, 2 unresolved, 3 probable.
    let mut hits: Vec<(Id, u8)> = Vec::new();
    let recv_of: HashMap<Id, Id> = inp.call_recv.iter().copied().collect();
    let call_bare: HashSet<Id> = inp.call_bare.iter().copied().collect();
    let is_sub = |t: Id, s: Id| set(&sub, (t, s));
    for &(c, x) in recv_ty.iter() {
        if x == o {
            // Hit(c, 0) <- Query(o, m), Call(c, m), RecvTy(c, o), CallRecv(c, e), !Erased(e).
            // Hit(c, 1) <- Query(o, m), Call(c, m), RecvTy(c, o), CallRecv(c, e), Erased(e).
            if let Some(&e) = recv_of.get(&c) {
                hits.push((c, if set(&erased, e) { 1 } else { 0 }));
            }
            // Hit(c, 0) <- Query(o, m), Call(c, m), RecvTy(c, o), CallBare(c).
            if call_bare.contains(&c) {
                hits.push((c, 0));
            }
        }
        // Hit(c, 0) <- Query(o, m), Call(c, m), RecvTy(c, x), Sub(x, o), !Defines(x, m).
        // Hit(c, 1) <- Query(o, m), Call(c, m), RecvTy(c, x), Sub(x, o), Defines(x, m).
        if is_sub(x, o) {
            hits.push((c, if defines_m(x) { 1 } else { 0 }));
        }
        // Hit(c, 1) <- Query(o, m), Call(c, m), RecvTy(c, tr), Sub(o, tr), Defines(tr, m),
        //     (!Flag(4) or TraitDef(tr)).
        if is_sub(o, x) && defines_m(x) && (!k.f4 || set(&trait_def, x)) {
            hits.push((c, 1));
        }
        // A value known only by its bound (`S: Store`) may be the queried implementor.
        // Hit(c, 3) <- Query(o, m), Call(c, m), RecvTy(c, tr), TraitDef(tr), Sub(o, tr),
        //     Defines(o, m), !Defines(tr, m).
        if set(&trait_def, x) && is_sub(o, x) && defines_m(o) && !defines_m(x) {
            hits.push((c, 3));
        }
    }
    // Hit(c, 0) <- Query(o, m), (o.is_empty()), Call(c, m), CallBare(c), FnDef(m, _).
    if o == k.empty && fn_names.contains(&m) {
        hits.extend(inp.call_bare.iter().map(|&c| (c, 0)));
    }
    // C#/VB extension methods: the receiver is the extended (`this`) parameter.
    if k.f3 {
        for &(_, _, x) in inp
            .ext_of
            .iter()
            .filter(|&&(cls, mm, _)| cls == o && mm == m)
        {
            for &(c, t) in recv_ty.iter() {
                // Hit(c, 0) <- Flag(3), Query(o, m), ExtOf(o, m, x), Call(c, m), RecvTy(c, x).
                // Hit(c, 0) <- Flag(3), Query(o, m), ExtOf(o, m, x), Call(c, m), RecvTy(c, t),
                //     Sub(t, x).
                if t == x || is_sub(t, x) {
                    hits.push((c, 0));
                }
                // Hit(c, 3) <- Flag(3), Query(o, m), ExtOf(o, m, x), !TypeDecl(x), Call(c, m),
                //     RecvTy(c, t), !TypeDecl(t), (t != x).
                if !set(&type_decl, x) && !set(&type_decl, t) && t != x {
                    hits.push((c, 3));
                }
            }
            // Hit(c, 3) <- Flag(3), Query(o, m), ExtOf(o, m, x), !TypeDecl(x), Call(c, m),
            //     CallRecv(c, _), !Typed(c).
            if !set(&type_decl, x) {
                let untyped = inp.call_recv.iter().filter(|(c, _)| !typed.contains(c));
                hits.extend(untyped.map(|&(c, _)| (c, 3)));
            }
        }
    }
    // Hit(c, 0) <- Query(o, m), (o.is_empty()), Call(c, m), CallRecv(c, e), ModPath(e),
    //     FnDef(m, _).
    if o == k.empty && fn_names.contains(&m) {
        let modp = inp.call_recv.iter().filter(|&&(_, e)| set(&mod_path, e));
        hits.extend(modp.map(|&(c, _)| (c, 0)));
    }
    // An untyped receiver: listed only when no unrelated repository type defines the name.
    // Related(o, x) <- Query(o, _), Sub(o, x).
    // Related(o, x) <- Query(o, _), Sub(x, o).
    // Ambiguous(m) <- Query(o, m), Defines(x, m), (x != o), !Related(o, x).
    // Hit(c, 2) <- Query(o, m), (!o.is_empty()), Call(c, m), CallRecv(c, e), !Typed(c),
    //     !Ambiguous(m), !Ext(e).
    let ambiguous = defines
        .iter()
        .any(|&(x, mm)| mm == m && x != o && !is_sub(o, x) && !is_sub(x, o));
    if o != k.empty && !ambiguous {
        let untyped = inp
            .call_recv
            .iter()
            .filter(|(c, e)| !typed.contains(c) && !set(&ext, *e));
        hits.extend(untyped.map(|&(c, _)| (c, 2)));
    }
    hits.sort_unstable();
    let mut best: Vec<(Id, u8)> = Vec::new();
    for (c, l) in hits {
        match best.last_mut() {
            Some((pc, pl)) if *pc == c => *pl = (*pl).min(l),
            _ => best.push((c, l)),
        }
    }

    // ---- Names whose declarations the rules looked up: the next round loads their files.
    // A base's type is looked up for the member read on it, until a loaded type declares it
    // (an element has no name: its base's type is looked up). A receiver's own type matters
    // only as an alias the loaded files do not declare (`use x::Engine as Motor`).
    // Known(t, f) <- MethodOf(t, f, _, _).
    // Known(t, f) <- FieldName(t, f).
    // Ask(h, f) <- Need(e), EField(e, b, f), ExprType(b, t), let h = head(t), !Known(h, f).
    // Ask(h, f) <- Need(e), ECall(e, b, f), ExprType(b, t), let h = head(t), !Known(h, f).
    // Ask(h, "") <- Need(e), EElem(e, b), ExprType(b, t), let h = head(t).
    // Ask(tr, f) <- Ask(t, f), Implements(t, tr).
    // Want(h) <- Ask(h, _).
    // Want(m) <- Need(e), ECallFree(e, m).
    // Want(m) <- Query(_, m), Hit(_, 2).    (an untyped call counts while no other type has `m`)
    // AliasWant(h) <- CallRecv(_, e), ExprType(e, t), let h = head(t), !TypeDecl(h).
    let known: HashSet<(Id, Id)> = (method_of.iter().map(|&(t, mm, _, _)| (t, mm)))
        .chain(field_name.iter().map(|&(tf, ())| tf))
        .collect();
    let reads = (inp.e_field.iter().chain(inp.e_call.iter()).copied())
        .chain(inp.e_elem.iter().map(|&(e, b)| (e, b, k.empty)))
        .filter(|(e, _, _)| needed(e));
    let mut ask: Vec<(Id, Id)> = Vec::new();
    for (_, b, fl) in reads {
        ask.extend(
            get(&expr_head, b)
                .filter(|&h| !known.contains(&(h, fl)))
                .map(|h| (h, fl)),
        );
    }
    let implements: Relation<(Id, Id)> = Relation::from_iter(inp.implements.iter().copied());
    let wants: Relation<Id> = {
        let mut it = Iteration::new();
        let ask_v = it.variable::<(Id, Id)>("ask");
        ask_v.extend(ask);
        while it.changed() {
            ask_v.from_join(&ask_v, &implements, |_, &fl, &tr| (tr, fl));
        }
        let free = (inp.e_call_free.iter())
            .filter(|(e, _)| needed(e))
            .map(|&(_, mm)| mm)
            .chain(best.iter().any(|&(_, l)| l == 2).then_some(m));
        Relation::from_iter(ask_v.complete().iter().map(|&(h, _)| h).chain(free))
    };
    let aliases = (inp.call_recv.iter())
        .flat_map(|&(_, e)| get(&expr_head, e))
        .filter(|&h| !set(&type_decl, h))
        .collect();
    (best, wants.iter().copied().collect(), aliases)
}
