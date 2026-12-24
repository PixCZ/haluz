//! TypeScript and JavaScript: `ExprType(e, t)` stratified by expression, as C#'s `terms` are:
//! each expression is typed once, after its parts, and a rule may ask what is not known of them.
//! Types are structures (`text::Ty`), not texts; a name is resolved only when a rule needs its
//! members, so a file loads no declaration that no receiver leads to.
//!
//! What another file declares arrives in rounds: a name bound by an import or by no declaration
//! in sight is a [`Need`]; the session loads its declaration and the rules run again.

mod ask;
mod judge;
mod lib;
mod text;

use std::collections::{HashMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::rc::Rc;

pub(in crate::resolve) use self::ask::{Answer, Meant, Place, Round, meanings, types};
pub(in crate::resolve) use self::judge::{Settled, callers, may_alias};
pub(in crate::resolve) use self::lib::array_own;
use self::text::{Env, Member, Scope, Sig, Ty, close, ident, merged, parse, split, subst, union};
use crate::ir::{
    ArgExpr, CallSite, FileFacts, LangId, LocalBinding, MOD_NAMESPACE, MOD_NO_BODY, MOD_PRIVATE,
    MOD_PROTECTED, MOD_PUBLIC, MOD_RETURNED, MOD_STATIC, MODULE_VALUE, RETURN_LOCAL, ReceiverExpr,
    SymbolKind, TypeKind, TypeSource, normalize_type_name,
};
use crate::lang::ts_js::TS_NAMESPACE;
use crate::lang::web::is_component;
use crate::resolve::infer::local_with_branches;

/// What a round lacked.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::resolve) enum Need {
    /// The export `.2` (`*`: the module itself) of the module `.1` as file `.0` names it.
    Import(PathBuf, String, String),
    /// The declarations of a name no import and no declaration of its file binds.
    Name(String),
}

/// What an import binds: the declarations (file, local name there), several when the specifier
/// does not tell them apart; none of an `external` package's. `foreign`: that it is a package
/// is known, not a bundler's alias (`@app/state`) no config here explains.
#[derive(Clone, Debug, Default)]
pub(in crate::resolve) struct Bound {
    pub(in crate::resolve) homes: Vec<(PathBuf, String)>,
    pub(in crate::resolve) external: bool,
    pub(in crate::resolve) foreign: bool,
}

pub(in crate::resolve) type Binds = HashMap<(PathBuf, String, String), Bound>;

/// Expressions typed at once, one inside the other.
const MAX_DEPTH: usize = 90;
/// How often an alias is read inside its own reading.
const MAX_EXPAND: usize = 6;
/// Supertypes, aliases and unions followed for one member.
const MAX_WALK: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Home<'a> {
    File(usize),
    /// Declared for every file (a script, `declare global`).
    Global,
    /// `declare module "pkg"` of a package.
    Package(&'a str),
}

/// What a name declares in a home's namespace.
#[derive(Clone, Copy)]
enum Item {
    Sym(usize, usize),
    Type(usize),
    Space,
}

/// A class, interface, enum, alias or const object with every declaration merged into it.
struct Decl<'a> {
    name: &'a str,
    home: usize,
    chain: Rc<str>,
    /// (file, type) of each part; none for a constructor function's prototype.
    parts: Vec<(usize, usize)>,
    kind: TypeKind,
    /// The function it is declared in.
    inside: Option<(usize, usize)>,
}

/// A file's symbols as a tree of spans.
struct Tree {
    /// (start, end, symbol, parent's place in this list), by start.
    spans: Vec<(usize, usize, usize, Option<usize>)>,
}

/// A typed expression and how it was typed.
type Typed = (Ty, String);

/// What a scope declares under each name.
type Names<'a> = HashMap<&'a str, Vec<Item>>;

/// Home, namespace path, name and enclosing function: declarations that share all four merge.
type DeclKey<'a> = (usize, Rc<str>, &'a str, Option<usize>);

/// Where an expression stands.
#[derive(Clone, Copy, PartialEq)]
struct At {
    f: usize,
    byte: usize,
}

/// A member of a receiver's type.
struct Found {
    ty: Ty,
    /// The declaration that has it, and its functions there.
    decl: Option<usize>,
    syms: Vec<(usize, usize)>,
    /// Read off an index signature.
    index: bool,
}

struct Ts<'a> {
    files: &'a [(&'a FileFacts, &'a str)],
    binds: &'a Binds,
    index: HashMap<&'a Path, usize>,
    homes: Vec<Home<'a>>,
    file_home: Vec<usize>,
    trees: Vec<Tree>,
    decls: Vec<Decl<'a>>,
    /// The declaration of each file's types.
    decl_of: HashMap<(usize, usize), usize>,
    items: HashMap<(usize, Rc<str>), Names<'a>>,
    methods: HashMap<(usize, &'a str), Vec<(usize, usize)>>,
    /// The symbols of a file by name and owner: a function and its overloads.
    groups: HashMap<(usize, &'a str, Option<&'a str>), Vec<usize>>,
    calls: HashMap<(usize, &'a str), Vec<usize>>,
    // What is typed once, and how much was lacking for it.
    locals: HashMap<(usize, usize, &'a str), (Option<Typed>, usize)>,
    returns: HashMap<(usize, usize), (Ty, usize)>,
    names: HashMap<(usize, usize, Rc<str>), (Ty, usize)>,
    supers: HashMap<usize, (Rc<Vec<Ty>>, usize)>,
    /// What a function gives its callback argument `.1` as parameter `.2`.
    given: HashMap<(Ty, usize, Option<usize>), (Ty, usize)>,
    /// The types of call chains, by the place and a hash of the chain.
    chains: HashMap<(usize, usize, u64), (Typed, usize)>,
    /// Whether a class has all that an object type requires.
    conforming: HashMap<(usize, Ty), (bool, usize)>,
    /// The type texts read at a place.
    read: HashMap<(usize, usize), HashMap<String, Ty>>,
    /// The call being judged when no type is around it, and the type it belongs to.
    outside: Option<(At, &'a str)>,
    open: HashSet<(u8, usize, usize, String)>,
    /// The aliases being read.
    expanding: Vec<usize>,
    /// The arguments being typed: file, call, index.
    within: Vec<(usize, &'a CallSite, usize)>,
    /// The types of arguments, by address.
    args: HashMap<usize, (Ty, usize)>,
    depth: usize,
    needs: HashSet<Need>,
    /// How often something was lacking: what is typed meanwhile may change in a later round.
    lacked: usize,
    asked: &'a HashSet<String>,
    /// The queried owner when no declaration of it is in sight: a package's, or a removed one.
    ghost: Option<(usize, &'a str)>,
    symbol: &'a str,
    /// The links of each call's receiver chain, by file.
    links: Vec<Vec<usize>>,
}

/// A call of a chain: its name, argument count, and the class an `inject(Svc)` is given.
type Link<'e> = (&'e str, usize, Option<&'e str>);

/// `a.b().c()`: the calls from the outermost in, and what the first is called on.
fn unchain(mut e: Option<&ReceiverExpr>) -> (Vec<Link<'_>>, Option<&ReceiverExpr>) {
    let mut out = Vec::new();
    loop {
        let (receiver, link) = match e {
            Some(ReceiverExpr::CallChain {
                receiver,
                method,
                arg_count,
            }) => (receiver, (method.as_str(), *arg_count, None)),
            Some(ReceiverExpr::Lookup {
                receiver,
                method,
                arg_count,
                class,
            }) => (
                receiver,
                (method.as_str(), *arg_count, Some(class.as_str())),
            ),
            _ => return (out, e),
        };
        out.push(link);
        e = receiver.as_deref();
    }
}

/// The calls `name(..)` of `argc` arguments on `recv` an argument is written with, apart from the
/// ones in its own arguments. With no `recv`, `new name(..)`.
fn written_calls(
    a: &ArgExpr,
    name: &str,
    recv: Option<(&[Link<'_>], Option<&ReceiverExpr>)>,
    argc: usize,
) -> usize {
    let Some((links, base)) = recv else {
        let last = |t: &str| normalize_type_name(t).rsplit('.').next() == Some(name);
        return usize::from(matches!(a, ArgExpr::Constructed(t) if last(t)));
    };
    let (first, mut on) = match a {
        ArgExpr::Call {
            receiver,
            method,
            arg_count,
        } => (
            Some((method.as_str(), *arg_count, None)),
            receiver.as_deref(),
        ),
        ArgExpr::Member { receiver, .. } => (None, Some(&**receiver)),
        ArgExpr::Named { value, .. } => return written_calls(value, name, recv, argc),
        _ => return 0,
    };
    let mut first: Vec<Link<'_>> = first.into_iter().collect();
    let mut n = 0;
    loop {
        let (mut v, b) = unchain(on);
        v.splice(0..0, first.drain(..));
        n += (0..v.len())
            .filter(|i| (v[*i].0, v[*i].1) == (name, argc) && v[i + 1..] == *links && b == base)
            .count();
        on = match b {
            Some(ReceiverExpr::Element(r) | ReceiverExpr::Field(r, _)) => Some(r),
            _ => return n,
        };
    }
}

fn is_ts(f: &FileFacts) -> bool {
    f.lang != LangId::JavaScript
}

/// A file with no import and no export declares its names for every file.
fn is_script(f: &FileFacts, src: &str) -> bool {
    f.lang != LangId::Html
        && f.generics.ts_exports.is_empty()
        && !(f.imports.iter()).any(|i| {
            !i.local_name.starts_with("import(") && !i.module_path.starts_with(TS_NAMESPACE)
        })
        && !(src.lines()).any(|l| l.starts_with("export") || l.contains("module.exports"))
}

fn join(chain: &str, name: &str) -> Rc<str> {
    match chain {
        "" => name.into(),
        c => format!("{c}.{name}").into(),
    }
}

fn boxed(t: Ty) -> Ty {
    Ty::Array(Box::new(t))
}

fn named(n: &str) -> Ty {
    Ty::Lib(n.into(), Vec::new())
}

impl<'a> Ts<'a> {
    fn new(
        files: &'a [(&'a FileFacts, &'a str)],
        binds: &'a Binds,
        asked: &'a HashSet<String>,
        symbol: &'a str,
    ) -> Self {
        let mut s = Ts {
            files,
            binds,
            index: (files.iter().enumerate())
                .map(|(i, (f, _))| (f.path.as_path(), i))
                .collect(),
            homes: Vec::new(),
            file_home: Vec::new(),
            trees: Vec::new(),
            decls: Vec::new(),
            decl_of: HashMap::new(),
            items: HashMap::new(),
            methods: HashMap::new(),
            groups: HashMap::new(),
            calls: HashMap::new(),
            locals: HashMap::new(),
            returns: HashMap::new(),
            names: HashMap::new(),
            given: HashMap::new(),
            read: HashMap::new(),
            supers: HashMap::new(),
            outside: None,
            open: HashSet::new(),
            expanding: Vec::new(),
            within: Vec::new(),
            args: HashMap::new(),
            depth: 0,
            needs: HashSet::new(),
            lacked: 0,
            asked,
            ghost: None,
            symbol,
            links: (files.iter())
                .map(|(f, _)| {
                    let links = |c: &CallSite| unchain(c.receiver.as_ref()).0.len();
                    f.calls.iter().map(links).collect()
                })
                .collect(),
            chains: HashMap::new(),
            conforming: HashMap::new(),
        };
        for (f, src) in files {
            s.trees.push(tree(f));
            let home = match is_script(f, src) {
                true => Home::Global,
                false => Home::File(s.trees.len() - 1),
            };
            let home = s.home(home);
            s.file_home.push(home);
        }
        for fi in 0..files.len() {
            s.declare(fi);
        }
        s
    }

    fn home(&mut self, h: Home<'a>) -> usize {
        self.homes.iter().position(|x| *x == h).unwrap_or_else(|| {
            self.homes.push(h);
            self.homes.len() - 1
        })
    }

    fn facts(&self, f: usize) -> &'a FileFacts {
        self.files[f].0
    }

    /// `Declares(home, chain, name, item)`: the file's types, functions and namespaces.
    fn declare(&mut self, fi: usize) {
        let (f, src) = self.files[fi];
        let mut keys: HashMap<DeclKey<'a>, usize> = HashMap::new();
        for (ti, t) in f.types.iter().enumerate() {
            let at = t.span.start_byte;
            // `export { Hono as HonoBase }` is recorded as an alias too.
            let passed = t.kind == TypeKind::TypeAlias
                && !t.supertypes.is_empty()
                && src.get(at..).is_some_and(|s| !s.starts_with("type"));
            if passed && is_ts(f) {
                continue;
            }
            let (home, place) = self.place(fi, at);
            let inside = self.around(fi, at).first().copied();
            // `obj.child`, a `const` object in another: a member of `obj`, as of a namespace.
            let (chain, name) = match t.name.rsplit_once('.') {
                Some((of, own)) => (join(&place, of), own),
                None => (place.clone(), t.name.as_str()),
            };
            let key = (home, chain.clone(), name, inside);
            let merged = keys.get(&key).copied().or_else(|| {
                let items = self.items.get(&(home, chain.clone()))?.get(name)?;
                (items.iter())
                    .find_map(|i| match i {
                        Item::Type(d) => Some(*d),
                        _ => None,
                    })
                    .filter(|_| inside.is_none())
            });
            let d = merged.unwrap_or_else(|| {
                self.decls.push(Decl {
                    name: &t.name,
                    home,
                    chain: place,
                    parts: Vec::new(),
                    kind: t.kind,
                    inside: inside.map(|s| (fi, s)),
                });
                let d = self.decls.len() - 1;
                if inside.is_none() {
                    self.item(home, chain, name, Item::Type(d));
                }
                d
            });
            if t.kind == TypeKind::Class {
                self.decls[d].kind = t.kind;
            }
            self.decls[d].parts.push((fi, ti));
            self.decl_of.insert((fi, ti), d);
            keys.insert(key, d);
        }
        let mut protos: HashMap<&'a str, usize> = HashMap::new();
        for (si, s) in f.symbols.iter().enumerate() {
            let at = s.span.start_byte;
            let group = (fi, s.name.as_str(), s.owner_type.as_deref());
            self.groups.entry(group).or_default().push(si);
            if let Some(o) = &s.owner_type {
                let own = (f.types.iter().enumerate())
                    .filter(|(_, t)| t.name == *o)
                    .filter(|(_, t)| t.span.start_byte <= at && at < t.span.end_byte)
                    .max_by_key(|(_, t)| t.span.start_byte)
                    .or_else(|| f.types.iter().enumerate().find(|(_, t)| t.name == *o))
                    .and_then(|(ti, _)| self.decl_of.get(&(fi, ti)).copied());
                // A template's ids and test hooks declare nothing of its class.
                if own.is_none() && f.lang == LangId::Html && !is_component(&f.path) {
                    continue;
                }
                // `Foo.prototype.go = function ..`: the constructor function's instances.
                let d = own.unwrap_or_else(|| {
                    *protos.entry(o).or_insert_with(|| {
                        let home = self.file_home[fi];
                        self.decls.push(Decl {
                            name: o,
                            home,
                            chain: "".into(),
                            parts: Vec::new(),
                            kind: TypeKind::Class,
                            inside: None,
                        });
                        self.decls.len() - 1
                    })
                });
                self.methods.entry((d, &s.name)).or_default().push((fi, si));
                continue;
            }
            // `{ save: () => {} }` declares no function `save`.
            let member = s.signature.starts_with(['"', '\'', '['])
                || (s.signature.strip_prefix(s.name.as_str()))
                    .is_some_and(|r| r.trim_start().starts_with([':', '(', '<', ',']));
            if !matches!(s.kind, SymbolKind::Function | SymbolKind::Variable)
                || member
                || s.decl.has(MOD_RETURNED)
                || !self.around(fi, at).is_empty()
            {
                continue;
            }
            let (home, chain) = self.place(fi, at);
            if s.decl.has(MOD_NAMESPACE) {
                let mut chain = chain;
                for seg in s.name.split('.') {
                    self.item(home, chain.clone(), seg, Item::Space);
                    chain = join(&chain, seg);
                }
            } else {
                self.item(home, chain, &s.name, Item::Sym(fi, si));
            }
        }
        for (name, d) in protos {
            let home = self.file_home[fi];
            self.item(home, "".into(), name, Item::Type(d));
        }
        // By offset, for `site` to bisect.
        let mut order: Vec<usize> = (0..f.calls.len()).collect();
        order.sort_by_key(|i| f.calls[*i].byte_offset);
        for ci in order {
            let name = f.calls[ci].callee_name.as_str();
            self.calls.entry((fi, name)).or_default().push(ci);
        }
    }

    fn item(&mut self, home: usize, chain: Rc<str>, name: &'a str, item: Item) {
        let names = self.items.entry((home, chain)).or_default();
        names.entry(name).or_default().push(item);
    }

    /// The home and the namespaces around a byte.
    fn place(&mut self, fi: usize, at: usize) -> (usize, Rc<str>) {
        let f = self.facts(fi);
        let chain = (self.spaces(fi, at).iter().rev())
            .fold(Rc::from(""), |c: Rc<str>, s| join(&c, &f.symbols[*s].name));
        let augment = (f.generics.ts_augments.iter())
            .find(|(_, s, e)| *s < at && at < *e)
            .map(|(m, _, _)| m.as_str());
        let home =
            match augment {
                None => return (self.file_home[fi], chain),
                Some("global") => Home::Global,
                Some(m) => match self.bind(fi, m, "*").homes.first() {
                    Some((p, _)) => (self.index.get(p.as_path())).map_or(Home::File(fi), |i| {
                        match self.homes[self.file_home.get(*i).copied().unwrap_or(0)] {
                            Home::Global => Home::Global,
                            _ => Home::File(*i),
                        }
                    }),
                    None => Home::Package(m),
                },
            };
        (self.home(home), chain)
    }

    /// The symbols around a byte, innermost first: functions, or with `spaces` namespaces.
    fn nest(&self, fi: usize, at: usize, spaces: bool) -> Vec<usize> {
        let spans = &self.trees[fi].spans;
        let mut i = spans.partition_point(|s| s.0 < at).checked_sub(1);
        let mut out = Vec::new();
        while let Some(&(_, end, sym, up)) = i.and_then(|i| spans.get(i)) {
            let space = self.facts(fi).symbols[sym].decl.has(MOD_NAMESPACE);
            if at < end && space == spaces {
                out.push(sym);
            }
            i = up;
        }
        out
    }

    fn around(&self, fi: usize, at: usize) -> Vec<usize> {
        self.nest(fi, at, false)
    }

    fn spaces(&self, fi: usize, at: usize) -> Vec<usize> {
        self.nest(fi, at, true)
    }

    /// `ImportBinds(file, specifier, name, declaration)`.
    fn bind(&mut self, fi: usize, spec: &str, name: &str) -> Bound {
        let path = &self.facts(fi).path;
        let key = (path.clone(), spec.to_string(), name.to_string());
        if let Some(b) = self.binds.get(&key) {
            return b.clone();
        }
        self.lacked += 1;
        self.needs.insert(Need::Import(key.0, key.1, key.2));
        Bound::default()
    }

    fn enter(&mut self, kind: u8, a: usize, b: usize, name: &str) -> bool {
        if self.depth >= MAX_DEPTH || !self.open.insert((kind, a, b, name.to_string())) {
            return false;
        }
        self.depth += 1;
        true
    }

    fn leave(&mut self, kind: u8, a: usize, b: usize, name: &str) {
        self.depth -= 1;
        self.open.remove(&(kind, a, b, name.to_string()));
    }

    // ---- Written types ----

    /// A type text written at `at`, its names and the type parameters in scope unresolved.
    fn written(&mut self, text: &str, at: At) -> Ty {
        let place = (at.f, at.byte);
        if let Some(t) = self.read.get(&place).and_then(|m| m.get(text)) {
            return t.clone();
        }
        let vars = self.vars(at);
        let scope = Scope {
            file: at.f,
            at: at.byte,
            vars: &vars,
        };
        let t = parse(text, &scope);
        let of = self.read.entry(place).or_default();
        of.insert(text.to_string(), t.clone());
        t
    }

    /// The type parameters in scope, innermost first.
    fn vars(&self, at: At) -> Vec<(Rc<str>, Option<String>)> {
        let f = self.facts(at.f);
        let mut out: Vec<(Rc<str>, Option<String>)> = Vec::new();
        for s in self.around(at.f, at.byte) {
            for (n, b) in &f.symbols[s].decl.type_params {
                out.push((n.as_str().into(), b.clone()));
            }
        }
        for t in &f.types {
            if t.span.start_byte <= at.byte && at.byte < t.span.end_byte {
                for (_, n, b, _) in
                    (f.generics.ts_params.iter()).filter(|(start, ..)| *start == t.span.start_byte)
                {
                    out.push((n.as_str().into(), b.clone()));
                }
            }
        }
        out
    }

    /// A type with its head resolved: no `Ref`, no alias, no parameter with a bound.
    /// The parts of a union, an intersection or a computed type are resolved too, so what reads
    /// them meets no alias that leads back to itself.
    fn norm(&mut self, t: &Ty) -> Ty {
        if self.depth >= MAX_DEPTH {
            return Ty::Any;
        }
        self.depth += 1;
        let open = self.expanding.len();
        let t = match self.head(t) {
            Ty::Union(v) => union(v.iter().map(|p| self.norm(p)).collect()),
            Ty::Inter(v) => Ty::Inter(v.iter().map(|p| self.norm(p)).collect()),
            Ty::Computed(v) => {
                let mut out: Vec<Ty> = Vec::new();
                for p in &v {
                    let parts = match self.norm(p) {
                        Ty::Computed(v) => v,
                        p => vec![p],
                    };
                    for p in parts {
                        if !out.contains(&p) {
                            out.push(p);
                        }
                    }
                }
                Ty::Computed(out)
            }
            // `[...Base, x: X]`: `Base`'s elements in place; an array or unknown spread is dropped.
            Ty::Tuple(v)
                if v.iter()
                    .any(|p| matches!(p, Ty::Lib(n, _) if &**n == "...")) =>
            {
                let mut out = Vec::new();
                for p in v {
                    match p {
                        Ty::Lib(n, of) if &*n == "..." => {
                            if let Some(Ty::Tuple(w)) = of.first().map(|t| self.norm(t)) {
                                out.extend(w);
                            }
                        }
                        p => out.push(p),
                    }
                }
                Ty::Tuple(out)
            }
            t => t,
        };
        self.expanding.truncate(open);
        self.depth -= 1;
        t
    }

    fn head(&mut self, t: &Ty) -> Ty {
        let mut t = t.clone();
        for _ in 0..MAX_WALK {
            t = match t {
                Ty::Ref(f, at, name, args) => self.meant(At { f, byte: at }, &name, args),
                Ty::Var(_, Some(b)) => *b,
                Ty::Inst(d, ref args) if self.decls[d].kind == TypeKind::TypeAlias => {
                    // `type Flat<T> = T extends (infer U)[] ? Flat<U> : T` has no end here.
                    if self.expanding.iter().filter(|e| **e == d).count() >= MAX_EXPAND {
                        return Ty::Any;
                    }
                    self.expanding.push(d);
                    match self.alias(d, args) {
                        Some(t) => t,
                        None => return t,
                    }
                }
                Ty::Lib(ref n, ref v) if &**n == "[]" => match &v[..] {
                    [of, key] => self.indexed(of, key),
                    _ => Ty::Any,
                },
                t => return t,
            };
        }
        Ty::Any
    }

    /// `type A<T> = ..`: what the alias says, for its arguments.
    fn alias(&mut self, d: usize, args: &[Ty]) -> Option<Ty> {
        let (fi, ti) = *self.decls[d].parts.first()?;
        let f = self.facts(fi);
        let t = &f.types[ti];
        let at = At {
            f: fi,
            byte: t.span.start_byte + 1,
        };
        let text = (f.fn_aliases.iter())
            .find(|(n, _)| *n == t.name)
            .map(|(_, v)| v.as_str())
            .or_else(|| {
                (t.fields.is_empty() && self.methods.keys().all(|(m, _)| *m != d))
                    .then(|| t.supertypes.first().map(String::as_str))
                    .flatten()
            })?;
        if !self.enter(0, d, 0, "") {
            return Some(Ty::Any);
        }
        let ty = self.written(text, at);
        let env = self.env(d, args);
        self.leave(0, d, 0, "");
        Some(subst(&ty, &env))
    }

    /// The type parameters of a declaration bound to its arguments, or to their defaults.
    fn env(&mut self, d: usize, args: &[Ty]) -> Env {
        let Some(&(fi, ti)) = (self.decls[d].parts.iter()).find(|(fi, ti)| {
            let at = self.files[*fi].0.types[*ti].span.start_byte;
            (self.files[*fi].0.generics.ts_params.iter()).any(|p| p.0 == at)
        }) else {
            return Vec::new();
        };
        let f = self.facts(fi);
        let start = f.types[ti].span.start_byte;
        let mut out: Env = Vec::new();
        for (_, n, _, def) in f.generics.ts_params.iter().filter(|p| p.0 == start) {
            let t = match (args.get(out.len()), def) {
                (Some(t), _) => t.clone(),
                (None, Some(def)) => {
                    let at = At {
                        f: fi,
                        byte: start + 1,
                    };
                    let t = self.written(def, at);
                    subst(&t, &out)
                }
                (None, None) => continue,
            };
            out.push((n.as_str().into(), t));
        }
        out
    }

    /// `TypeName(scope, name, declaration)`: what a type name written at `at` means.
    fn meant(&mut self, at: At, name: &str, args: Vec<Ty>) -> Ty {
        let inner = self.around(at.f, at.byte).first().map_or(0, |s| s + 1);
        let space = self.spaces(at.f, at.byte).first().map_or(0, |s| s + 1);
        let key = (at.f, inner << 32 | space, Rc::from(name));
        let found = match self.names.get(&key) {
            Some((t, open)) => {
                self.lacked += open;
                t.clone()
            }
            None => {
                let before = self.lacked;
                if !self.enter(1, at.f, inner << 32 | space, name) {
                    return Ty::Any;
                }
                let t = self.named_type(at, name);
                self.leave(1, at.f, inner << 32 | space, name);
                self.names
                    .insert(key, (t.clone(), usize::from(self.lacked > before)));
                t
            }
        };
        match found {
            Ty::Inst(d, _) => Ty::Inst(d, args),
            Ty::Union(v) => Ty::Union(
                (v.into_iter())
                    .map(|t| match t {
                        Ty::Inst(d, _) => Ty::Inst(d, args.clone()),
                        t => t,
                    })
                    .collect(),
            ),
            // No declaration of the repository: the language's own.
            Ty::Any => self.library(name, args, at),
            t => t,
        }
    }

    /// A type the repository does not declare; the queried one may be such.
    pub(super) fn foreign(&mut self, name: &str, at: At) -> Ty {
        let orig = self.import(at.f, name).map_or(name, |(_, o)| o);
        match self.ghost {
            Some((d, n)) if n == orig || n == name => Ty::Inst(d, Vec::new()),
            _ => Ty::Foreign(name.into()),
        }
    }

    fn named_type(&mut self, at: At, name: &str) -> Ty {
        if let Some(e) = name
            .strip_prefix("typeof ")
            .or_else(|| name.strip_prefix("typeof"))
        {
            return self.query(at, e.trim());
        }
        // `import("./m").A`.
        if let Some(rest) = name.strip_prefix("import(") {
            let Some((spec, path)) = rest.split_once(')') else {
                return Ty::Any;
            };
            let spec = spec.trim_matches(['"', '\'', '`']);
            let mut segs = path.split('.').filter(|s| !s.is_empty());
            let Some(first) = segs.next() else {
                return Ty::Module(at.f, spec.into());
            };
            let homes = self.bind(at.f, spec, first).homes;
            let v = homes.iter().map(|h| self.type_at(h)).collect();
            return segs.fold(union_or_any(v), |t, s| self.type_member(&t, s));
        }
        let mut segs = name.split('.');
        let first = segs.next().unwrap_or(name);
        let rest: Vec<&str> = segs.collect();
        let t = match rest.is_empty() {
            true => self.type_name(at, first),
            // `NS.T`, `E.Member`: the namespace or the enum.
            false => match self.space_name(at, first) {
                Ty::Any => self.type_name(at, first),
                s => s,
            },
        };
        let t = rest.iter().fold(t, |t, s| self.type_member(&t, s));
        // A JSX value's `JSX.Element` is in the module `jsxImportSource` names, not in sight.
        // shortcut: every module of the repository that exports one, as a union; read the pragma
        // and tsconfig to pick the one.
        if t == Ty::Any && name == "JSX.Element" {
            self.wanted(first);
            let mut v: Vec<(usize, Ty)> = (self.items.keys())
                .filter(|(_, c)| **c == *first)
                .filter_map(|(h, c)| Some((*h, self.type_of(*h, c, "Element")?)))
                .collect();
            v.sort_by_key(|(h, _)| *h);
            return union_or_any(v.into_iter().map(|(_, t)| t).collect());
        }
        t
    }

    /// `typeof a.b`: the type of the value.
    fn query(&mut self, at: At, e: &str) -> Ty {
        if let Some(rest) = e.strip_prefix("import(") {
            let spec = rest.split(')').next().unwrap_or(rest);
            return Ty::Module(at.f, spec.trim_matches(['"', '\'', '`']).into());
        }
        let e = e.split('<').next().unwrap_or(e);
        let mut segs = e.split('.').map(str::trim);
        let first = segs.next().unwrap_or(e);
        let Some((mut t, _)) = self.value(first, at) else {
            return Ty::Any;
        };
        for s in segs {
            t = self.member(&t, s).map_or(Ty::Any, |m| m.ty);
        }
        t
    }

    fn type_of(&self, home: usize, chain: &Rc<str>, name: &str) -> Option<Ty> {
        let items = self.items.get(&(home, chain.clone()))?.get(name)?;
        items.iter().find_map(|i| match i {
            Item::Type(d) => Some(Ty::Inst(*d, Vec::new())),
            _ => None,
        })
    }

    /// Where a name is looked up, from the inside out: the namespaces around it, then the file
    /// (a `declare global` block's names go elsewhere, but it sees the module's).
    fn scopes(&mut self, at: At) -> Vec<(usize, Rc<str>)> {
        let (home, chain) = self.place(at.f, at.byte);
        let mut out: Vec<_> = (outward(&chain).into_iter()).map(|c| (home, c)).collect();
        if home != self.file_home[at.f] {
            out.push((self.file_home[at.f], "".into()));
        }
        out
    }

    fn type_name(&mut self, at: At, name: &str) -> Ty {
        if let Some(d) = self.local_type(at, name) {
            return Ty::Inst(d, Vec::new());
        }
        for (home, c) in self.scopes(at) {
            if let Some(t) = self.type_of(home, &c, name) {
                return t;
            }
        }
        if let Some((spec, orig)) = self.import(at.f, name) {
            if let Some(ns) = spec.strip_prefix(TS_NAMESPACE) {
                let t = (ns.split('.')).fold(None, |t: Option<Ty>, s| {
                    Some(match t {
                        None => self.space_name(at, s),
                        Some(t) => self.type_member(&t, s),
                    })
                });
                return t.map_or(Ty::Any, |t| self.type_member(&t, orig));
            }
            if orig == "*" {
                let v = self.module_value(at.f, spec).unwrap_or(Ty::Any);
                return self.instance(&v);
            }
            let homes = self.bind(at.f, spec, orig).homes;
            let v = homes.iter().map(|h| self.type_at(h)).collect();
            return union_or_any(v);
        }
        if lib::is_type(name) {
            // A repository may still declare `Map` or extend `interface String` for all files.
            return match self.global_type(name) {
                Some(t @ Ty::Inst(d, _)) if self.decls[d].kind == TypeKind::Class => t,
                _ => Ty::Any,
            };
        }
        self.wanted(name);
        self.global_type(name).unwrap_or(Ty::Any)
    }

    fn global_type(&mut self, name: &str) -> Option<Ty> {
        let global = self.home(Home::Global);
        self.type_of(global, &"".into(), name)
    }

    fn wanted(&mut self, name: &str) {
        if !name.is_empty() && name.chars().all(ident) && !self.asked.contains(name) {
            self.lacked += 1;
            self.needs.insert(Need::Name(name.to_string()));
        }
    }

    /// The type an import's declaration (file, name) is.
    fn type_at(&mut self, (path, name): &(PathBuf, String)) -> Ty {
        let Some(&fi) = self.index.get(path.as_path()) else {
            return Ty::Any;
        };
        if name == "*" {
            return Ty::Any;
        }
        if matches!(name.as_str(), "default" | MODULE_VALUE) {
            let v = self
                .top_value(fi, name, usize::MAX)
                .map_or(Ty::Any, |v| v.0);
            return self.instance(&v);
        }
        (self.type_of(self.file_home[fi], &"".into(), name))
            // `export { A }` of an imported `A`.
            .unwrap_or_else(|| match self.import(fi, name) {
                Some(_) => self.type_name(At { f: fi, byte: 0 }, name),
                None => Ty::Any,
            })
    }

    /// A type declared in a function around `at`.
    fn local_type(&self, at: At, name: &str) -> Option<usize> {
        let f = self.facts(at.f);
        let around = self.around(at.f, at.byte);
        if around.is_empty() {
            return None;
        }
        (f.types.iter().enumerate().filter(|(_, t)| t.name == name))
            .filter_map(|(ti, _)| self.decl_of.get(&(at.f, ti)).copied())
            .find(|d| matches!(self.decls[*d].inside, Some((_, s)) if around.contains(&s)))
    }

    /// The import of `name`: its specifier and the name it has there (`*`: the module).
    fn import(&self, fi: usize, name: &str) -> Option<(&'a str, &'a str)> {
        import_of(self.facts(fi), name)
    }

    /// The namespace, module or enum a qualified name starts with.
    fn space_name(&mut self, at: At, name: &str) -> Ty {
        for (home, c) in self.scopes(at) {
            if self.is_space(home, &c, name) {
                return Ty::Space(home, join(&c, name));
            }
        }
        if let Some((spec, orig)) = self.import(at.f, name) {
            if spec.starts_with(TS_NAMESPACE) {
                return match self.type_name(at, name) {
                    Ty::Any => self.value(name, at).map_or(Ty::Any, |v| v.0),
                    t => t,
                };
            }
            if orig == "*" {
                return Ty::Module(at.f, spec.into());
            }
            for (p, n) in self.bind(at.f, spec, orig).homes {
                let Some(&fi) = self.index.get(p.as_path()) else {
                    continue;
                };
                if n == "*" {
                    return Ty::Module(at.f, spec.into());
                }
                if self.is_space(self.file_home[fi], "", &n) {
                    return Ty::Space(self.file_home[fi], n.as_str().into());
                }
                if self.import(fi, &n).is_some() {
                    return self.space_name(At { f: fi, byte: 0 }, &n);
                }
            }
            return Ty::Any;
        }
        let global = self.home(Home::Global);
        if self.is_space(global, "", name) {
            return Ty::Space(global, name.into());
        }
        self.wanted(name);
        Ty::Any
    }

    fn is_space(&self, home: usize, chain: &str, name: &str) -> bool {
        (self.items.get(&(home, chain.into())))
            .and_then(|m| m.get(name))
            .is_some_and(|v| v.iter().any(|i| matches!(i, Item::Space)))
    }

    /// `T.Name` in a type.
    fn type_member(&mut self, t: &Ty, name: &str) -> Ty {
        match t {
            Ty::Space(home, chain) => match self.type_of(*home, chain, name) {
                Some(t) => t,
                None if self.is_space(*home, chain, name) => Ty::Space(*home, join(chain, name)),
                // `namespace N { export import A = M.B }`.
                None => Ty::Any,
            },
            Ty::Module(f, spec) => {
                let homes = self.bind(*f, spec, name).homes;
                let v: Vec<Ty> = (homes.iter())
                    .map(|h| match self.type_at(h) {
                        Ty::Any => self.module_space(h),
                        t => t,
                    })
                    .collect();
                union_or_any(v)
            }
            // `Color.Red`: a member of an enum is of its type.
            Ty::Inst(d, _) if self.decls[*d].kind == TypeKind::Enum => t.clone(),
            Ty::Inst(d, _) => {
                let d = &self.decls[*d];
                let space = Ty::Space(d.home, join(&d.chain, d.name));
                self.type_member(&space, name)
            }
            _ => Ty::Any,
        }
    }

    /// The namespace a module exports as (file, name).
    fn module_space(&mut self, (path, name): &(PathBuf, String)) -> Ty {
        let Some(&fi) = self.index.get(path.as_path()) else {
            return Ty::Any;
        };
        if self.is_space(self.file_home[fi], "", name) {
            return Ty::Space(self.file_home[fi], name.as_str().into());
        }
        match self.import(fi, name) {
            Some(_) => self.space_name(At { f: fi, byte: 0 }, name),
            None => Ty::Any,
        }
    }

    // ---- Members ----

    /// `Extends(d, t)`: the written supertypes of a declaration.
    fn supers(&mut self, d: usize) -> Rc<Vec<Ty>> {
        if let Some((v, open)) = self.supers.get(&d) {
            self.lacked += open;
            return v.clone();
        }
        let before = self.lacked;
        if !self.enter(2, d, 0, "") {
            return Rc::default();
        }
        let mut out = Vec::new();
        for (fi, ti) in self.decls[d].parts.clone() {
            let f = self.facts(fi);
            let start = f.types[ti].span.start_byte;
            for (_, text) in f.generics.ts_heritage.iter().filter(|(b, _)| *b == start) {
                // The header is read outside the declaration: `namespace N { class A extends A`.
                let vars = self.vars(At { f: fi, byte: start });
                let at = At { f: fi, byte: start };
                self.heritage(text, at, &vars, &mut out);
            }
        }
        self.leave(2, d, 0, "");
        let out = Rc::new(out);
        self.supers
            .insert(d, (out.clone(), usize::from(self.lacked > before)));
        out
    }

    fn heritage(
        &mut self,
        text: &str,
        at: At,
        vars: &[(Rc<str>, Option<String>)],
        out: &mut Vec<Ty>,
    ) {
        let text = text.trim();
        // `Mixin(Base)`: what the function returns, and what it is given.
        if let Some(i) = text.find('(')
            && text.ends_with(')')
        {
            if let Some((t, _)) = self.value(text[..i].trim(), at) {
                let ret = self.result(&t, None, None);
                match self.norm(&ret) {
                    Ty::Any | Ty::Nil => {}
                    t => out.push(self.instance(&t)),
                }
            }
            for a in split(&text[i + 1..text.len() - 1], &[',']) {
                self.heritage(&a, at, vars, out);
            }
            return;
        }
        let scope = Scope {
            file: at.f,
            at: at.byte,
            vars,
        };
        let t = parse(text, &scope);
        if !matches!(self.norm(&t), Ty::Any | Ty::Foreign(_)) {
            out.push(t);
        } else if let Some((v, _)) = self.value(text.split('<').next().unwrap_or(text), at) {
            // `extends Base` where `Base` is a value holding a class.
            match self.instance(&v) {
                Ty::Any => out.push(t),
                i => out.push(i),
            }
        } else {
            out.push(t);
        }
    }

    /// `HasMember(t, name, m)`: the nearest declaration of a member up from a type.
    fn member(&mut self, t: &Ty, name: &str) -> Option<Found> {
        if self.depth >= MAX_DEPTH {
            return None;
        }
        self.depth += 1;
        let out = self.member_of(t, name);
        self.depth -= 1;
        out
    }

    fn member_of(&mut self, t: &Ty, name: &str) -> Option<Found> {
        let plain = |ty: Ty| Found {
            ty,
            decl: None,
            syms: Vec::new(),
            index: false,
        };
        let t = self.norm(t);
        match &t {
            Ty::Inst(d, args) => {
                let mut seen = HashSet::new();
                (self.inherited(*d, args, name, &t, &mut seen)).or_else(|| {
                    let mut seen = HashSet::new();
                    self.inherited(*d, args, "[]", &t, &mut seen)
                        .map(|f| Found {
                            index: true,
                            decl: None,
                            syms: Vec::new(),
                            ty: f.ty,
                        })
                })
            }
            Ty::Static(d) => {
                let mut seen = HashSet::new();
                if let Some(m) = self.inherited(*d, &[], name, &t, &mut seen) {
                    return Some(m);
                }
                let d = &self.decls[*d];
                let space = (d.home, join(&d.chain, d.name));
                self.in_space(space.0, &space.1, name)
            }
            Ty::Space(home, chain) => self.in_space(*home, chain, name),
            Ty::Module(f, spec) => {
                let homes = self.bind(*f, spec, name).homes;
                let mut found: Option<Found> = None;
                for h in &homes {
                    if let Some(m) = self.exported(h) {
                        match &mut found {
                            Some(f) => {
                                f.ty = union(vec![f.ty.clone(), m.ty]);
                                f.syms.extend(m.syms);
                            }
                            None => found = Some(m),
                        }
                    }
                }
                found
            }
            Ty::Fun(f, s, _) => {
                if matches!(name, "bind" | "call" | "apply") {
                    return None;
                }
                let sym = &self.facts(*f).symbols[*s];
                let (home, chain) = self.place(*f, sym.span.start_byte);
                if let Some(m) = self.in_space(home, &join(&chain, &sym.name), name) {
                    return Some(m);
                }
                // `function K() {}  K.make = function ..`: listed with its prototype's methods.
                let own = self.items.get(&(self.file_home[*f], "".into()))?;
                let d = (own.get(sym.name.as_str())?.iter()).find_map(|i| match i {
                    Item::Type(d) if self.decls[*d].parts.is_empty() => Some(*d),
                    _ => None,
                })?;
                let mut m = self.own(d, name, &Env::default())?;
                m.syms
                    .retain(|(f, s)| self.facts(*f).symbols[*s].decl.has(MOD_STATIC));
                let &(f, s) = m.syms.first()?;
                m.ty = Ty::Fun(f, s, Rc::default());
                Some(m)
            }
            Ty::Obj(m) => {
                let by = |n: &str| m.iter().find(|m| m.name == n).map(|m| m.ty.clone());
                by(name).map(plain).or_else(|| {
                    by("[]").map(|ty| Found {
                        index: true,
                        ..plain(ty)
                    })
                })
            }
            Ty::Tuple(v) => match name.parse::<usize>() {
                Ok(i) => v.get(i).cloned().map(plain),
                Err(_) => {
                    let all = boxed(union(v.clone()));
                    self.member(&all, name)
                }
            },
            Ty::Array(e) => {
                if name.bytes().all(|b| b.is_ascii_digit()) {
                    return Some(plain((**e).clone()));
                }
                if lib::array_own(name) {
                    // `interface Array<T> { mine(): T }` of the repository.
                    return self.global_member("Array", std::slice::from_ref(&**e), name);
                }
                (self.global_member("Array", std::slice::from_ref(&**e), name))
                    .or_else(|| self.member(e, name))
            }
            Ty::Lib(n, args) => {
                if let Some(t) = lib::field(n, args, name) {
                    return Some(plain(t));
                }
                (self.global_member(lib::boxed_name(n), args, name)).or_else(|| {
                    // `Record<string, V>`.
                    let v = args.get(1).filter(|_| &**n == "Record")?;
                    Some(Found {
                        index: true,
                        ..plain(v.clone())
                    })
                })
            }
            Ty::Union(v) | Ty::Computed(v) => {
                let found: Vec<Found> = v.iter().filter_map(|p| self.member(p, name)).collect();
                let ty = union(found.iter().map(|f| f.ty.clone()).collect());
                let ty = match found.is_empty() {
                    true => return None,
                    // What an unknown part holds stays unknown.
                    false if v.contains(&Ty::Any) => union(vec![ty, Ty::Any]),
                    false => ty,
                };
                Some(Found {
                    ty,
                    decl: found.iter().find_map(|f| f.decl),
                    syms: found.iter().flat_map(|f| f.syms.clone()).collect(),
                    index: false,
                })
            }
            Ty::Inter(v) => v.iter().find_map(|p| self.member(p, name)),
            _ => None,
        }
    }

    /// A member the repository adds to the library's `interface Array<T>` for every file.
    fn global_member(&mut self, ty: &str, args: &[Ty], name: &str) -> Option<Found> {
        let Ty::Inst(d, _) = self.global_type(ty)? else {
            return None;
        };
        let env = self.env(d, args);
        self.own(d, name, &env)
    }

    fn inherited(
        &mut self,
        d: usize,
        args: &[Ty],
        name: &str,
        this: &Ty,
        seen: &mut HashSet<usize>,
    ) -> Option<Found> {
        if seen.len() > MAX_WALK || !seen.insert(d) {
            return None;
        }
        let mut env = self.env(d, args);
        env.push(("this".into(), this.clone()));
        let own = self.own(d, name, &env);
        // `this.router = x` in a constructor may set a field a base declares.
        if own
            .as_ref()
            .is_some_and(|m| m.ty != Ty::Any || !m.syms.is_empty())
        {
            return own;
        }
        for s in self.supers(d).iter() {
            let s = subst(s, &env);
            for s in match self.norm(&s) {
                Ty::Inter(v) => v,
                s => vec![s],
            } {
                match self.norm(&s) {
                    Ty::Inst(b, a) => {
                        if let Some(m) = self.inherited(b, &a, name, this, seen) {
                            return Some(m);
                        }
                    }
                    Ty::Any => {}
                    s => {
                        if name != "[]"
                            && let Some(m) = self.member(&s, name)
                        {
                            return Some(m);
                        }
                    }
                }
            }
        }
        own
    }

    /// `DeclaresMember(d, name, m)`.
    fn own(&mut self, d: usize, name: &str, env: &Env) -> Option<Found> {
        let found = |ty, syms| Found {
            ty,
            decl: Some(d),
            syms,
            index: false,
        };
        if name == "[]" {
            return self
                .index_signature(d)
                .map(|t| found(subst(&t, env), Vec::new()));
        }
        let all = self.methods.get(&(d, name)).cloned().unwrap_or_default();
        // A getter is a `Variable` symbol besides its field.
        let fun = |s: &&(usize, usize)| self.files[s.0].0.symbols[s.1].kind != SymbolKind::Variable;
        if let Some(&(f, s)) = all.iter().find(fun) {
            return Some(found(Ty::Fun(f, s, Rc::new(env.clone())), all));
        }
        for (fi, ti) in self.decls[d].parts.clone() {
            let t = &self.facts(fi).types[ti];
            if let Some((i, field)) = (t.fields.iter().enumerate())
                .find(|(_, x)| x.name.trim_matches(['"', '\'']) == name)
            {
                if t.kind == TypeKind::Enum {
                    return Some(found(Ty::Inst(d, Vec::new()), all));
                }
                let at = At {
                    f: fi,
                    byte: field.span.start_byte.max(t.span.start_byte + 1),
                };
                let ty = self.field_type(at, (ti, i));
                return Some(found(subst(&ty, env), all));
            }
        }
        let asked = self.ghost == Some((d, self.decls[d].name)) && self.symbol == name;
        (!all.is_empty() || asked).then(|| found(Ty::Any, all))
    }

    fn field_type(&mut self, at: At, (ti, i): (usize, usize)) -> Ty {
        let field = &self.facts(at.f).types[ti].fields[i];
        match (&field.init, &field.type_ref) {
            (Some(TypeSource::Explicit(_)) | None, Some(t)) => self.written(&t.raw, at),
            (Some(init), t) => {
                let key = format!("{ti}.{i}");
                if !self.enter(3, at.f, at.byte, &key) {
                    return Ty::Any;
                }
                let found = self.source(init, at);
                self.leave(3, at.f, at.byte, &key);
                match (found, t) {
                    (Some((ty, _)), _) => ty,
                    (None, Some(t)) => self.written(&t.raw, at),
                    (None, None) => Ty::Any,
                }
            }
            (None, None) => Ty::Any,
        }
    }

    /// `[k: string]: V` in an interface's or a class's body.
    fn index_signature(&mut self, d: usize) -> Option<Ty> {
        for (fi, ti) in self.decls[d].parts.clone() {
            let (f, src) = self.files[fi];
            let t = &f.types[ti];
            let text = src.get(t.span.start_byte..t.span.end_byte)?;
            let open = text.find('{')?;
            if !text.contains('[') || !matches!(t.kind, TypeKind::Interface | TypeKind::TypeAlias) {
                continue;
            }
            let body = text.get(open..)?;
            let body = body.get(1..close(body)?)?;
            for m in split(body, &[';', ',', '\n']) {
                let m = m.trim().trim_start_matches("readonly ");
                if m.starts_with('[')
                    && let Some(i) = close(m)
                    && m[1..i].contains(':')
                    && let Some(v) = m[i + 1..].trim_start().strip_prefix(':')
                {
                    let at = At {
                        f: fi,
                        byte: t.span.start_byte + 1,
                    };
                    return Some(self.written(v, at));
                }
            }
        }
        None
    }

    fn in_space(&mut self, home: usize, chain: &Rc<str>, name: &str) -> Option<Found> {
        let items = self.items.get(&(home, chain.clone()))?.get(name)?.clone();
        Some(self.items_value(&items, home, chain, name))
    }

    fn items_value(&mut self, items: &[Item], home: usize, chain: &str, name: &str) -> Found {
        let syms: Vec<(usize, usize)> = (items.iter())
            .filter_map(|i| match i {
                Item::Sym(f, s) => Some((*f, *s)),
                _ => None,
            })
            .collect();
        let fun = (syms.iter())
            .find(|(f, s)| self.facts(*f).symbols[*s].kind == SymbolKind::Function)
            .map(|&(f, s)| Ty::Fun(f, s, Rc::default()));
        let class = items.iter().find_map(|i| match i {
            Item::Type(d) if self.decls[*d].kind != TypeKind::Interface => Some(Ty::Static(*d)),
            _ => None,
        });
        let var = || {
            let &(f, s) = syms.first()?;
            let at = self.facts(f).symbols[s].span.start_byte;
            Some(At { f, byte: at })
        };
        let at = var();
        let ty = match (fun, class) {
            (Some(t), _) | (None, Some(t)) => t,
            _ if items.iter().any(|i| matches!(i, Item::Space)) => {
                Ty::Space(home, join(chain, name))
            }
            _ => match at {
                Some(at) => self
                    .top_value(at.f, name, usize::MAX)
                    .map_or(Ty::Any, |v| v.0),
                None => Ty::Any,
            },
        };
        Found {
            ty,
            decl: None,
            syms,
            index: false,
        }
    }

    // ---- Values ----

    /// What a module exports as (file, its name there).
    fn exported(&mut self, (path, name): &(PathBuf, String)) -> Option<Found> {
        let fi = *self.index.get(path.as_path())?;
        if name == "*" {
            return Some(Found {
                ty: Ty::Module(fi, "".into()),
                decl: None,
                syms: Vec::new(),
                index: false,
            });
        }
        if let Some(m) = self.in_space(self.file_home[fi], &"".into(), name) {
            return Some(m);
        }
        // `module.exports = { f() {} }`: a member of the exported object.
        let inline = (self.facts(fi).symbols.iter()).position(|s| {
            s.name == *name
                && s.owner_type.is_none()
                && s.kind != SymbolKind::Variable
                && s.decl.has(MOD_PUBLIC)
        });
        if let Some(s) = inline {
            return Some(Found {
                ty: Ty::Fun(fi, s, Rc::default()),
                decl: None,
                syms: vec![(fi, s)],
                index: false,
            });
        }
        let (ty, _) = (self.top_value(fi, name, usize::MAX)).or_else(|| self.imported(fi, name))?;
        let syms = match &ty {
            Ty::Fun(f, s, _) => vec![(*f, *s)],
            _ => Vec::new(),
        };
        Some(Found {
            ty,
            decl: None,
            syms,
            index: false,
        })
    }

    /// `ValueOf(scope, name, t)`: the innermost binding of a name.
    fn value(&mut self, name: &str, at: At) -> Option<Typed> {
        let f = self.facts(at.f);
        let around = self.around(at.f, at.byte);
        for &s in &around {
            let sym = &f.symbols[s];
            if let Some((chosen, branches)) = local_with_branches(&sym.locals, name, at.byte, false)
            {
                let v = self.local(at.f, chosen, &branches);
                // `const X = class {..}`: the class is declared under the variable's name.
                return match (&v, self.local_type(at, name)) {
                    (None | Some((Ty::Any, _)), Some(d)) => {
                        Some((Ty::Static(d), "static".to_string()))
                    }
                    _ => v,
                };
            }
            if let Some(i) = sym.params.iter().position(|p| p.name == name) {
                return Some((self.param(at.f, s, i), "param".to_string()));
            }
            // `function f({ a }: any)`: bound, to something unknown.
            let bound = |p: &str| {
                p.starts_with(['{', '['])
                    && p.split(|c| !ident(c)).any(|w| w == name)
                    && !p.contains(&format!("{name}:"))
            };
            if sym.params.iter().any(|p| bound(&p.name)) {
                return Some((Ty::Any, "param".to_string()));
            }
            // Of several (one a block), the last one declared before the use.
            let named = self.groups.get(&(at.f, name, None));
            let nested = (named.into_iter().flatten().map(|i| (*i, &f.symbols[*i])))
                .filter(|(i, n)| {
                    n.kind == SymbolKind::Function
                        && self.around(at.f, n.span.start_byte).first() == Some(&s)
                        && *i != s
                })
                .max_by_key(|(_, n)| match n.span.start_byte {
                    b if b <= at.byte => (true, b),
                    b => (false, usize::MAX - b),
                });
            if let Some((i, _)) = nested {
                return Some((Ty::Fun(at.f, i, Rc::default()), "local".to_string()));
            }
        }
        if let Some(d) = self.local_type(at, name) {
            return Some((Ty::Static(d), "static".to_string()));
        }
        // A callback's parameter in module-level code.
        if let Some(v) = self.top_binding(at.f, name, at.byte, true) {
            return self.local(at.f, Some(v), &[]);
        }
        // `svc.save()` in an Angular template: the component's member.
        if self.outside.is_some_and(|(o, _)| o == at)
            && let Some((t, _)) = self.this(at)
            && let Some(m) = self.member(&t, name)
        {
            return Some((m.ty, "field".to_string()));
        }
        for (home, c) in self.scopes(at) {
            if let Some(items) = self.items.get(&(home, c.clone())).and_then(|m| m.get(name)) {
                let mut items = items.clone();
                // Of another block of the namespace, only what it exports is in sight.
                let mine = self.spaces(at.f, at.byte);
                items.retain(|i| match i {
                    Item::Sym(f, s) if !c.is_empty() => {
                        let s = &self.facts(*f).symbols[*s];
                        s.kind != SymbolKind::Function
                            || s.decl.has(MOD_PUBLIC)
                            || s.decl.has(MOD_NO_BODY)
                            || *f == at.f
                                && (self.spaces(*f, s.span.start_byte).first())
                                    .is_some_and(|b| mine.contains(b))
                    }
                    _ => true,
                });
                if items.is_empty() {
                    continue;
                }
                let m = self.items_value(&items, home, &c, name);
                // `const m = require('./m')` is a variable and an import.
                if m.ty == Ty::Any && self.import(at.f, name).is_some() {
                    break;
                }
                // `const app = express(); app.use = function ..`: the value it was given, and
                // the functions added to it.
                if let Ty::Static(d) = m.ty
                    && self.decls[d].parts.is_empty()
                    && home == self.file_home[at.f]
                {
                    let given = match self.import(at.f, name) {
                        Some(_) => self.imported(at.f, name),
                        None => self.top_value(at.f, name, usize::MAX),
                    };
                    if let Some((t, how)) = given.filter(|(t, _)| !matches!(t, Ty::Any)) {
                        return Some((Ty::Inter(vec![t, m.ty]), how));
                    }
                }
                let how = match m.ty {
                    Ty::Static(_) => "static",
                    Ty::Fun(..) => "function",
                    Ty::Space(..) => "namespace",
                    _ => "global",
                };
                return Some((m.ty, how.to_string()));
            }
        }
        let top = match around.is_empty() {
            true => at.byte,
            false => usize::MAX,
        };
        // `const { f } = require('./m')` is an import, and a binding besides.
        if self.import(at.f, name).is_some() {
            return self.imported(at.f, name);
        }
        if let Some(t) = self.top_value(at.f, name, top) {
            return Some(t);
        }
        if lib::is_value(name) {
            return Some((named(&format!("typeof {name}")), "global".to_string()));
        }
        self.wanted(name);
        let global = self.home(Home::Global);
        if let Some(m) = self.in_space(global, &"".into(), name) {
            let how = match m.ty {
                Ty::Static(_) => "static",
                _ => "global",
            };
            return Some((m.ty, how.to_string()));
        }
        if let Some((d, _)) = self.ghost.filter(|(_, n)| *n == name) {
            return Some((Ty::Static(d), "static".to_string()));
        }
        (name == "window" || name == "globalThis").then(|| (named("Window"), "global".to_string()))
    }

    /// The value an import binds; `None` when no declaration of it is known.
    fn imported(&mut self, fi: usize, name: &str) -> Option<Typed> {
        let (spec, orig) = self.import(fi, name)?;
        let import = "import".to_string();
        if let Some(ns) = spec.strip_prefix(TS_NAMESPACE) {
            let at = At { f: fi, byte: 0 };
            let mut segs = ns.split('.').chain([orig]);
            let mut t = match self.space_name(at, segs.next()?) {
                Ty::Any => return None,
                t => t,
            };
            for s in segs {
                t = self.member(&t, s)?.ty;
            }
            return Some((t, import));
        }
        let whole = |ts: &mut Self| match ts.module_value(fi, spec) {
            Some(t @ Ty::Static(_)) => (t, "static".to_string()),
            Some(t) => (t, "import".to_string()),
            None => (Ty::Module(fi, spec.into()), "import".to_string()),
        };
        if orig == "*" {
            return Some(whole(self));
        }
        if !self.enter(4, fi, 0, name) {
            return None;
        }
        let homes = self.bind(fi, spec, orig).homes;
        // A repository module without a default export is a CommonJS one where its default
        // import compiles: what `require` gives.
        if homes.is_empty() && orig == "default" {
            let files = self.bind(fi, spec, "*").homes;
            let no_default = |ts: &Self, p: &Path| {
                (ts.index.get(p)).is_some_and(|&m| {
                    let exports = &ts.facts(m).generics.ts_exports;
                    !exports.iter().any(|(e, _)| e == "default")
                })
            };
            if !files.is_empty() && files.iter().all(|(p, _)| no_default(self, p)) {
                self.leave(4, fi, 0, name);
                return Some(whole(self));
            }
        }
        let mut found = Vec::new();
        for h in &homes {
            match self.exported(h) {
                Some(m) => found.push(m.ty),
                None => found.push(Ty::Any),
            }
        }
        self.leave(4, fi, 0, name);
        if homes.is_empty()
            && let Some((d, _)) = self.ghost.filter(|(_, n)| *n == orig)
        {
            found.push(Ty::Static(d));
        } else if homes.is_empty() && orig == "default" && lib::is_react(spec) {
            found.push(Ty::Module(fi, spec.into()));
        }
        let t = union_or_any(found);
        let how = match t {
            Ty::Static(_) => "static",
            _ => "import",
        };
        (t != Ty::Any).then(|| (t, how.to_string()))
    }

    /// What a module is as a whole: `export = X`, `module.exports = X`.
    fn module_value(&mut self, fi: usize, spec: &str) -> Option<Ty> {
        let (path, _) = self.bind(fi, spec, "*").homes.into_iter().next()?;
        let f = *self.index.get(path.as_path())?;
        let t = self.top_value(f, MODULE_VALUE, usize::MAX)?.0;
        (t != Ty::Any).then_some(t)
    }

    /// The module-level binding of a name; `scoped`: one of a block or callback around `at`.
    fn top_binding(
        &self,
        fi: usize,
        name: &str,
        at: usize,
        scoped: bool,
    ) -> Option<&'a LocalBinding> {
        // Walked back from the last declaration before `at`: every callback of a script
        // declares the same few names.
        let named = self.facts(fi).top_named(name);
        let mut of = (named[..named.partition_point(|b| b.decl_byte < at)].iter()).rev();
        // The program node: from the first token to the end.
        let src = self.files[fi].1;
        let blank = |c: char| c.is_whitespace() || c == '\u{feff}';
        let first = src.len() - src.trim_start_matches(blank).len();
        let last = src.trim_end().len();
        let whole =
            |b: &LocalBinding| b.scope_span.start_byte <= first && b.scope_span.end_byte >= last;
        let around =
            |b: &LocalBinding| b.scope_span.start_byte <= at && at <= b.scope_span.end_byte;
        match scoped {
            true => of.find(|b| !whole(b) && around(b)),
            false => of.find(|b| whole(b)),
        }
    }

    fn top_value(&mut self, fi: usize, name: &str, at: usize) -> Option<Typed> {
        let b = self.top_binding(fi, name, at, false)?;
        self.local(fi, Some(b), &[])
    }

    /// The values a variable may hold: the visible binding's and later branches'.
    fn local(
        &mut self,
        fi: usize,
        chosen: Option<&'a LocalBinding>,
        branches: &[&'a LocalBinding],
    ) -> Option<Typed> {
        let null = |b: &LocalBinding| match &b.source {
            TypeSource::Branch(s) => s.is_null(),
            s => s.is_null(),
        };
        let mut values: Vec<&'a LocalBinding> =
            chosen.into_iter().chain(branches.iter().copied()).collect();
        if values.iter().any(|b| !null(b)) {
            values.retain(|b| !null(b));
        }
        let mut found: Option<Typed> = None;
        for b in values {
            let (ty, how) = self
                .binding(fi, b)
                .unwrap_or((Ty::Any, "local".to_string()));
            found = Some(match found {
                Some((t, h)) => (union(vec![t, ty]), h),
                None => (ty, how),
            });
        }
        found
    }

    fn binding(&mut self, fi: usize, b: &'a LocalBinding) -> Option<Typed> {
        let key = (fi, b.decl_byte, b.name.as_str());
        if let Some((t, open)) = self.locals.get(&key) {
            self.lacked += open;
            return t.clone();
        }
        let before = self.lacked;
        if !self.enter(5, fi, b.decl_byte, &b.name) {
            return None;
        }
        let at = At {
            f: fi,
            byte: b.decl_byte,
        };
        let t = self.source(&b.source, at);
        self.leave(5, fi, b.decl_byte, &b.name);
        self.locals
            .insert(key, (t.clone(), usize::from(self.lacked > before)));
        t
    }

    fn param(&mut self, fi: usize, si: usize, i: usize) -> Ty {
        let s = &self.facts(fi).symbols[si];
        let at = At {
            f: fi,
            byte: s.span.start_byte + 1,
        };
        match self.param_text(fi, si, i) {
            Some(t) => {
                let t = t.trim().trim_start_matches("...").to_string();
                self.written(&t, at)
            }
            None => Ty::Any,
        }
    }

    fn param_text(&self, fi: usize, si: usize, i: usize) -> Option<String> {
        let s = &self.facts(fi).symbols[si];
        (s.decl
            .written_params
            .get(i)
            .filter(|t| !t.is_empty())
            .cloned())
        .or_else(|| s.params.get(i)?.type_ref.as_ref().map(|t| t.raw.clone()))
    }

    // ---- Expressions ----

    /// `SourceType(b, t)`: what a binding's initializer is.
    fn source(&mut self, s: &TypeSource, at: At) -> Option<Typed> {
        Some(match s {
            TypeSource::Explicit(t) | TypeSource::Promoted(t) => {
                // `const x: Base = new X()`: declared a `Base` all the same.
                (self.written(&t.raw, at), "local".to_string())
            }
            TypeSource::Constructed(t) => {
                let how = "inferred new".to_string();
                (self.construct(t, at)?.0, how)
            }
            TypeSource::CallReturn {
                receiver,
                method,
                arg_count,
            } => self.call(receiver.as_ref(), method, *arg_count, at)?,
            TypeSource::FieldAccess { receiver, field } => {
                let (t, _) = self.expr(receiver, at)?;
                let m = self.member(&t, field)?;
                (m.ty, format!("inferred field .{field}"))
            }
            TypeSource::Alias(n) => self.value(n, at)?,
            TypeSource::Literal(p) => (lib::literal(*p), "literal".to_string()),
            TypeSource::ElementOf(r) => {
                let (t, _) = self.expr(r, at)?;
                (self.element(&t), "element".to_string())
            }
            TypeSource::KeyOf(_) => (named("string"), "element".to_string()),
            TypeSource::Receiver(r) => self.expr(r, at)?,
            // The extractor writes `Within` for a typed function's parameter.
            TypeSource::Opaque | TypeSource::FnParam { .. } => return None,
            TypeSource::CallbackParam {
                receiver,
                method,
                arg_count,
                arg_index,
                param_index,
            } => {
                let i = (*arg_index, *param_index);
                self.callback(receiver.as_ref(), method, *arg_count, i, at)?
            }
            TypeSource::Within { of, path } => {
                let (mut t, _) = self.source(of, at)?;
                for k in path {
                    t = match k.as_str() {
                        "()" => self.result(&t, None, None),
                        "[]" => self.element(&t),
                        k => match k.strip_prefix('(').and_then(|k| k.strip_suffix(')')) {
                            Some(i) => self.param_of(&t, i.parse().ok()?),
                            None => self.member(&t, k)?.ty,
                        },
                    };
                }
                (t, "param".to_string())
            }
            TypeSource::OneOf(v) => {
                let all: Vec<Option<Typed>> = v.iter().map(|s| self.source(s, at)).collect();
                let how = (all.iter().flatten().next()).map(|t| t.1.clone())?;
                let ty = |t: Option<Typed>| t.map_or(Ty::Any, |t| t.0);
                (union(all.into_iter().map(ty).collect()), how)
            }
            TypeSource::Branch(s) => self.source(s, at)?,
        })
    }

    /// `ExprType(e, t)`.
    fn expr(&mut self, e: &ReceiverExpr, at: At) -> Option<Typed> {
        if self.depth >= MAX_DEPTH {
            return None;
        }
        self.depth += 1;
        let t = self.expr_of(e, at);
        self.depth -= 1;
        t.filter(|(t, _)| *t != Ty::Any)
    }

    fn expr_of(&mut self, e: &ReceiverExpr, at: At) -> Option<Typed> {
        Some(match e {
            ReceiverExpr::This => self.this(at)?,
            ReceiverExpr::Ident(n) if n == "super" => {
                let (t, _) = self.this(at)?;
                (self.base(&t)?, "super".to_string())
            }
            ReceiverExpr::Ident(n) => match self.import(at.f, n) {
                // `(await import("./m")).f()`.
                Some((spec, _)) if n.starts_with("import(") => {
                    (Ty::Module(at.f, spec.into()), "import".to_string())
                }
                _ => self.value(n, at)?,
            },
            ReceiverExpr::FieldChain(v) => {
                let (first, rest) = v.split_first()?;
                let (mut t, _) = match first.as_str() {
                    "this" => self.this(at)?,
                    "super" => self.expr(&ReceiverExpr::Ident("super".to_string()), at)?,
                    n => self.value(n, at)?,
                };
                for f in rest {
                    t = self.member(&t, f)?.ty;
                }
                let how = match t {
                    Ty::Static(_) => "static",
                    _ => "field",
                };
                (t, how.to_string())
            }
            ReceiverExpr::Constructed(t) => self.construct(t, at)?,
            ReceiverExpr::CallChain { .. } | ReceiverExpr::Lookup { .. } => self.chain(e, at)?,
            ReceiverExpr::Cast(t) => (self.written(t, at), "cast".to_string()),
            ReceiverExpr::Field(base, key) => {
                let (t, how) = self.expr(base, at)?;
                let digits = !key.is_empty() && key.bytes().all(|b| b.is_ascii_digit());
                let quoted = key.trim_matches(['"', '\'']);
                match self.member(&t, quoted) {
                    Some(m) if m.index => (m.ty, "index signature".to_string()),
                    Some(m) if digits && matches!(self.norm(&t), Ty::Tuple(_)) => {
                        (m.ty, "tuple element".to_string())
                    }
                    Some(m) if digits => (m.ty, how),
                    Some(m) => (m.ty, format!("field .{quoted}")),
                    None if digits => (self.element(&t), how),
                    None => return None,
                }
            }
            ReceiverExpr::Element(base) => {
                let (t, _) = self.expr(base, at)?;
                (self.element(&t), "element".to_string())
            }
            ReceiverExpr::Either(a, b) => {
                let (a, b) = (self.expr(a, at), self.expr(b, at));
                let how = a.as_ref().or(b.as_ref())?.1.clone();
                let ty = |t: Option<Typed>| t.map_or(Ty::Any, |t| t.0);
                (union(vec![ty(a), ty(b)]), how)
            }
            ReceiverExpr::RustCall { call, .. } => self.expr(call, at)?,
            ReceiverExpr::Star(e, _) => self.expr(e, at)?,
            ReceiverExpr::Implicit | ReceiverExpr::Unknown => return None,
        })
    }

    /// A chain of calls from its start, not by recursion: it may have a thousand links.
    fn chain(&mut self, e: &ReceiverExpr, at: At) -> Option<Typed> {
        let (links, base) = unchain(Some(e));
        let mut h = DefaultHasher::new();
        format!("{base:?}").hash(&mut h);
        self.inside(at).map(|w| w.2).hash(&mut h);
        let keys: Vec<_> = (links.iter().rev())
            .map(|link| {
                link.hash(&mut h);
                (at.f, at.byte, h.finish())
            })
            .collect();
        let known = (keys.iter()).rposition(|k| self.chains.contains_key(k));
        let before = self.lacked;
        let mut t = known
            .and_then(|i| self.chains.get(&keys[i]))
            .map(|(t, open)| {
                self.lacked += open;
                t.clone()
            });
        for (i, key) in keys.iter().enumerate().skip(known.map_or(0, |k| k + 1)) {
            let left = links.len() - 1 - i;
            let (method, argc, class) = links[left];
            let site =
                (self.site(at, method, Some((&links[left + 1..], base)), argc)).map(|c| (at.f, c));
            let mut made = match (&t, base) {
                (Some((on, _)), _) => {
                    let on = on.clone();
                    self.call_on(&on, method, site)
                }
                (None, Some(b)) if i == 0 => {
                    let on = self.expr(b, at);
                    on.and_then(|(on, _)| self.call_on(&on, method, site))
                }
                (None, None) if i == 0 => self.call_bare(method, site, at),
                _ => None,
            }
            .map(|t| (t, format!("inferred via {method}()")));
            if let Some(class) = class {
                made = self.lookup(made, method, class, at);
            }
            t = made.filter(|(t, _)| *t != Ty::Any);
            let open = usize::from(self.lacked > before);
            self.chains.extend(t.clone().map(|t| (*key, (t, open))));
        }
        t
    }

    /// Angular `inject(Svc)`: the class it is given, unless the repository's own function says
    /// what it returns.
    fn lookup(&mut self, own: Option<Typed>, method: &str, class: &str, at: At) -> Option<Typed> {
        if let Some((t, how)) = own
            && !matches!(self.norm(&t), Ty::Any | Ty::Computed(_))
        {
            return Some((t, how));
        }
        let t = self.written(class, at);
        let t = match self.norm(&t) {
            // React's `useContext(StoreContext)`: what the context was created with.
            Ty::Any | Ty::Foreign(_) => self.value(class, at).map_or(t, |v| v.0),
            _ => t,
        };
        Some((t, format!("lookup {method}()")))
    }

    /// `this`: the declared `this` parameter's type, else the innermost type around.
    fn this(&mut self, at: At) -> Option<Typed> {
        let f = self.facts(at.f);
        for s in self.around(at.f, at.byte) {
            if f.symbols[s]
                .params
                .first()
                .is_some_and(|p| p.name == "this")
            {
                return Some((self.param(at.f, s, 0), "this param".to_string()));
            }
            // `Foo.prototype.go = function () { this.. }`.
            if f.symbols[s].owner_type.is_some() {
                break;
            }
        }
        let ti = (f.types.iter().enumerate())
            .filter(|(_, t)| t.span.start_byte <= at.byte && at.byte < t.span.end_byte)
            .max_by_key(|(_, t)| t.span.start_byte)
            .map(|(ti, _)| ti);
        // An Angular template is written before its class.
        let ti = ti.or_else(|| {
            let (_, owner) = self.outside.filter(|(o, _)| *o == at)?;
            f.types.iter().position(|t| t.name == owner)
        });
        // An external one belongs to a class of another file.
        let template = (ti.is_none() && f.lang == LangId::Html)
            .then(|| self.outside.filter(|(o, _)| *o == at))
            .flatten()
            .and_then(|(_, owner)| match self.type_name(at, owner) {
                Ty::Inst(d, _) => Some(d),
                _ => self.decls.iter().position(|d| d.name == owner),
            });
        let d = match ti {
            Some(ti) => *self.decl_of.get(&(at.f, ti))?,
            None if template.is_some() => template?,
            None => {
                let s = (self.around(at.f, at.byte).into_iter())
                    .find(|s| f.symbols[*s].owner_type.is_some())?;
                let key = (at.f, s);
                (self.methods.iter()).find(|(_, v)| v.contains(&key))?.0.0
            }
        };
        let args = self.own_vars(d);
        Some((Ty::Inst(d, args), "this/self".to_string()))
    }

    /// A declaration's type parameters as its own arguments.
    fn own_vars(&mut self, d: usize) -> Vec<Ty> {
        let Some(&(fi, ti)) = self.decls[d].parts.first() else {
            return Vec::new();
        };
        let f = self.facts(fi);
        let start = f.types[ti].span.start_byte;
        let at = At {
            f: fi,
            byte: start + 1,
        };
        let names: Vec<&String> = (f.generics.ts_params.iter())
            .filter(|p| p.0 == start)
            .map(|p| &p.1)
            .collect();
        names.into_iter().map(|n| self.written(n, at)).collect()
    }

    /// The superclass.
    fn base(&mut self, t: &Ty) -> Option<Ty> {
        let (Ty::Inst(d, _) | Ty::Static(d)) = t else {
            return None;
        };
        for s in self.supers(*d).iter() {
            match self.norm(s) {
                Ty::Inst(b, a) if self.decls[b].kind != TypeKind::Interface => {
                    return Some(Ty::Inst(b, a));
                }
                Ty::Inter(v) => return Some(Ty::Inter(v)),
                _ => {}
            }
        }
        None
    }

    /// `new X(..)`: the class by its type's name (with arguments), else a value's.
    fn construct(&mut self, text: &str, at: At) -> Option<Typed> {
        let new = "new".to_string();
        let text = text.trim();
        // `new (getCls())()`.
        if let Some(e) = text.strip_prefix('(').and_then(|t| t.strip_suffix(')')) {
            let e = e.trim();
            let (name, call) = match e.strip_suffix("()") {
                Some(n) => (n, true),
                None => (e, false),
            };
            let mut t = self.query(at, name);
            if call {
                t = self.result(&t, None, None);
            }
            return Some((self.instance(&t), new));
        }
        let name = text.split('<').next().unwrap_or(text);
        let t = self.written(text, at);
        let args = match &t {
            Ty::Ref(_, _, _, a) => a.clone(),
            _ => Vec::new(),
        };
        let v = self.query(at, name);
        match self.norm(&v) {
            Ty::Static(d) => {
                let args = match args.is_empty() {
                    true => self.inferred(d, name, at),
                    false => args,
                };
                Some((Ty::Inst(d, args), new))
            }
            Ty::Any => match self.norm(&t) {
                Ty::Any => None,
                t => Some((t, new)),
            },
            // `new Map<K, V>()`: the library's.
            Ty::Lib(..) => match self.norm(&t) {
                Ty::Any => None,
                t => Some((t, new)),
            },
            v => Some((self.instance(&v), "construct signature".to_string())),
        }
    }

    /// The arguments `new C(a, b)` gives `C`'s type parameters by its constructor.
    fn inferred(&mut self, d: usize, name: &str, at: At) -> Vec<Ty> {
        let vars = self.own_vars(d);
        if vars.is_empty() {
            return Vec::new();
        }
        let Some(ctor) = self
            .methods
            .get(&(d, "constructor"))
            .and_then(|v| v.first())
            .copied()
        else {
            return Vec::new();
        };
        let last = name.rsplit('.').next().unwrap_or(name);
        let Some(call) = self.site(at, last, None, 0) else {
            return Vec::new();
        };
        let mut env = Env::new();
        self.unify_args(ctor, call, at.f, &mut env);
        let found: Vec<Ty> = vars.iter().map(|v| subst(v, &env)).collect();
        match found == vars {
            true => Vec::new(),
            false => found,
        }
    }

    /// What `new` gives of a value: a class's instance, a construct signature's result.
    fn instance(&mut self, t: &Ty) -> Ty {
        match self.norm(t) {
            Ty::Static(d) => Ty::Inst(d, Vec::new()),
            Ty::Sig(s) if s.ctor => s.ret.clone(),
            t @ (Ty::Inst(..) | Ty::Obj(_)) => match self.member(&t, "new") {
                Some(m) => self.result(&m.ty, None, None),
                None => Ty::Any,
            },
            Ty::Union(v) => {
                let v = v.iter().map(|t| self.instance(t)).collect();
                union(v)
            }
            Ty::Fun(f, s, _) => {
                // A constructor function: its prototype's declaration.
                let name = self.facts(f).symbols[s].name.as_str();
                self.type_of(self.file_home[f], &"".into(), name)
                    .unwrap_or(Ty::Any)
            }
            _ => Ty::Any,
        }
    }

    /// The call expression the extractor reduced to its name, argument count and receiver
    /// (none known: `new X(..)`).
    fn site(
        &self,
        at: At,
        name: &str,
        recv: Option<(&[Link<'_>], Option<&ReceiverExpr>)>,
        argc: usize,
    ) -> Option<&'a CallSite> {
        let f = self.facts(at.f);
        let named = self.calls.get(&(at.f, name))?;
        let fits = |i: &&usize| {
            let c = &f.calls[**i];
            recv.is_none_or(|(links, base)| {
                c.args.len() == argc && self.links[at.f][**i] == links.len() && {
                    let (own, on) = unchain(c.receiver.as_ref());
                    own == links && on == base
                }
            })
        };
        let offset = |i: &usize| f.calls[*i].byte_offset;
        let Some((_, call, i)) = self.inside(at) else {
            // The nearest one, looked for from `at` outwards.
            let near = |i: &usize| (offset(i).abs_diff(at.byte), *i);
            let split = named.partition_point(|i| offset(i) < at.byte);
            let after = named[split..].iter().find(fits).map(near);
            let before = (named[..split].iter().rev())
                .take_while(|i| after.is_none_or(|a| near(i).0 <= a.0))
                .find(fits)
                .and_then(|b| {
                    // The first written of the ones starting there.
                    let from = named.partition_point(|i| offset(i) < offset(b));
                    named[from..split].iter().find(fits).map(near)
                });
            let best = before.into_iter().chain(after).min();
            return best.map(|(_, i)| &f.calls[i]);
        };
        // `both(wrap(a), wrap(b))`: the call is written after its caller's name, behind the ones
        // of the arguments before it and all inside those.
        let alike =
            |v: &[ArgExpr]| -> usize { v.iter().map(|a| written_calls(a, name, recv, argc)).sum() };
        let from = named.partition_point(|i| offset(i) <= at.byte);
        let mut before = alike(&call.args[..i]);
        for c in named[from..].iter().filter(fits).map(|i| &f.calls[*i]) {
            if before == 0 {
                return Some(c);
            }
            before += alike(&c.args);
            before -= 1;
        }
        None
    }

    /// The argument being typed at `at`.
    fn inside(&self, at: At) -> Option<(usize, &'a CallSite, usize)> {
        (self.within.last().copied()).filter(|(f, c, _)| (*f, c.byte_offset) == (at.f, at.byte))
    }

    /// `CallType(e, t)`: the result of `recv.method(..)`.
    fn call(
        &mut self,
        recv: Option<&ReceiverExpr>,
        method: &str,
        argc: usize,
        at: At,
    ) -> Option<Typed> {
        let (links, base) = unchain(recv);
        let site = (self.site(at, method, Some((&links, base)), argc)).map(|c| (at.f, c));
        let t = match recv {
            Some(r) => {
                let (t, _) = self.expr(r, at)?;
                self.call_on(&t, method, site)?
            }
            None => self.call_bare(method, site, at)?,
        };
        Some((t, format!("inferred via {method}()")))
    }

    /// `CallType(e, t)` of `method(..)`.
    fn call_bare(
        &mut self,
        method: &str,
        site: Option<(usize, &'a CallSite)>,
        at: At,
    ) -> Option<Ty> {
        // A local `const make = () => new Repo()` leaves its result under `make()`.
        let f = self.facts(at.f);
        let made = format!("{method}()");
        for s in self.around(at.f, at.byte) {
            let own = (f.symbols[s].locals.iter())
                .filter(|b| b.name == made && b.scope_span.start_byte <= at.byte)
                .find(|b| at.byte <= b.scope_span.end_byte);
            if let Some(b) = own {
                return self.binding(at.f, b).map(|(t, _)| t);
            }
        }
        if let Some((t, _)) = self.value(method, at) {
            return Some(self.result(&t, site, None));
        }
        // The runtime's own, nothing in sight being named so.
        if method == "fetch" && matches!(self.bound(method, at), judge::Bind::None) {
            return Some(self.written("Response", at));
        }
        // A package's function: one of the repository's of that name is a guess.
        let (spec, orig) = self.import(at.f, method)?;
        if !self.bind(at.f, spec, orig).external {
            return None;
        }
        if lib::is_react(spec)
            && let Some(t) = self.react(orig, site)
        {
            return Some(t);
        }
        // A later round may load one.
        self.lacked += 1;
        let same = (0..self.files.len())
            .find_map(|f| Some((f, *self.groups.get(&(f, orig, None))?.first()?)))?;
        let t = self.result(&Ty::Fun(same.0, same.1, Rc::default()), site, None);
        Some(Ty::Computed(vec![t]))
    }

    /// `CallType(e, t)` of a call on a value of a type.
    fn call_on(&mut self, t: &Ty, method: &str, site: Option<(usize, &'a CallSite)>) -> Option<Ty> {
        let t = self.norm(t);
        if let Some(m) = self.member(&t, method)
            && m.ty != Ty::Any
        {
            let r = self.result(&m.ty, site, Some(&t));
            if r != Ty::Any {
                return Some(r);
            }
        }
        self.lib_call(&t, method, site)
    }

    /// `ResultType(f, t)` of a call: its type parameters inferred from the arguments.
    fn result(&mut self, t: &Ty, site: Option<(usize, &'a CallSite)>, this: Option<&Ty>) -> Ty {
        if self.depth >= MAX_DEPTH {
            return Ty::Any;
        }
        self.depth += 1;
        let r = self.result_of(t, site, this);
        self.depth -= 1;
        r
    }

    fn result_of(&mut self, t: &Ty, site: Option<(usize, &'a CallSite)>, this: Option<&Ty>) -> Ty {
        match self.callee(t) {
            Ty::Fun(f, s, env) => {
                let mut all = self.overloads((f, s), site);
                let s = match all.len() {
                    0 | 1 => all.pop().unwrap_or(s),
                    _ => {
                        let mut v = Vec::new();
                        for s in all {
                            let t = self.result_as((f, s), &env, site, this);
                            v.push(self.norm(&t));
                        }
                        return merged(v);
                    }
                };
                self.result_as((f, s), &env, site, this)
            }
            Ty::Sig(s) => {
                let mut env = Env::new();
                if let Some((sf, call)) = site {
                    for (i, p) in s.params.iter().enumerate().take(call.args.len()) {
                        let a = self.arg(sf, call, i);
                        self.unify(p, &a, &mut env, 0);
                    }
                }
                subst(&s.ret, &env)
            }
            Ty::Union(v) | Ty::Inter(v) => {
                let v: Vec<Ty> = v.iter().map(|t| self.result(t, site, this)).collect();
                union(v)
            }
            // `String(x)`.
            Ty::Lib(n, _) => match &*n {
                "typeof String" => named("string"),
                "typeof Number" => named("number"),
                "typeof Boolean" => named("boolean"),
                _ => Ty::Any,
            },
            _ => Ty::Any,
        }
    }

    fn result_as(
        &mut self,
        (f, s): (usize, usize),
        env: &Env,
        site: Option<(usize, &'a CallSite)>,
        this: Option<&Ty>,
    ) -> Ty {
        let mut own = Env::new();
        let sym = &self.facts(f).symbols[s];
        if let Some((sf, call)) = site {
            for ((n, _), a) in sym.decl.type_params.iter().zip(&call.type_args) {
                let at = At {
                    f: sf,
                    byte: call.byte_offset,
                };
                let t = self.written(a, at);
                own.push((n.as_str().into(), t));
            }
            if own.is_empty() && !sym.decl.type_params.is_empty() {
                self.unify_args((f, s), call, sf, &mut own);
            }
            let known = |n: &str| sym.decl.type_params.iter().any(|(p, _)| p == n);
            own.retain(|(n, _)| known(n));
        }
        let ret = self.returned(f, s);
        own.extend(env.iter().cloned());
        if let Some(this) = this {
            own.retain(|(n, _)| &**n != "this");
            own.push(("this".into(), this.clone()));
        }
        subst(&ret, &own)
    }

    /// The overloads of a function that may take a call's arguments: the first that surely does
    /// ends the list. An implementation behind overloads is none of them.
    fn overloads(
        &mut self,
        (f, s): (usize, usize),
        site: Option<(usize, &'a CallSite)>,
    ) -> Vec<usize> {
        let me = &self.facts(f).symbols[s];
        let key = (f, me.name.as_str(), me.owner_type.as_deref());
        let around = self.around(f, me.span.start_byte);
        let mut all: Vec<usize> = (self.groups.get(&key).into_iter().flatten().copied())
            .filter(|i| self.around(f, self.facts(f).symbols[*i].span.start_byte) == around)
            .collect();
        if all.len() < 2 {
            return vec![s];
        }
        if all
            .iter()
            .any(|i| self.facts(f).symbols[*i].decl.has(MOD_NO_BODY))
        {
            all.retain(|i| self.facts(f).symbols[*i].decl.has(MOD_NO_BODY));
        }
        let Some((sf, call)) = site else {
            // `ReturnType<typeof f>` reads the last one.
            return all.pop().into_iter().collect();
        };
        // `brand<Id>(x)` names the type parameters of one overload.
        let given = call.type_args.len();
        let takes = |s: &Self, i: &usize| s.facts(f).symbols[*i].decl.type_params.len() == given;
        if given > 0 && all.iter().any(|i| takes(self, i)) {
            all.retain(|i| takes(self, i));
        }
        let n = call.args.len();
        let args: Vec<Ty> = (call.args.iter().enumerate())
            .map(|(i, a)| match a {
                // Its parameters may be what the overload is asked for.
                ArgExpr::Lambda { .. } => Ty::Sig(Rc::new(Sig {
                    params: Vec::new(),
                    rest: false,
                    ret: Ty::Any,
                    ctor: false,
                })),
                _ => self.arg(sf, call, i),
            })
            .collect();
        let mut out = Vec::new();
        for i in all {
            let p = &self.facts(f).symbols[i].params;
            let skip = p.first().is_some_and(|p| p.name == "this") as usize;
            let least = p[skip..]
                .iter()
                .filter(|p| !p.is_optional && !p.is_variadic)
                .count();
            let rest = p.last().is_some_and(|p| p.is_variadic);
            // `...handlers: [H, H]` takes exactly two.
            let last = p.len().saturating_sub(1);
            let raw = self.param_text(f, i, last).unwrap_or_default();
            let tail = rest.then(|| self.param(f, i, last));
            let fixed = match &tail {
                Some(Ty::Tuple(v)) if !raw.contains(['?', '.']) => Some(v.len()),
                _ => None,
            };
            let most = p.len() - skip;
            if n < least + fixed.unwrap_or(0)
                || n > most && !rest
                || fixed.is_some_and(|v| n > most - 1 + v)
            {
                continue;
            }
            let fits: Vec<Option<bool>> = (args.iter().enumerate())
                .map(|(k, a)| {
                    if let Some(tail) = tail.as_ref().filter(|_| k + skip >= last) {
                        let t = self.rest_at(tail, k + skip - last);
                        return self.accepts(&raw, &t, a, 0);
                    }
                    let raw = self.param_text(f, i, k + skip).unwrap_or_default();
                    let t = self.param(f, i, k + skip);
                    self.accepts(&raw, &t, a, 0)
                })
                .collect();
            if fits.contains(&Some(false)) {
                continue;
            }
            out.push(i);
            if fits.iter().all(|f| *f == Some(true)) {
                break;
            }
        }
        match out.is_empty() {
            true => vec![s],
            false => out,
        }
    }

    /// `Assignable(a, p)`: whether a parameter written `raw`, of type `p`, takes an argument;
    /// `None` when that is not known.
    fn accepts(&mut self, raw: &str, p: &Ty, a: &Ty, nest: u8) -> Option<bool> {
        if matches!(raw.trim(), "any" | "unknown") {
            return Some(true);
        }
        // Which literal the argument is, is not kept.
        if nest > 4 || raw.contains(['"', '\'', '`']) {
            return None;
        }
        let (p, a) = (self.norm(p), self.norm(a));
        const PRIMITIVE: [&str; 5] = ["string", "number", "boolean", "bigint", "symbol"];
        let primitive = |t: &Ty| matches!(t, Ty::Lib(n, _) if PRIMITIVE.contains(&&**n));
        match (&p, &a) {
            (Ty::Any | Ty::Foreign(_), _) | (_, Ty::Any | Ty::Foreign(_) | Ty::Nil) => None,
            (Ty::Var(..), _) => Some(true),
            (_, Ty::Union(v)) => {
                let v: Vec<_> = v
                    .iter()
                    .map(|a| self.accepts("", &p, a, nest + 1))
                    .collect();
                match v.contains(&None) {
                    true => None,
                    false => Some(v.iter().all(|x| *x == Some(true))),
                }
            }
            (Ty::Union(v), _) => {
                let v: Vec<_> = v
                    .iter()
                    .map(|p| self.accepts("", p, &a, nest + 1))
                    .collect();
                match v.contains(&Some(true)) {
                    true => Some(true),
                    false if v.contains(&None) => None,
                    false => Some(false),
                }
            }
            (Ty::Inter(v), _) => {
                let v: Vec<_> = v
                    .iter()
                    .map(|p| self.accepts("", p, &a, nest + 1))
                    .collect();
                match v.contains(&Some(false)) {
                    true => Some(false),
                    false => v.iter().all(|x| *x == Some(true)).then_some(true),
                }
            }
            _ if primitive(&p) && primitive(&a) => Some(p == a),
            _ if primitive(&p) => match a {
                Ty::Inst(d, _) if self.decls[d].kind == TypeKind::Enum => None,
                _ => Some(false),
            },
            (Ty::Array(x), Ty::Array(y)) => self.accepts("", x, y, nest + 1),
            (Ty::Array(_) | Ty::Tuple(_), Ty::Inst(..) | Ty::Lib(..)) => Some(false),
            (Ty::Fun(..) | Ty::Sig(_), Ty::Fun(..) | Ty::Sig(_)) => Some(true),
            (Ty::Fun(..) | Ty::Sig(_), _) if primitive(&a) => Some(false),
            (Ty::Inst(d, _), Ty::Inst(x, _)) => {
                let (d, x) = (*d, *x);
                if d == x || self.ancestors(x).contains(&d) {
                    return Some(true);
                }
                self.lacks(d, &a)
            }
            (Ty::Inst(d, _), Ty::Array(_) | Ty::Fun(..) | Ty::Sig(_)) => self.lacks(*d, &a),
            (Ty::Inst(d, _), _) if primitive(&a) => self.lacks(*d, &a),
            _ => None,
        }
    }

    /// `Some(false)` when a type does not have a member that a declaration requires.
    fn lacks(&mut self, d: usize, a: &Ty) -> Option<bool> {
        let needs = self.required(d);
        let missing = (needs.iter()).any(|n| self.member(a, n).is_none());
        missing.then_some(false)
    }

    /// The members a declaration itself requires.
    fn required(&self, d: usize) -> Vec<String> {
        let mut needs: Vec<String> = Vec::new();
        for (fi, ti) in &self.decls[d].parts {
            let (f, src) = self.files[*fi];
            for x in &f.types[*ti].fields {
                let text = src.get(x.span.start_byte..x.span.end_byte).unwrap_or("");
                let at = text.find(x.name.as_str()).map(|i| i + x.name.len());
                if !at.is_some_and(|i| text[i..].trim_start().starts_with('?')) {
                    needs.push(x.name.clone());
                }
            }
        }
        for ((m, name), v) in &self.methods {
            let (f, s) = v[0];
            let sym = &self.facts(f).symbols[s];
            if *m == d
                && sym.kind == SymbolKind::Method
                && *name != self.decls[d].name
                && !sym.signature.contains(&format!("{name}?"))
            {
                needs.push(name.to_string());
            }
        }
        needs
    }

    /// Whether a class that does not name the object type `t` has all it requires, so that its
    /// instances may stand behind it.
    fn conforms(&mut self, class: usize, t: &Ty) -> bool {
        let key = (class, t.clone());
        if let Some((v, open)) = self.conforming.get(&key) {
            self.lacked += open;
            return *v;
        }
        let before = self.lacked;
        let needs = match t {
            Ty::Obj(m) => {
                let required = m.iter().filter(|m| !m.optional);
                Some(required.map(|m| m.name.clone()).collect())
            }
            Ty::Inst(d, _)
                if matches!(
                    self.decls[*d].kind,
                    TypeKind::Interface | TypeKind::TypeAlias
                ) =>
            {
                self.required_all(*d)
            }
            Ty::Inter(v) => v
                .iter()
                .all(|t| {
                    let t = self.norm(t);
                    self.conforms(class, &t)
                })
                .then(Vec::new),
            _ => None,
        };
        let me = Ty::Inst(class, Vec::new());
        let v = needs.is_some_and(|mut needs: Vec<String>| {
            // The queried member may be an optional one; no class has an index signature unsaid.
            needs.push(self.symbol.to_string());
            self.member(t, "[]").is_none()
                && (needs.iter()).all(|n| match (self.member(t, n), self.member(&me, n)) {
                    (Some(p), Some(a)) => {
                        !a.index
                            && self.open_member(&a.syms)
                            && !a.decl.is_some_and(|d| self.hidden_field(d, n))
                            && self.stands_for(&a.ty, &p.ty)
                    }
                    (None, _) => true,
                    _ => false,
                })
        });
        let open = usize::from(self.lacked > before);
        self.conforming.insert(key, (v, open));
        v
    }

    /// The members an interface and those it extends require; none when one is out of sight or
    /// it is called itself, which no class instance is.
    fn required_all(&mut self, d: usize) -> Option<Vec<String>> {
        let mut out = Vec::new();
        for d in self.ancestors(d).into_iter().chain([d]) {
            let supers = self.supers(d);
            if supers.iter().any(|s| !matches!(self.norm(s), Ty::Inst(..)))
                || self.methods.contains_key(&(d, self.decls[d].name))
            {
                return None;
            }
            out.extend(self.required(d));
        }
        // One of optional members only fits next to any class.
        (!out.is_empty()).then_some(out)
    }

    /// Whether a declaration keeps its field `name` to itself (`private size = 1`).
    fn hidden_field(&self, d: usize, name: &str) -> bool {
        (self.decls[d].parts.iter()).any(|(fi, ti)| {
            let (f, src) = self.files[*fi];
            (f.types[*ti].fields.iter())
                .filter(|x| x.name == name)
                .filter_map(|x| {
                    src.get(x.span.start_byte..x.span.end_byte)?
                        .split_once(name)
                })
                .any(|(head, _)| {
                    (head.split_whitespace()).any(|w| matches!(w, "private" | "protected"))
                })
        })
    }

    /// Whether a class's functions are its instances' and not kept to the class.
    fn open_member(&self, syms: &[(usize, usize)]) -> bool {
        const HIDDEN: u16 = MOD_STATIC | MOD_PRIVATE | MOD_PROTECTED;
        !(syms.iter()).any(|(f, s)| self.facts(*f).symbols[*s].decl.has(HIDDEN))
    }

    /// Whether a member of type `a` may be one of type `p`; a method takes parameters both ways.
    fn stands_for(&mut self, a: &Ty, p: &Ty) -> bool {
        let takes = |s: &Self, t: &Ty| match t {
            Ty::Fun(f, i, _) => {
                let v = &s.facts(*f).symbols[*i].params;
                let own = || v.iter().filter(|p| p.name != "this" && !p.is_variadic);
                let least = own().filter(|p| !p.is_optional).count();
                Some((
                    least,
                    own().count(),
                    v.last().is_some_and(|p| p.is_variadic),
                ))
            }
            Ty::Sig(s) => {
                let n = s.params.len() - usize::from(s.rest);
                Some((0, n, s.rest))
            }
            _ => None,
        };
        let (a, p) = (self.norm(a), self.norm(p));
        let (Some((least, own, _)), Some((_, most, rest))) = (takes(self, &a), takes(self, &p))
        else {
            return self.accepts("", &p, &a, 0) != Some(false);
        };
        let shared = if rest { own } else { own.min(most) };
        (rest || least <= most)
            && self.results_fit(&a, &p)
            && (0..shared).all(|i| {
                let (x, y) = (self.param_of(&a, i), self.param_of(&p, i));
                self.accepts("", &x, &y, 0) != Some(false)
                    || self.accepts("", &y, &x, 0) != Some(false)
            })
    }

    /// Whether a function `a` may stand for `p` by the results both state.
    fn results_fit(&mut self, a: &Ty, p: &Ty) -> bool {
        let (Some((a, a_raw)), Some((p, p_raw))) = (self.stated(a), self.stated(p)) else {
            return true;
        };
        // A promise is what it gives here (`lib::SAME`): the text tells one from a plain value.
        let promise = |raw: &str| raw.starts_with("Promise<");
        let plain = |raw: &str, t: &Ty| {
            matches!(raw, "string" | "number" | "boolean" | "bigint" | "symbol")
                || matches!(t, Ty::Inst(d, _) if self.decls[*d].name == raw
                    && self.decls[*d].kind != TypeKind::TypeAlias)
        };
        if promise(a_raw) && plain(p_raw, &p) || promise(p_raw) && plain(a_raw, &a) {
            return false;
        }
        self.accepts("", &p, &a, 0) != Some(false)
    }

    /// The result a function's type states and its text, unless a type parameter is left in it.
    fn stated(&mut self, t: &Ty) -> Option<(Ty, &'a str)> {
        let (t, raw) = match t {
            Ty::Fun(f, s, env) => {
                let raw = &self.facts(*f).symbols[*s].return_type.as_ref()?.raw;
                (subst(&self.returned(*f, *s), env), raw.trim())
            }
            Ty::Sig(s) => (s.ret.clone(), ""),
            _ => return None,
        };
        let open = |t: &Ty| matches!(t, Ty::Var(..));
        let left = match &t {
            Ty::Union(v) | Ty::Inter(v) => v.iter().any(open),
            t => open(t),
        };
        (!left).then_some((t, raw))
    }

    /// The declared or inferred result of a function, in its own type parameters.
    fn returned(&mut self, f: usize, s: usize) -> Ty {
        if let Some((t, open)) = self.returns.get(&(f, s)) {
            self.lacked += open;
            return t.clone();
        }
        let before = self.lacked;
        let sym = &self.facts(f).symbols[s];
        let at = At {
            f,
            byte: sym.span.start_byte + 1,
        };
        let t = match &sym.return_type {
            Some(t) if t.raw.trim() == "this" => Ty::Var("this".into(), None),
            Some(t) => self.written(&t.raw, at),
            None => {
                let ret = sym.locals.iter().find(|b| b.name == RETURN_LOCAL);
                match ret {
                    Some(b) if matches!(b.source, TypeSource::Receiver(ReceiverExpr::This)) => {
                        Ty::Var("this".into(), None)
                    }
                    Some(b) => self.binding(f, b).map_or(Ty::Any, |t| t.0),
                    None => Ty::Any,
                }
            }
        };
        self.returns
            .insert((f, s), (t.clone(), usize::from(self.lacked > before)));
        t
    }

    // ---- Inference ----

    fn unify_args(&mut self, (f, s): (usize, usize), call: &'a CallSite, sf: usize, env: &mut Env) {
        let params = &self.facts(f).symbols[s].params;
        let skip = params.first().is_some_and(|p| p.name == "this") as usize;
        for i in 0..call.args.len() {
            let last = params.len().saturating_sub(1);
            let rest = params.last().is_some_and(|p| p.is_variadic) && i + skip >= last;
            let p = self.param(f, s, if rest { last } else { i + skip });
            let p = match (rest, p) {
                (true, Ty::Array(e)) => *e,
                (_, p) => p,
            };
            let a = self.arg(sf, call, i);
            self.unify(&p, &a, env, 0);
        }
    }

    /// `Binds(T, t)`: a type parameter of `p` is what stands in its place in `a`.
    fn unify(&mut self, p: &Ty, a: &Ty, env: &mut Env, nest: u8) {
        if nest > 8 || *a == Ty::Any {
            return;
        }
        if let Ty::Var(n, _) = p {
            if !env.iter().any(|(v, _)| v == n) {
                env.push((n.clone(), a.clone()));
            }
            return;
        }
        let (p, a) = (self.norm(p), self.norm(a));
        match (&p, &a) {
            (Ty::Var(..), _) => self.unify(&p, &a, env, nest + 1),
            (Ty::Array(p), Ty::Array(a)) => self.unify(p, a, env, nest + 1),
            (Ty::Array(p), Ty::Tuple(v)) => self.unify(p, &union(v.clone()), env, nest + 1),
            (Ty::Tuple(p), Ty::Tuple(a)) => {
                for (p, a) in p.iter().zip(a) {
                    self.unify(p, a, env, nest + 1);
                }
            }
            (Ty::Lib(n, p), Ty::Lib(m, a)) if n == m => {
                for (p, a) in p.iter().zip(a) {
                    self.unify(p, a, env, nest + 1);
                }
            }
            (Ty::Lib(n, p), Ty::Array(_)) if lib::iterable(n) => {
                let e = self.element(&a);
                if let Some(p) = p.first() {
                    self.unify(p, &e, env, nest + 1);
                }
            }
            (Ty::Inst(d, p), Ty::Inst(..)) => {
                if let Some(v) = self.as_super(&a, *d, 0) {
                    for (p, a) in p.iter().zip(&v) {
                        self.unify(p, a, env, nest + 1);
                    }
                }
            }
            (Ty::Sig(p), _) => {
                let ret = match (&a, p.ctor) {
                    (_, true) => self.instance(&a),
                    _ => self.result(&a, None, None),
                };
                self.unify(&p.ret, &ret, env, nest + 1);
            }
            (Ty::Obj(m), _) => {
                for Member { name, ty, .. } in m.iter() {
                    if name != "[]"
                        && let Some(f) = self.member(&a, name)
                    {
                        self.unify(ty, &f.ty, env, nest + 1);
                    }
                }
            }
            (Ty::Union(v) | Ty::Inter(v), _) => {
                for p in v.clone() {
                    self.unify(&p, &a, env, nest + 1);
                }
            }
            _ => {}
        }
    }

    /// The arguments `t` gives its supertype `d`.
    fn as_super(&mut self, t: &Ty, d: usize, nest: u8) -> Option<Vec<Ty>> {
        let Ty::Inst(c, args) = self.norm(t) else {
            return None;
        };
        if c == d {
            return Some(args);
        }
        if nest > 12 {
            return None;
        }
        let env = self.env(c, &args);
        for s in self.supers(c).iter() {
            if let Some(v) = self.as_super(&subst(s, &env), d, nest + 1) {
                return Some(v);
            }
        }
        None
    }

    /// `ExprType(e, t)` of an argument, once.
    fn arg(&mut self, f: usize, call: &'a CallSite, i: usize) -> Ty {
        let Some(mut a) = call.args.get(i) else {
            return Ty::Any;
        };
        while let ArgExpr::Named { value, .. } = a {
            a = value;
        }
        let key = std::ptr::from_ref(a).addr();
        if let Some((t, open)) = self.args.get(&key) {
            self.lacked += open;
            return t.clone();
        }
        if !self.enter(2, key, 0, "") {
            return Ty::Any;
        }
        let before = self.lacked;
        self.within.push((f, call, i));
        let byte = call.byte_offset;
        let t = self.arg_of(a, At { f, byte });
        self.within.pop();
        self.leave(2, key, 0, "");
        self.args
            .insert(key, (t.clone(), usize::from(self.lacked > before)));
        t
    }

    fn arg_of(&mut self, a: &ArgExpr, at: At) -> Ty {
        let t = match a {
            ArgExpr::Literal(p) => return lib::literal(*p),
            ArgExpr::Constructed(t) => self.construct(t, at),
            ArgExpr::Ident(n) => self.value(n, at),
            ArgExpr::Call {
                receiver,
                method,
                arg_count,
            } => self.call(receiver.as_deref(), method, *arg_count, at),
            ArgExpr::Member { receiver, name } => {
                let r = self.expr(receiver, at);
                r.and_then(|(t, h)| Some((self.member(&t, name)?.ty, h)))
            }
            ArgExpr::Lambda { params, body, .. } => {
                let ret = match body {
                    Some((b, e)) => self.expr(e, At { f: at.f, byte: *b }),
                    None => None,
                };
                return Ty::Sig(Rc::new(Sig {
                    params: vec![Ty::Any; *params],
                    rest: false,
                    ret: ret.map_or(Ty::Any, |t| t.0),
                    ctor: false,
                }));
            }
            ArgExpr::Named { .. } | ArgExpr::Unknown => None,
        };
        t.map_or(Ty::Any, |t| t.0)
    }

    /// What iterating or indexing a value gives; a value that holds nothing is itself (the
    /// extractor reads a literal array and `xs[i]` as what they hold and hold them).
    fn element(&mut self, t: &Ty) -> Ty {
        let t = self.norm(t);
        match &t {
            Ty::Array(e) => (**e).clone(),
            Ty::Tuple(v) => union(v.clone()),
            Ty::Lib(n, args) => lib::element(n, args).unwrap_or(t),
            Ty::Union(v) => {
                let v = v.iter().map(|t| self.element(t)).collect();
                union(v)
            }
            Ty::Inst(d, args) => {
                let mut seen = HashSet::new();
                if let Some(m) = self.inherited(*d, args, "[]", &t, &mut seen) {
                    return m.ty;
                }
                // `class Bag implements Iterable<Item>`, `*[Symbol.iterator](): Iterator<Item>`.
                if let Some(m) = self.member(&t, "[Symbol.iterator]") {
                    let r = self.result(&m.ty, None, Some(&t));
                    let r = self.norm(&r);
                    if let Ty::Lib(n, args) = &r {
                        return lib::element(n, args).unwrap_or(Ty::Any);
                    }
                }
                let env = self.env(*d, args);
                for s in self.supers(*d).iter() {
                    let s = self.norm(&subst(s, &env));
                    if let Ty::Array(_) | Ty::Lib(..) = s {
                        return self.element(&s);
                    }
                }
                t
            }
            Ty::Obj(m) => {
                let v = m.iter().find(|m| m.name == "[]").map(|m| m.ty.clone());
                v.unwrap_or(t)
            }
            _ => t,
        }
    }

    /// `T[K]` in a type.
    fn indexed(&mut self, of: &Ty, key: &Ty) -> Ty {
        match key {
            Ty::Lib(k, _) if k.starts_with('"') => {
                let of = self.norm(of);
                self.member(&of, &k[1..]).map_or(Ty::Any, |m| m.ty)
            }
            Ty::Lib(k, _) if matches!(&**k, "number" | "string") => {
                let of = self.norm(of);
                match self.element(&of) {
                    e if e == of => Ty::Any,
                    e => e,
                }
            }
            _ => Ty::Any,
        }
    }

    /// Argument `k` of those a rest parameter takes: `...hs: [First, Second]`, `...hs: H[]`.
    fn rest_at(&mut self, t: &Ty, k: usize) -> Ty {
        match self.norm(t) {
            Ty::Tuple(v) if k < v.len() => v[k].clone(),
            t => self.element(&t),
        }
    }

    /// Parameter `i` of a function's type.
    fn param_of(&mut self, t: &Ty, i: usize) -> Ty {
        match self.callee(t) {
            Ty::Sig(s) => match s.params.get(i) {
                Some(p) if !s.rest || i + 1 < s.params.len() => p.clone(),
                _ if s.rest => {
                    let last = s.params.len() - 1;
                    self.rest_at(&s.params[last], i - last)
                }
                _ => Ty::Any,
            },
            Ty::Fun(f, s, env) => {
                let p = &self.facts(f).symbols[s].params;
                let i = i + p.first().is_some_and(|p| p.name == "this") as usize;
                let last = p.len().saturating_sub(1);
                let rest = i >= last && p.last().is_some_and(|p| p.is_variadic);
                if i >= p.len() && !rest {
                    return Ty::Any;
                }
                let t = self.param(f, s, i.min(last));
                let t = subst(&t, &env);
                match rest {
                    true => self.rest_at(&t, i - last),
                    false => t,
                }
            }
            Ty::Union(v) | Ty::Inter(v) => {
                let v = v.iter().map(|t| self.param_of(t, i));
                let v: Vec<Ty> = v.filter(|t| *t != Ty::Any).collect();
                union_or_any(v)
            }
            _ => Ty::Any,
        }
    }

    /// `interface F { (x: A): B }`: a value of it is called by its call signature.
    fn callee(&mut self, t: &Ty) -> Ty {
        let t = self.norm(t);
        let name = match &t {
            Ty::Inst(d, _) if self.methods.contains_key(&(*d, self.decls[*d].name)) => {
                self.decls[*d].name
            }
            Ty::Obj(_) => "",
            _ => return t,
        };
        match self.member(&t, name) {
            Some(m) if !m.index => self.norm(&m.ty),
            _ => Ty::Any,
        }
    }

    /// An untyped parameter of a function given to `recv.method(..)`: `(argument, parameter)`.
    fn callback(
        &mut self,
        recv: Option<&ReceiverExpr>,
        method: &str,
        argc: usize,
        (arg, param): (usize, Option<usize>),
        at: At,
    ) -> Option<Typed> {
        let how = format!("callback of {method}()");
        let (links, base) = unchain(recv);
        let site = (self.site(at, method, Some((&links, base)), argc)).map(|c| (at.f, c));
        // The parameter hides a same-named callee (`stream(c, (stream) => ..)`) only inside.
        let at = site.map_or(at, |(f, c)| At {
            f,
            byte: c.byte_offset,
        });
        let (t, this) = match recv {
            None => (self.value(method, at)?.0, None),
            Some(r) => {
                let (t, _) = self.expr(r, at)?;
                let t = self.norm(&t);
                let own = self.member(&t, method).filter(|m| m.ty != Ty::Any);
                match own {
                    Some(m) => (m.ty, Some(t)),
                    None => {
                        let i = param?;
                        let t = self.lib_param(&t, method, arg, i, site)?;
                        return Some((t, "element".to_string()));
                    }
                }
            }
        };
        let ts = match (self.callee(&t), site) {
            (Ty::Fun(f, s, env), Some((sf, call))) => {
                let mut out = Vec::new();
                for s in self.overloads((f, s), site) {
                    let mut own = Env::new();
                    let sym = &self.facts(f).symbols[s];
                    if !sym.decl.type_params.is_empty() {
                        // The other arguments say what the callback is given.
                        for (i, a) in call.args.iter().enumerate().take(sym.params.len()) {
                            if i != arg && !matches!(a, ArgExpr::Lambda { .. }) {
                                let p = self.param(f, s, i);
                                let a = self.arg(sf, call, i);
                                self.unify(&p, &a, &mut own, 0);
                            }
                        }
                    }
                    own.extend(env.iter().cloned());
                    if let Some(this) = &this {
                        own.push(("this".into(), this.clone()));
                    }
                    out.push(Ty::Fun(f, s, Rc::new(own)));
                }
                out
            }
            (t, _) => vec![t],
        };
        let mut found = Vec::new();
        for t in ts {
            let key = (t, arg, param);
            if let Some((p, open)) = self.given.get(&key) {
                self.lacked += open;
                found.push(p.clone());
                continue;
            }
            let before = self.lacked;
            let p = self.param_of(&key.0, arg);
            let p = match param {
                Some(i) => self.param_of(&p, i),
                None => p,
            };
            found.push(p.clone());
            self.given
                .insert(key, (p, usize::from(self.lacked > before)));
        }
        found.retain(|t| *t != Ty::Any);
        Some((merged(found), how)).filter(|(t, _)| *t != Ty::Nil)
    }
}

fn union_or_any(v: Vec<Ty>) -> Ty {
    match v.is_empty() {
        true => Ty::Any,
        false => union(v),
    }
}

/// `A.B.C`, `A.B`, `A`, ``.
fn outward(chain: &Rc<str>) -> Vec<Rc<str>> {
    let mut out = vec![chain.clone()];
    let mut c: &str = chain;
    while !c.is_empty() {
        c = c.rsplit_once('.').map_or("", |(h, _)| h);
        out.push(c.into());
    }
    out
}

fn import_of<'a>(f: &'a FileFacts, name: &str) -> Option<(&'a str, &'a str)> {
    let i = (f.imports.iter()).find(|i| i.local_name == name && i.local_name != "*")?;
    let whole = (f.generics.ts_whole.iter()).find(|(n, _)| n == name);
    let orig = whole.map_or(i.original_name.as_str(), |(_, w)| w);
    Some((unquote(&i.module_path), orig))
}

fn unquote(s: &str) -> &str {
    s.trim_matches(['"', '\'', '`'])
}

fn tree(f: &FileFacts) -> Tree {
    // A variable is no scope; a namespace and an accessor are.
    let mut order: Vec<usize> = (0..f.symbols.len())
        .filter(|i| {
            let s = &f.symbols[*i];
            s.kind != SymbolKind::Variable || s.owner_type.is_some() || s.decl.has(MOD_NAMESPACE)
        })
        .collect();
    order.sort_by_key(|i| {
        let s = &f.symbols[*i].span;
        (s.start_byte, usize::MAX - s.end_byte)
    });
    let mut spans: Vec<(usize, usize, usize, Option<usize>)> = Vec::new();
    let mut open: Vec<usize> = Vec::new();
    for i in order {
        let s = &f.symbols[i].span;
        while open.last().is_some_and(|o| spans[*o].1 <= s.start_byte) {
            open.pop();
        }
        spans.push((s.start_byte, s.end_byte, i, open.last().copied()));
        open.push(spans.len() - 1);
    }
    Tree { spans }
}

/// `const g = o.save.bind(o)`: whether a bare call's name is bound so to a `symbol`.
fn bound_name(f: &FileFacts, c: &CallSite, symbol: &str) -> bool {
    let of = |b: &LocalBinding| {
        b.name == c.callee_name
            && matches!(&b.source, TypeSource::CallReturn { receiver: Some(r), method, .. }
            if method == "bind" && match r {
                ReceiverExpr::FieldChain(v) => v.last().is_some_and(|l| l == symbol),
                ReceiverExpr::Field(_, l) | ReceiverExpr::Ident(l) => l == symbol,
                _ => false,
            })
    };
    f.top_named(&c.callee_name).iter().any(of)
        || (c.enclosing_symbol.and_then(|s| f.symbols.get(s)))
            .is_some_and(|s| s.locals.iter().any(of))
}
