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

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};

use datafrog::{Iteration, Relation};

use super::origin::go_package_clause;
use super::twins::{GLOBAL, match_ns};
use super::{Confidence, in_module, module_dir_name, removed_type};
use crate::ir::{
    CallSite, FileFacts, Import, LangId, ParamDef, RETURN_LOCAL, ReceiverExpr, SymbolDef,
    SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource, callback_param_type, normalize_type_name,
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
/// C++'s own: a class of the repository named like another language's wrapper (`Box<T>`,
/// `Result<T>`) has its own methods.
const CXX_WRAPPERS: &[&str] = &["shared_ptr", "unique_ptr", "weak_ptr", "optional"];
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
    // A C++ pin's namespace is the name's (`Client@a.util`): only the name before it splits.
    let name = t.split('@').next().unwrap_or(t);
    let start = (name.rfind("::").map(|i| i + 2)).max(name.rfind('.').map(|i| i + 1));
    t.get(start.unwrap_or(0)..).unwrap_or("").trim()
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

fn peel(mut t: &str, cxx: bool) -> &str {
    let wrappers = if cxx { CXX_WRAPPERS } else { WRAPPERS };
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
        if wrappers.contains(&base_name(t))
            && let Some(a) = targ_raw(t, 0)
        {
            t = a;
        }
        if t == before {
            return t;
        }
    }
}

fn head(t: &str, cxx: bool) -> &str {
    let p = peel(t, cxx);
    if p.starts_with('[') || p.ends_with("[]") || p.starts_with("chan ") || p.starts_with("<-chan ")
    {
        return "";
    }
    base_name(p)
}

type Parts<'s> = (
    &'s str,
    Option<&'s str>,
    Vec<&'s str>,
    Option<&'s str>,
    Option<&'s str>,
    Option<&'s str>,
);

/// A type text's head, element type, type arguments, held value, Go range key and Go call
/// result: the string functions' values.
fn parts(t: &str, cxx: bool) -> Parts<'_> {
    // A plain name, most strings of a run, is its own head and has no other part.
    if t.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return (t, None, Vec::new(), None, None, None);
    }
    let p = peel(t, cxx);
    let args = (0..).map_while(|j| targ_raw(p, j)).collect();
    let k = key(t).filter(|_| !cxx);
    (
        head(t, cxx),
        elem(t, cxx),
        args,
        held(t).filter(|_| !cxx),
        k,
        func_ret(t).filter(|_| !cxx),
    )
}

/// Go: what a call of a value of function type `func(..) R` gives: its first result.
fn func_ret(t: &str) -> Option<&str> {
    let t = t.trim().strip_prefix("func")?;
    let r = go_result(t.get(closing(t, 0)? + 1..)?);
    (!r.is_empty()).then_some(r)
}

/// Go: the one type argument of an instance `*Box[V]`, which `elem` peels away when a repository
/// type is named like a wrapper (the rules read its pinned name, which is not peeled).
// shortcut: one type argument only; extend with a real miss.
fn sole_targ(t: &str) -> Option<&str> {
    let t = t.trim_start_matches('*');
    targ_raw(t, 0).filter(|_| t.ends_with(']') && targ_raw(t, 1).is_none())
}

/// The index of the bracket closing the one at `open` (`[` or `(`).
fn closing(t: &str, open: usize) -> Option<usize> {
    let (o, c) = match t.as_bytes().get(open)? {
        b'[' => (b'[', b']'),
        b'(' => (b'(', b')'),
        _ => return None,
    };
    let mut depth = 0;
    for (i, &b) in t.as_bytes().iter().enumerate().skip(open) {
        depth += i32::from(b == o) - i32::from(b == c);
        if depth == 0 {
            return Some(i);
        }
    }
    None
}

/// Go: what the first variable of `for k := range x` holds for `x` of type `t`: a map's key, a
/// channel's element, an iterator's first value. A slice's, array's or string's is an index.
fn key(t: &str) -> Option<&str> {
    let t = peel(t, false);
    if t.starts_with("map[") {
        return t.get(4..closing(t, 3)?).map(str::trim);
    }
    if t.starts_with("chan ") || t.starts_with("<-chan ") {
        return elem(t, false);
    }
    // `iter.Seq[K]`, `iter.Seq2[K, V]` (pinned `Seq@_lib`).
    if matches!(base_name(t).split('@').next(), Some("Seq" | "Seq2")) {
        return targ_raw(t, 0);
    }
    // `func(yield func(K, V) bool)`: yield's first parameter, each maybe named.
    let rest = t.strip_prefix("func(")?;
    let open = rest.find("func(")? + 4;
    let ident = |s: &str| s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
    if !ident(rest.get(..open - 4)?.trim()) {
        return None;
    }
    Some(go_result(rest.get(open..=closing(rest, open)?)?)).filter(|p| !p.is_empty())
}

/// The value an `Option` or `Result` holds, which its closures take (`opt.map(|a| ..)`):
/// [`peel`] sees through them, so [`elem`] would give the value's element instead.
fn held(t: &str) -> Option<&str> {
    let t = t.trim().trim_start_matches('&').trim_start();
    let t = t.strip_prefix("mut ").unwrap_or(t);
    matches!(base_name(t), "Option" | "Result")
        .then(|| targ_raw(t, 0))
        .flatten()
}

fn elem(t: &str, cxx: bool) -> Option<&str> {
    let t = peel(t, cxx);
    if let Some(r) = t.strip_prefix("[]") {
        return Some(r);
    }
    if let Some(r) = t.strip_suffix("[]") {
        return Some(r);
    }
    if t.starts_with("map[") {
        return t.get(closing(t, 3)? + 1..);
    }
    if let Some(r) = t
        .strip_prefix("chan ")
        .or_else(|| t.strip_prefix("<-chan "))
    {
        return Some(r.trim());
    }
    // Go's `[N]T`; Rust's `[T]` and `[T; N]` close at the end.
    let array = t.starts_with('[').then(|| closing(t, 0)).flatten();
    if let Some(r) = array.and_then(|i| t.get(i + 1..)).filter(|r| !r.is_empty()) {
        return Some(r);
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

/// Strings of one run, and what the rules' string functions give for each. A type text pinned
/// to its home (see [`pins`]) is a new string; every other one borrows the facts.
#[derive(Default)]
struct Strings<'a> {
    ids: HashMap<Cow<'a, str>, Id>,
    strs: Vec<Cow<'a, str>>,
}

impl<'a> Strings<'a> {
    fn id(&mut self, s: &'a str) -> Id {
        self.cow(Cow::Borrowed(s))
    }

    fn cow(&mut self, s: Cow<'a, str>) -> Id {
        if let Some(&i) = self.ids.get(s.as_ref()) {
            return i;
        }
        let i = self.strs.len() as Id;
        self.strs.push(s.clone());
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
    /// C++ `CrtpCall(c)`: `static_cast<D*>(this)->m()`; `CrtpOf(b, d)`: `d` derives from
    /// `b<d>`.
    crtp_call: Vec<Id>,
    crtp_of: Vec<(Id, Id)>,
    /// `CallFile(c, fi)`, `TypeIn(fi, t)`: the file of a call, the types a file declares.
    call_file: Vec<(Id, Id)>,
    type_in: Vec<(Id, Id)>,
    /// `ESelf(e)`, `ESuper(e)`: `self`/`this`, `super`/`base`.
    e_self: Vec<Id>,
    e_super: Vec<Id>,
    /// `EName(e, n)`: a name; `EField(e, b, f)`: `b.f`; `ECall(e, b, m)`: `b.m()`;
    /// `ECallFree(e, m)`: `m()`; `ETy(e, t)`: a value of written type `t` (`new T`, a cast,
    /// a literal); `EElem(e, b)`: an element of `b`; `EAlt(e, b)`: one of several values; Go
    /// `EKey(e, b)`: the first variable of `range b`.
    e_name: Vec<(Id, Id)>,
    /// Go: `EPin(e, p)`: the type a name `EName(e, n)` means if it is one, pinned to its
    /// home; `n` stays as written, the key its local, parameter or package is found by.
    e_pin: HashMap<Id, Id>,
    e_field: Vec<(Id, Id, Id)>,
    e_call: Vec<(Id, Id, Id)>,
    /// Go `ECallVal(e, v)`: `ECallFree(e, m)`'s name `m` as a value `v`.
    e_call_val: Vec<(Id, Id)>,
    /// Go `ERef(c)`: site `c` is a method value, no call.
    ref_site: HashSet<Id>,
    e_call_free: Vec<(Id, Id)>,
    e_ty: Vec<(Id, Id)>,
    e_elem: Vec<(Id, Id)>,
    e_alt: Vec<(Id, Id)>,
    e_key: Vec<(Id, Id)>,
    /// `EAt(e, s, at)`: the symbol and byte offset an expression is in.
    e_at: Vec<(Id, Id, usize)>,
    /// `Local(s, n, d, hi, v)`: a local `n` of symbol `s` declared at `d`, in scope until `hi`,
    /// bound to value `v` (a file's top-level scope is a symbol too, see `SymTop`).
    local: Vec<(Id, Id, usize, usize, Id)>,
    /// `Param(s, n, t)`: a typed parameter; `ParamName(s, n)`: any parameter.
    param: Vec<(Id, Id, Id)>,
    param_name: Vec<(Id, Id)>,
    /// `ExtOf(cls, m, x, d)`: static class `cls` (in package or library `d`) declares extension
    /// method `m` of type `x`; Dart: `ExtSym(s)`, symbol `s` is an extension's member.
    ext_of: Vec<(Id, Id, Id, Id)>,
    ext_sym: HashSet<Id>,
    /// `SymOwner(s, o)`: symbol `s` is a member of `o`; `SymTop(s, t)`: `t` is its file's top
    /// level; `SymBound(s, p, b)`: type parameter `p` is bounded by `b` in `s`.
    sym_owner: Vec<(Id, Id)>,
    sym_top: Vec<(Id, Id)>,
    sym_bound: Vec<(Id, Id, Id)>,
    /// `Method(o, m, r, s)`: `o` declares method `m` returning `r` (`""` when unwritten).
    method: Vec<(Id, Id, Id, Id)>,
    /// Go `MethodSig(o, m, g)`: `o`'s method `m` takes parameter types and a result count `g`.
    method_sig: Vec<(Id, Id, Id)>,
    /// Pairs of `method_sig` signatures that `go_sigs_compatible` accepts (both ways).
    sig_compat: HashSet<(Id, Id)>,
    /// C++ `VirtualDecl(o, m)`: `o` declares `m` `virtual`, `override` or `final`.
    virt: Vec<(Id, Id)>,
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
    /// `Alias(a, t)`: `type a = t`, `use t as a`; `ImportIn(t, n)`: a name imported in the file
    /// whose top level is `t`.
    alias: Vec<(Id, Id)>,
    import_in: Vec<(Id, Id)>,
    trait_def: Vec<Id>,
    /// Rules-only: `ECbFree(e, m, i, j)`: parameter `j` of the closure passed as argument `i`
    /// of `m()`; `ECb(e, b, m, i, j)`: the same of `b.m()`; `CbArg(s, i, j, t)`: function `s`
    /// takes a callback as parameter `i` whose parameter `j` is `t`; `FnSym(m, s)`.
    e_cb_free: Vec<(Id, Id, usize, usize)>,
    e_cb: Vec<(Id, Id, Id, usize, usize)>,
    cb_arg: Vec<(Id, usize, usize, Id)>,
    fn_sym: Vec<(Id, Id)>,
    /// Go: `EFile(e)` the file of each expression (by id), `FileDir(fi)` each file's package
    /// directory; `PkgVar(d, n, v)`: package `d` declares variable `n` bound to value `v`;
    /// `FnIn(d, m, r)`: package `d` declares function `m` returning `r`, or type `m` (`r` the
    /// type, a conversion `m(x)`); `PkgRef(e, d)`: name `e` is an import of package `d`;
    /// `PkgOut(e)`: an import of a package outside the module; `GoNew(c)`: call `c` is a
    /// composite literal `T{..}`.
    e_file: Vec<Id>,
    file_dir: Vec<Id>,
    pkg_var: Vec<(Id, Id, Id)>,
    fn_in: Vec<(Id, Id, Id)>,
    /// Go: `GenRet(d, m, i, k)`: function `m` of package `d` returns its type parameter, which
    /// parameter `i` binds as itself (k 0), as its element (1) or as its key (2);
    /// `EArg(e, i, x)`: the call `e` has argument `i` = `x`.
    gen_ret: Vec<(Id, Id, usize, u8)>,
    e_arg: Vec<(Id, usize, Id)>,
    pkg_ref: Vec<(Id, Id)>,
    pkg_out: Vec<Id>,
    go_new: HashSet<Id>,
    /// Go: `Under(t, u)`: defined type `t` is made of collection or function type `u`.
    under: Vec<(Id, Id)>,
    /// Go: `Core(t, u)`: defined type `t` is written over `u` (`int`, `struct`, `[]byte`);
    /// `Term(i, u)`: the constraint interface `i` admits types whose core is `u`.
    core: Vec<(Id, Id)>,
    term: Vec<(Id, Id)>,
    /// Dart: `Sees(fi, d)`: file `fi` sees library `d` unprefixed (its own among them);
    /// `Open(fi)`: one it sees is a repository URI no loaded file answers.
    sees: Vec<(Id, Id)>,
    /// Dart: `SeesName(fi, d)`, file `fi` sees the queried name bare in library `d`: imported
    /// unprefixed as its combinators let the name through, and the file's own library if the
    /// name is `_`-private.
    sees_name: HashSet<(Id, Id)>,
    dart_open: HashSet<Id>,
    /// Dart: `Static(s)`, a `static` member; `Promote(e, t, p)`, `if (y is t)` binds `y` to `e`
    /// where `p` is `y` before the test.
    static_sym: HashSet<Id>,
    promote: Vec<(Id, Id, Id)>,
    /// Dart: `ExtSees(fi, d)`, file `fi` imports library `d` (with a prefix or not) as the
    /// combinators let the queried extension through; `Heritage(t, bases, mixins)`, the types
    /// whose bodies `t` inherits: its superclass (a mixin's `on` types) and its mixins in order.
    ext_sees: HashSet<(Id, Id, Id)>,
    heritage: HashMap<Id, (Vec<Id>, Vec<Id>)>,
}

/// Flattens receiver and type-source trees into expression facts.
struct Builder<'a> {
    s: Strings<'a>,
    i: Input,
    next: Id,
    /// The rules-only mode's homes, to pin the type names of file `fi` being loaded.
    homes: Option<&'a Homes<'a>>,
    fi: usize,
    /// How each typed-value node was written: `new`, `cast`, `literal`.
    how_ty: HashMap<Id, &'static str>,
    /// C++ in the rules-only mode (`Flag(5)`); `at`: where the type texts being read are
    /// written, the namespace that decides a twin's name.
    cxx: bool,
    at: usize,
    /// Go in the rules-only mode.
    go: bool,
    /// Dart in the rules-only mode.
    dart: bool,
    /// Go: the type parameters of the function being loaded, which hide package types of their
    /// names, each with the type a value of it is read as (see `go_tparams`).
    tparams: Vec<(&'a str, &'a str)>,
}

impl<'a> Builder<'a> {
    /// A type text written in the file being loaded, its names pinned to their homes.
    fn t(&mut self, t: &'a str) -> Id {
        if let Some(u) = go_tparam_subst(t, &self.tparams) {
            return self.t_owned(u);
        }
        match self.homes.and_then(|h| h.rewrite(self.fi, t, self.at)) {
            Some(r) => self.s.cow(Cow::Owned(r)),
            None => self.s.id(t),
        }
    }

    /// The head of a supertype text written in the file being loaded, pinned.
    fn t_head(&mut self, t: &'a str) -> Id {
        match self.homes.and_then(|h| h.rewrite(self.fi, t, self.at)) {
            Some(r) => self.s.cow(Cow::Owned(head(&r, self.cxx).to_string())),
            None => self.s.id(head(t, self.cxx)),
        }
    }

    /// A type text computed from the file being loaded, pinned.
    fn t_owned(&mut self, t: String) -> Id {
        let t = go_tparam_subst(&t, &self.tparams).unwrap_or(t);
        let r = self.homes.and_then(|h| h.rewrite(self.fi, &t, self.at));
        self.s.cow(Cow::Owned(r.unwrap_or(t)))
    }

    fn node(&mut self, s: Id, at: usize) -> Id {
        let e = self.next;
        self.next += 1;
        self.i.e_at.push((e, s, at));
        if self.go || self.dart {
            self.i.e_file.push(self.fi as Id);
        }
        e
    }

    fn name(&mut self, n: &'a str, s: Id, at: usize) -> Id {
        let e = self.node(s, at);
        // C++'s one such keyword is `this`: a `self`, `base` or `parent` there is a value. Go has
        // none; its extractor writes a method's receiver as `this`. Dart's are `this`, `super`.
        let this = match (self.cxx, self.go) {
            (true, _) | (_, true) => n == "this",
            _ if self.dart => n == "this",
            _ => matches!(n, "self" | "this" | "Self" | "Me" | "MyClass" | "static"),
        };
        let sup = match self.dart {
            true => n == "super",
            false => matches!(n, "super" | "base" | "MyBase" | "parent"),
        };
        if this {
            self.i.e_self.push(e);
        } else if !self.cxx && !self.go && sup {
            self.i.e_super.push(e);
        } else {
            self.at = at;
            let p = self.t(n);
            let n = match self.go {
                true => self.s.id(n),
                false => p,
            };
            if p != n {
                self.i.e_pin.insert(e, p);
            }
            self.i.e_name.push((e, n));
        }
        e
    }

    fn ty(&mut self, t: &'a str, s: Id, at: usize) -> Id {
        let e = self.node(s, at);
        self.at = at;
        let t = self.t(t);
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
        // C++: `std::make_unique<T>()` makes the smart pointer of its type argument.
        // ExprType(e, unique_ptr<T>) <- Flag(5), ECall(e, _, make_unique<T>).
        let made = (m.strip_prefix("make_unique<").map(|t| ("unique_ptr", t)))
            .or_else(|| m.strip_prefix("make_shared<").map(|t| ("shared_ptr", t)));
        if self.cxx
            && let Some((ptr, t)) = made
        {
            let e = self.node(s, at);
            self.at = at;
            let t = self.t_owned(format!("{ptr}<{t}"));
            self.i.e_ty.push((e, t));
            return e;
        }
        let b = recv.map(|r| self.recv(r, s, at));
        // Go: `g()` may call a variable `g` of function type.
        let v = (self.go && b.is_none()).then(|| self.name(m, s, at));
        let e = self.node(s, at);
        let (name, m) = (m, self.s.id(m));
        match b {
            Some(b) => self.i.e_call.push((e, b, m)),
            None => self.i.e_call_free.push((e, m)),
        }
        self.i.e_call_val.extend(v.map(|v| (e, v)));
        // EArg(e, i, x) <- Flag(go), the call e's argument i is the name or literal x.
        // shortcut: an argument that is a call or another expression is not read; the result
        // must be exactly a type parameter (not `[]P`, `*P`); follow them when a real miss shows up.
        if self.go
            && let Some((_, src)) = self.homes.and_then(|h| h.files.get(self.fi))
        {
            for (i, a) in go_call_args(src, recv, name, at).into_iter().enumerate() {
                let x = match a {
                    Some((false, n)) => self.name(n, s, at),
                    Some((true, t)) => self.ty(t, s, at),
                    None => continue,
                };
                self.i.e_arg.push((e, i, x));
            }
        }
        e
    }

    fn recv(&mut self, r: &'a ReceiverExpr, s: Id, at: usize) -> Id {
        match r {
            ReceiverExpr::This => self.name("this", s, at),
            ReceiverExpr::Ident(n) => self.name(n, s, at),
            ReceiverExpr::FieldChain(v) => {
                let mut e = self.name(v.first().map_or("", String::as_str), s, at);
                for f in v.iter().skip(1) {
                    e = self.field(e, f, s, at);
                }
                e
            }
            ReceiverExpr::Constructed(t) | ReceiverExpr::Lookup { class: t, .. } => {
                let e = self.ty(t, s, at);
                self.how_ty.insert(e, "new");
                e
            }
            ReceiverExpr::Cast(t) => {
                let e = self.ty(t, s, at);
                self.how_ty.insert(e, "cast");
                e
            }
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
            TypeSource::Constructed(t) => {
                let e = self.ty(t, s, at);
                self.how_ty.insert(e, "inferred new");
                e
            }
            TypeSource::Literal(p) => {
                let e = self.ty(p.canonical_name(), s, at);
                self.how_ty.insert(e, "literal");
                e
            }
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
            TypeSource::KeyOf(r) => {
                let b = self.recv(r, s, at);
                let e = self.node(s, at);
                self.i.e_key.push((e, b));
                e
            }
            TypeSource::Receiver(r) => self.recv(r, s, at),
            TypeSource::Branch(b) => self.source(b, s, at),
            TypeSource::CallbackParam {
                receiver,
                method,
                arg_index,
                param_index: Some(j),
                ..
            } if self.homes.is_some() => {
                let b = receiver.as_ref().map(|r| self.recv(r, s, at));
                let e = self.node(s, at);
                let m = self.s.id(method);
                match b {
                    Some(b) => self.i.e_cb.push((e, b, m, *arg_index, *j)),
                    None => self.i.e_cb_free.push((e, m, *arg_index, *j)),
                }
                e
            }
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

    fn load_file(&mut self, f: &'a FileFacts, src: &str, base: Id, hot: &[bool], fi: Id) {
        let top = base + f.symbols.len() as Id;
        // Dart: a library (the file and its parts) is what Go's package directory is.
        let lib = (self.homes.filter(|_| self.dart))
            .and_then(|h| h.ctx.get(self.fi))
            .map(|c| c.lib.as_str());
        let dir = (f.path.parent().and_then(Path::to_str)).unwrap_or("");
        // Go: an external test package is another package; no package lives in `_test/`.
        let dir = match lib {
            Some(l) => self.s.id(l),
            None if self.go => self.s.cow(go_pkg(f, src)),
            None => self.s.id(dir),
        };
        if self.go || self.dart {
            self.i.file_dir.push(dir);
        }
        for l in &f.top_locals {
            let v = self.source(&l.source, top, l.decl_byte);
            let n = self.s.id(&l.name);
            self.i
                .local
                .push((top, n, l.decl_byte, l.scope_span.end_byte, v));
            // Go: a package's variables are seen by all its files (Dart: a library's).
            // PkgVar(d, n, v) <- Flag(go), FileDir(fi, d), TopLocal(fi, n, v).
            if self.go || self.dart {
                self.i.pkg_var.push((dir, n, v));
            }
        }
        for t in &f.types {
            self.at = t.span.start_byte;
            let tn = self.t(&t.name);
            if matches!(t.kind, TypeKind::Trait | TypeKind::Interface) {
                self.i.trait_def.push(tn);
            }
            self.i.type_decl.push(tn);
            self.i.type_in.push((fi, tn));
            // FnIn(d, t, t) <- Flag(go), FileDir(fi, d), TypeDef(fi, t).    (a conversion `t(x)`)
            // Dart: the unnamed constructor `T()`, `p.T()`.
            if self.go || self.dart {
                let raw = self.s.id(&t.name);
                self.i.fn_in.push((dir, raw, tn));
            }
            // Rules-only: a type the diff removed (impact) is kept for its members, no longer
            // as its supertypes' subtype. Only the entry put back is: a live type a removed
            // field merged into keeps its `impl`s.
            // Implements(t, s) <- TypeIn(fi, t), Super(t, s), !(Flag(only), Removed(fi, t)).
            let gone = self.homes.is_some() && readded(t) && removed_type(&f.path, &t.name);
            // Go: an embedded `resource.Titled` keeps the package the extractor's name drops.
            // Implements(t, q.s) <- Flag(go), Super(t, s), written `q.s` as a field of t.
            let body = (self.homes.filter(|_| self.go))
                .and_then(|h| h.files.get(self.fi))
                .and_then(|x| x.1.get(t.span.start_byte..t.span.end_byte))
                .unwrap_or("");
            // Dart: `extends p.Base` keeps the import prefix the extractor's name drops.
            let dart_head = (self.homes.filter(|_| self.dart))
                .and_then(|h| h.files.get(self.fi))
                .and_then(|x| x.1.get(t.span.start_byte..t.span.end_byte))
                .and_then(|s| s.split(['{', ';']).next())
                .unwrap_or("");
            let written = |sup: &'a str| {
                (go_embedded(body, sup).or_else(|| dart_written(dart_head, sup))).unwrap_or(sup)
            };
            for sup in t.supertypes.iter().filter(|_| !gone) {
                let h = self.t_head(written(sup));
                self.i.implements.push((tn, h));
            }
            // Core(t, u) <- Flag(go), TypeDef(t), written `type t u`.
            // Term(i, u) <- Flag(go), TypeDef(i), an interface with the type element `~u | ..`.
            if self.go && !body.is_empty() {
                let core = go_core(body, &t.name);
                if let Some(c) = core.filter(|_| t.kind != TypeKind::Interface) {
                    self.i.core.push((tn, self.s.cow(Cow::Owned(c))));
                }
                for u in (t.supertypes.iter())
                    .filter(|s| s.contains(['~', '|']) || GO_BASIC.contains(&s.as_str()))
                    .flat_map(|s| s.split('|'))
                {
                    let u: String = u
                        .trim()
                        .trim_start_matches('~')
                        .split_whitespace()
                        .collect();
                    self.i.term.push((tn, self.s.cow(Cow::Owned(u))));
                }
            }
            // Under(t, u) <- Flag(go), TypeDef(t), written `type t u`, u a collection or function.
            if let Some(u) = go_under(body, &t.name) {
                let u = self.t(u);
                self.i.under.push((tn, u));
            }
            if self.homes.is_some() && self.dart {
                let (bases, mixins) = dart_heritage(dart_head);
                let mut ids = |v: Vec<String>| -> Vec<Id> {
                    (v.iter())
                        .filter_map(|n| t.supertypes.iter().find(|s| *s == n))
                        .map(|s| self.t_head(written(s)))
                        .collect()
                };
                let her = (ids(bases), ids(mixins));
                self.i.heritage.insert(tn, her);
            }
            if self.cxx {
                let src = self
                    .homes
                    .and_then(|h| h.files.get(self.fi))
                    .map_or("", |x| x.1);
                let body = src.get(t.span.start_byte..t.span.end_byte).unwrap_or("");
                // CrtpOf(b, t) <- Flag(5), TypeDef(t), Super(t, b), written `b<t>`.
                let bases = body.split('{').next().unwrap_or("");
                for sup in &t.supertypes {
                    let args = bases
                        .split(&format!("{sup}<"))
                        .nth(1)
                        .and_then(|r| r.split('>').next());
                    let last = |a: &str| a.trim().rsplit("::").next().unwrap_or("").to_string();
                    if args.is_some_and(|a| last(a.split(',').next().unwrap_or("")) == t.name) {
                        let b = self.t_head(sup);
                        self.i.crtp_of.push((b, tn));
                    }
                }
            }
            for fd in &t.fields {
                let name = self.s.id(&fd.name);
                if let Some(tr) = &fd.type_ref {
                    let ty = self.t(&tr.raw);
                    self.i.field.push((tn, name, ty));
                } else if let Some(init) = &fd.init {
                    let v = self.source(init, top, fd.span.start_byte);
                    self.i.field_init.push((tn, name, v));
                }
            }
        }
        for (t, sup, args) in &f.generics.supers {
            let (t, sup) = (self.t(t), self.t_head(sup));
            for (i, a) in args.iter().enumerate() {
                let a = self.t(a);
                self.i.super_arg.push((t, sup, i, a));
            }
        }
        for (t, ps) in &f.generics.params {
            let t = self.t(t);
            for (i, p) in ps.iter().enumerate() {
                let p = self.s.id(p);
                self.i.type_param.push((t, i, p));
            }
        }
        for (i, p, bd) in &f.generics.sym_bounds {
            let (p, bd) = (self.s.id(p), self.t(bd));
            self.i.sym_bound.push((base + *i as Id, p, bd));
        }
        // Dart: prefixes and visible libraries come with the file's context (`PkgRef`, `Sees`).
        for im in f.imports.iter().filter(|_| !self.dart) {
            let l = self.s.id(&im.local_name);
            self.i.import_in.push((top, l));
            // C++: an alias sharing a declared type's name is meant only where the homes say.
            let declared = || {
                self.homes
                    .is_some_and(|h| h.repo.contains(im.local_name.as_str()))
            };
            if im.local_name != im.original_name
                && im.local_name != "*"
                && !(self.cxx && declared())
            {
                let o = self.s.id(&im.original_name);
                self.i.alias.push((l, o));
            }
        }
        for (i, s) in f.symbols.iter().enumerate() {
            let id = base + i as Id;
            self.tparams = match self.go {
                true => go_tparams(&s.signature),
                false => Vec::new(),
            };
            self.i.sym_top.push((id, top));
            self.at = s.span.start_byte;
            let raw = s.return_type.as_ref().map_or("", |t| t.raw.as_str());
            let ret = self.t(if self.go { go_result(raw) } else { raw });
            let name = self.s.id(&s.name);
            match &s.owner_type {
                Some(o) => {
                    let o = self.t(o);
                    if let Some(cls) = &s.trait_name {
                        let cls = self.s.id(cls);
                        self.i.ext_of.push((cls, name, o, dir));
                        // FnIn(d, x, x) <- Flag(dart), FileDir(fi, d), ExtOf(x, _, _, d).
                        //     (an explicit application `p.X(o)`)
                        if self.dart {
                            self.i.ext_sym.insert(id);
                            self.i.fn_in.push((dir, cls, cls));
                        }
                    }
                    self.i.sym_owner.push((id, o));
                    self.i.method.push((o, name, ret, id));
                    if self.go {
                        let sig = go_method_sig(&s.params, raw_results(&s.return_type));
                        self.i
                            .method_sig
                            .push((o, name, self.s.cow(Cow::Owned(sig))));
                    }
                    let kw = |w: &str| {
                        (s.signature
                            .split(|c: char| !c.is_alphanumeric() && c != '_'))
                        .any(|x| x == w)
                    };
                    if self.cxx && (kw("virtual") || kw("override") || kw("final")) {
                        self.i.virt.push((o, name));
                    }
                    if self.dart && kw("static") {
                        self.i.static_sym.insert(id);
                    }
                }
                None if s.kind != SymbolKind::Variable => {
                    self.i.fn_def.push((name, ret));
                    self.i.fn_sym.push((name, id));
                    // FnIn(d, m, r) <- Flag(go), FileDir(fi, d), FnDef(fi, m, r).
                    if self.go || self.dart {
                        self.i.fn_in.push((dir, name, ret));
                    }
                    // GenRet(d, m, i, k) <- Flag(go), FileDir(fi, d), FnDef(fi, m, r), r a type
                    //     parameter, i the first parameter binding it as itself, element or key.
                    if self.go && self.tparams.iter().any(|&(n, _)| n == go_result(raw)) {
                        let res = go_result(raw);
                        let bind = s
                            .params
                            .iter()
                            .map_while(|p| p.type_ref.as_ref().map(|t| t.raw.trim()))
                            .take_while(|pt| !pt.starts_with("..."))
                            .enumerate()
                            .find_map(|(i, pt)| {
                                let kind = if pt == res {
                                    0
                                } else if elem(pt, false) == Some(res) || sole_targ(pt) == Some(res)
                                {
                                    1
                                } else if key(pt) == Some(res) {
                                    2
                                } else {
                                    return None;
                                };
                                Some((i, kind))
                            });
                        if let Some((i, kind)) = bind {
                            self.i.gen_ret.push((dir, name, i, kind));
                        }
                    }
                    // Go: a function as a value, of its function type; only one taking a
                    // function is ranged over (`for u := range raw` of `raw(yield func(U) bool)`).
                    // PkgVar(d, m, v) <- Flag(go), FileDir(fi, d), FnDef(fi, m, _), (one parameter
                    //     of function type), v = a value of the function's type.
                    if let [p] = s.params.as_slice()
                        && let Some(pt) = p.type_ref.as_ref().filter(|t| t.raw.starts_with("func("))
                        && self.go
                    {
                        let e = self.node(top, s.span.start_byte);
                        let t = self.t_owned(format!("func({}) {raw}", pt.raw));
                        self.i.e_ty.push((e, t));
                        self.i.pkg_var.push((dir, name, e));
                    }
                }
                None => {}
            }
            // Callback parameters' types, which closures passed to the function take.
            if self.homes.is_some() {
                for (i, p) in s.params.iter().enumerate() {
                    let raw = p.type_ref.as_ref().map_or("", |t| t.raw.as_str());
                    for j in 0.. {
                        let Some(t) = callback_param_type(raw, j) else {
                            break;
                        };
                        let t = self.t_owned(t.raw);
                        self.i.cb_arg.push((id, i, j, t));
                    }
                }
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
            self.at = s.span.start_byte;
            for p in &s.params {
                let n = self.s.id(&p.name);
                self.i.param_name.push((id, n));
                // Go's `xs ...T` is a `[]T` in the body (only Go's rule extractors mark one).
                if let Some(t) = &p.type_ref {
                    let t = match p.is_variadic {
                        true => self.t_owned(format!("[]{}", t.raw)),
                        false => self.t(&t.raw),
                    };
                    self.i.param.push((id, n, t));
                }
            }
            for l in s.locals.iter().filter(|l| l.name != RETURN_LOCAL) {
                // Promote(e, t, p) <- Flag(dart), Local(s, n, d, _, e), written `if (n is t)`,
                //     EName(p, n), EAt(p, s, d).    (`p` is `n` before the test)
                let v = match &l.source {
                    TypeSource::Promoted(t) => {
                        let e = self.node(id, l.decl_byte);
                        self.at = l.decl_byte;
                        let t = self.t(&t.raw);
                        let p = self.name(&l.name, id, l.decl_byte);
                        self.i.promote.push((e, t, p));
                        e
                    }
                    src => self.source(src, id, l.decl_byte),
                };
                let n = self.s.id(&l.name);
                self.i
                    .local
                    .push((id, n, l.decl_byte, l.scope_span.end_byte, v));
            }
        }
        self.tparams.clear();
    }
}

// ---- Modules and homes (rules-only mode): which declaration a type name written in a file
// means. Evaluated per name on demand (a bounded recursion with the rules' meaning), since only
// the names of twin types, aliases and other crates' imports change anything.
//
// DeclIn(fi, n)            <- TypeDef(fi, n), !ImplBlock(fi, n).
// Twin(n)                  <- DeclIn(fi, n), DeclIn(fj, n), (fi != fj).
// Means(fi, n, n, fi)      <- DeclIn(fi, n).                         (a file's own type wins)
// Means(fi, n, o2, fk)     <- !DeclIn(fi, n), Import(fi, n, o, p), (!p.contains("::")),
//                             Means(fi, o, o2, fk).                  (`type n = o`)
// Means(fi, n, o2, fk)     <- !DeclIn(fi, n), Import(fi, n, o, p), ModuleFile(fi, p, fj),
//                             Means(fj, o, o2, fk).                  (`use p::o as n`, re-exports)
// Means(fi, n, o2, fk)     <- !DeclIn(fi, n), !Imported(fi, n), Glob(fi, fj), Means(fj, n, o2, fk).
// Pin(fi, n, o@_lib)       <- Import(fi, n, o, _), External(fi, n), DeclIn(_, o).
// Pin(fi, n, o@fk)         <- Twin(o), Means(fi, n, o, fk), !Means(fi, n, o, fl), (fl != fk).
// Pin(fi, n, o@_any)       <- Twin(o), Means(fi, n, o, fk), Means(fi, n, o, fl), (fl != fk).
// Pin(fi, n, n@_any)       <- Twin(n), !Means(fi, n, _, _).
// Pin(fi, n, o)            <- Import(fi, n, o, _), (o != n), !Twin(o).
// `ModuleFile(fi, p, fj)`: module path `p` written in `fi` is file `fj` (`crate::`, `self::`,
// `super::` from the crate root or the file's module; another crate's by its path's tail).

/// Dart: the types a declaration's header (`class X extends A with M, N implements I`, `mixin M
/// on A`, `class X = A with M`) inherits bodies from: its superclass or `on` types, then its
/// mixins in order; an interface gives none. Names as `normalize_type_name` has them.
fn dart_heritage(head: &str) -> (Vec<String>, Vec<String>) {
    let mut flat = String::new();
    let mut depth = 0usize;
    for ch in head.chars() {
        match ch {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => flat.push(' '),
            _ if depth == 0 => flat.push(ch),
            _ => {}
        }
    }
    let (mut bases, mut mixins, mut at) = (Vec::new(), Vec::new(), 0u8);
    for w in flat.split_whitespace() {
        match w {
            "extends" | "on" | "=" => at = 1,
            "with" => at = 2,
            "implements" => at = 0,
            w if at == 1 => bases.push(normalize_type_name(w)),
            w if at == 2 => mixins.push(normalize_type_name(w)),
            _ => {}
        }
    }
    (bases, mixins)
}

/// Dart: supertype `sup` as a declaration's header `head` writes it with an import prefix
/// (`p.Base`), if it does.
fn dart_written<'s>(head: &'s str, sup: &str) -> Option<&'s str> {
    (head.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$' || c == '.')))
        .find(|w| (w.strip_suffix(sup)).is_some_and(|q| q.len() > 1 && q.ends_with('.')))
}

/// Dart: the combinators of one directive, `show:A,b;hide:A` (see `dart_directive`), as what
/// they show (all, or the names) and hide: a name passes when every one of them lets it.
pub(super) fn dart_combinator(c: &str) -> (Option<Vec<String>>, Vec<String>) {
    let (mut show, mut hide): (Option<Vec<String>>, Vec<String>) = (None, Vec::new());
    for c in c.split(';') {
        let names = |l: &str| l.split(',').map(str::to_string).collect::<Vec<_>>();
        match c.split_once(':') {
            Some(("show", l)) => {
                let l = names(l);
                show = Some(match show {
                    Some(s) => s.into_iter().filter(|n| l.contains(n)).collect(),
                    None => l,
                });
            }
            Some(("hide", l)) => hide.extend(names(l)),
            _ => {}
        }
    }
    (show, hide)
}

/// Pin suffixes: a repository type's name taken from another crate, a twin nothing decides.
const LIB: &str = "_lib";
const ANY: &str = "_any";

/// What the session tells the rules-only mode about one file: its home key (`twins.rs`), the
/// names its `use` items take from another crate (`origin.rs`), and the names a path's first
/// segment can give its crate (its directories under the root, its `Cargo.toml` package).
#[derive(Clone)]
pub(super) struct FileCtx {
    pub(super) key: String,
    pub(super) external: HashSet<String>,
    pub(super) crates: Vec<String>,
    /// Go: the package directory each import of the file names, by its local name (`.` for a
    /// dot import); `None` for a package outside the module (the standard library, a
    /// dependency).
    pub(super) pkgs: Vec<(String, Option<PathBuf>)>,
    /// Dart: the file's library (its defining file's path, a part's too) and the libraries it
    /// sees.
    pub(super) lib: String,
    pub(super) dart: Vec<DartLib>,
}

/// Dart: a library a file sees, as an import brings it (or the file's own, prefix `""`): its
/// prefix, its defining file (`None` outside the repository: `dart:`, another package's; the
/// empty path for a URI of the repository no file answers), and what the `show` and `hide`
/// combinators on the way keep.
#[derive(Clone)]
pub(super) struct DartLib {
    pub(super) prefix: String,
    pub(super) file: Option<PathBuf>,
    pub(super) show: Option<Vec<String>>,
    pub(super) hide: Vec<String>,
}

impl DartLib {
    fn admits(&self, n: &str) -> bool {
        self.show.as_ref().is_none_or(|s| s.iter().any(|x| x == n))
            && !self.hide.iter().any(|x| x == n)
    }

    /// The library's key (`FileDir`), when the repository has it.
    fn key(&self) -> Option<&str> {
        self.file
            .as_deref()
            .and_then(Path::to_str)
            .filter(|k| !k.is_empty())
    }
}

/// The declarations (name, file) each (file, name) means.
type Meant<'a> = HashMap<(usize, &'a str), Vec<(&'a str, usize)>>;
/// What each name written in each file is pinned to.
type Pinned = HashMap<usize, HashMap<String, Option<String>>>;
/// C++ aliases by name: what each means, its file, its namespace (a member's: its class's path, a
/// block's: none) and, written in a block or a class body, the bytes where it is meant.
type Aliases<'a> = HashMap<&'a str, Vec<(&'a str, usize, String, Option<(usize, usize)>)>>;

/// The loaded files' declarations and module layout, for pinning type names.
pub(super) struct Homes<'a> {
    files: &'a [(&'a FileFacts, &'a str)],
    ctx: &'a [FileCtx],
    decl: HashSet<(usize, &'a str)>,
    twins: HashSet<&'a str>,
    /// Every declared type name (the key borrowing the facts).
    repo: HashSet<&'a str>,
    by_path: HashMap<&'a Path, usize>,
    /// Files by stem, and `mod.rs` also by its directory's name: the files a module path's last
    /// segment can name, so a path is not matched against every loaded file.
    by_stem: HashMap<&'a OsStr, Vec<usize>>,
    /// Per file its imports by local name, in order: a generated header has thousands.
    imports: Vec<HashMap<&'a str, Vec<&'a Import>>>,
    /// `pin` by file and name: a file writes the same type names in many type texts.
    /// Keyed by file, then name, so a hit allocates no key.
    pinned: RefCell<Pinned>,
    /// `pin_path` by file and path.
    pinned_paths: RefCell<Pinned>,
    /// `means` by file and name.
    meant: RefCell<Meant<'a>>,
    /// C++: per file its scopes, the files it includes, and the namespaces declaring each type
    /// name (its twins are the names of two or more).
    cxx: bool,
    scopes: Vec<CxxScopes>,
    includes: Vec<Vec<usize>>,
    ns_of: HashMap<&'a str, Vec<String>>,
    /// The (file, namespace) of each declaration of a type name.
    ns_decl: HashMap<&'a str, Vec<(usize, String)>>,
    /// C++: `typedef Repo R;` / `using R = Repo;` by name.
    aliases: Aliases<'a>,
    /// Go: a package is a directory; the loaded files of each.
    go: bool,
    by_dir: HashMap<&'a Path, Vec<usize>>,
    /// Dart: the loaded files of each library, by its key.
    dart: bool,
    by_lib: HashMap<&'a str, Vec<usize>>,
}

impl<'a> Homes<'a> {
    pub(super) fn new(
        files: &'a [(&'a FileFacts, &'a str)],
        ctx: &'a [FileCtx],
        cxx: bool,
        go: bool,
        dart: bool,
    ) -> Self {
        let mut decl = HashSet::new();
        let mut at: HashMap<&str, HashSet<usize>> = HashMap::new();
        for (fi, (f, src)) in files.iter().enumerate() {
            for t in &f.types {
                // `impl Render for Account` in another file declares no `Account` of its own,
                // nor does one a diff removed (impact puts it back with no source: a type
                // without fields, known only by the traits it implements).
                let head = src.get(t.span.start_byte..).unwrap_or("");
                let impl_back = readded(t) && t.fields.is_empty() && !t.supertypes.is_empty();
                if head.starts_with("impl") || head.starts_with("unsafe impl") || impl_back {
                    continue;
                }
                decl.insert((fi, t.name.as_str()));
                at.entry(t.name.as_str()).or_default().insert(fi);
            }
        }
        let mut twins: HashSet<&str> = at
            .iter()
            .filter(|(_, v)| v.len() > 1)
            .map(|(n, _)| *n)
            .collect();
        // C++: a type's home is its namespace, not its file (a header declares a class that
        // sources define; one header may declare two namespaces' same-named classes).
        // NsOf(n, k) <- Flag(5), TypeDef(fi, n), NamespaceAt(fi, start, k).
        // Twin(n) <- Flag(5), NsOf(n, k), NsOf(n, k2), (k != k2).
        let mut scopes = Vec::new();
        let mut ns_of: HashMap<&str, Vec<String>> = HashMap::new();
        let mut ns_decl: HashMap<&str, Vec<(usize, String)>> = HashMap::new();
        if cxx {
            scopes = files.iter().map(|(_, src)| cxx_scopes(src)).collect();
            for (fi, (f, _)) in files.iter().enumerate() {
                for t in &f.types {
                    let k = ns_in(scopes.get(fi), t.span.start_byte);
                    let ks = ns_of.entry(t.name.as_str()).or_default();
                    if !ks.contains(&k) {
                        ks.push(k.clone());
                    }
                    ns_decl.entry(t.name.as_str()).or_default().push((fi, k));
                }
            }
            twins = (ns_of.iter())
                .filter(|(_, v)| v.len() > 1)
                .map(|(n, _)| *n)
                .collect();
        }
        // CxxAlias(n, o, fi, k, l) <- Flag(5), AliasDecl(fi, n, o, at, l), TypeDef(_, o),
        //     NamespaceAt(fi, at, k).
        // One in a block or a class body (`l`: the bytes it is meant in) is meant there only; a
        // member is named through its class too (`Outer::T`): `k` is the class's path then.
        // CxxAlias(n, o, fi, k.c, (b, e)) <- ..., AliasDecl(fi, n, o, at, (b, e)), (b < at),
        //     TypeAround(fi, b, c), NamespaceAt(fi, at, k).
        let mut aliases: Aliases = HashMap::new();
        for (fi, (f, _)) in files.iter().enumerate().filter(|_| cxx) {
            for (n, o, pos, local) in &f.generics.aliases {
                if !at.contains_key(o.as_str()) {
                    continue;
                }
                let k = ns_in(scopes.get(fi), *pos);
                let k = match local {
                    None => k,
                    Some((b, _)) if b < pos => (f.types.iter())
                        .filter(|t| t.span.start_byte < *b && *b < t.span.end_byte)
                        .max_by_key(|t| t.span.start_byte)
                        .map_or_else(String::new, |t| match k == GLOBAL {
                            true => t.name.clone(),
                            false => format!("{k}.{}", t.name),
                        }),
                    Some(_) => String::new(),
                };
                (aliases.entry(n.as_str()).or_default()).push((o.as_str(), fi, k, *local));
            }
        }
        // `#include "x/y.h"`: the loaded files whose path ends so.
        let mut by_name: HashMap<&OsStr, Vec<usize>> = HashMap::new();
        for (i, (f, _)) in files.iter().enumerate() {
            if let Some(n) = f.path.file_name() {
                by_name.entry(n).or_default().push(i);
            }
        }
        let includes = (scopes.iter())
            .map(|sc| {
                (sc.includes.iter())
                    .flat_map(|inc| {
                        let inc = Path::new(inc);
                        let named = inc.file_name().and_then(|n| by_name.get(n));
                        let hits = named.into_iter().flatten().copied();
                        hits.filter(move |&j| files.get(j).is_some_and(|f| f.0.path.ends_with(inc)))
                    })
                    .collect()
            })
            .collect();
        let mut by_dir: HashMap<&Path, Vec<usize>> = HashMap::new();
        for (i, (f, _)) in files.iter().enumerate().filter(|_| go) {
            if let Some(d) = f.path.parent() {
                by_dir.entry(d).or_default().push(i);
            }
        }
        // Go: same-named types are twins when two packages (directories) declare them; build
        // variants of one file (`a_linux.go`, `a_windows.go`) declare one type.
        // Twin(n) <- Flag(go), DeclIn(fi, n), DeclIn(fj, n), (dir(fi) != dir(fj)).
        if go {
            let dir = |fi: &usize| files.get(*fi).and_then(|f| f.0.path.parent());
            twins.retain(|n| {
                let ds: HashSet<_> = at.get(n).into_iter().flatten().map(dir).collect();
                ds.len() > 1
            });
        }
        let mut by_lib: HashMap<&str, Vec<usize>> = HashMap::new();
        for (i, c) in ctx.iter().enumerate().filter(|_| dart) {
            by_lib.entry(c.lib.as_str()).or_default().push(i);
        }
        let repo = at.keys().copied().collect();
        let by_path = (files.iter().enumerate())
            .map(|(i, (f, _))| (f.path.as_path(), i))
            .collect();
        let mut by_stem: HashMap<&OsStr, Vec<usize>> = HashMap::new();
        for (i, (f, _)) in files.iter().enumerate() {
            let stem = f.path.file_stem();
            let dir = (stem == Some(OsStr::new("mod")))
                .then(|| f.path.parent().and_then(Path::file_name))
                .flatten();
            for k in [stem, dir].into_iter().flatten() {
                by_stem.entry(k).or_default().push(i);
            }
        }
        let imports = (files.iter())
            .map(|(f, _)| {
                let mut by: HashMap<&str, Vec<&Import>> = HashMap::new();
                for im in &f.imports {
                    by.entry(im.local_name.as_str()).or_default().push(im);
                }
                by
            })
            .collect();
        Self {
            files,
            ctx,
            imports,
            decl,
            twins,
            repo,
            by_path,
            by_stem,
            pinned: RefCell::default(),
            pinned_paths: RefCell::default(),
            meant: RefCell::default(),
            cxx,
            scopes,
            includes,
            ns_of,
            ns_decl,
            aliases,
            go,
            by_dir,
            dart,
            by_lib,
        }
    }

    /// Dart: what the type name `tok` (`T` or `p.T`) written in `fi` becomes. A name is the
    /// declaration of a library the file sees with its prefix, as the combinators let it
    /// through; a repository type's name no seen library declares is another library's.
    /// Pin(fi, n, n@fk) <- Flag(dart), (Twin(n) or Wrapper(n)), Sees(fi, q, l), Admits(l, n),
    ///     LibFile(l, fk), DeclIn(fk, n), (exactly one fk).
    /// Pin(fi, n, n@_any) <- Flag(dart), DeclIn(_, n), Sees(fi, q, l), ..., (two or more fk).
    /// Pin(fi, n, n@_any) <- Flag(dart), DeclIn(_, n), !Seen(fi, q, n), Sees(fi, q, l), Undecided(l).
    /// Pin(fi, n, n@_lib) <- Flag(dart), DeclIn(_, n), !Seen(fi, q, n), !(Sees(fi, q, l), Undecided(l)).
    /// Pin(fi, q.n, n@_lib) <- Flag(dart), !DeclIn(_, n), Sees(fi, q, _), !(Sees(fi, q, l), InRepo(l)).
    fn pin_dart(&self, fi: usize, tok: &str) -> Option<String> {
        let (q, n) = tok.rsplit_once('.').unwrap_or(("", tok));
        let seen: Vec<&DartLib> = (self.ctx.get(fi)?.dart.iter())
            .filter(|l| l.prefix == q)
            .collect();
        // `Color.red`: no prefix `Color`, a type's member.
        if seen.is_empty() && !q.is_empty() {
            return None;
        }
        if !self.repo.contains(n) {
            let outside = !q.is_empty() && seen.iter().all(|l| l.file.is_none());
            return outside.then(|| format!("{n}@{LIB}"));
        }
        let libs: Vec<&&DartLib> = seen.iter().filter(|l| l.admits(n)).collect();
        let mut decl: Vec<usize> = (libs.iter())
            .filter_map(|l| l.key())
            .flat_map(|k| self.by_lib.get(k).into_iter().flatten())
            .copied()
            .filter(|&fk| self.decl.contains(&(fk, n)))
            .collect();
        decl.sort_unstable();
        decl.dedup();
        let undecided =
            (libs.iter()).any(|l| l.file.as_deref().is_some_and(|p| p.as_os_str().is_empty()));
        match decl.as_slice() {
            [fk] if self.twins.contains(n) || WRAPPERS.contains(&n) => Some(format!("{n}@{fk}")),
            [_] => None,
            [] if !undecided => Some(format!("{n}@{LIB}")),
            _ => Some(format!("{n}@{ANY}")),
        }
    }

    /// Go: what the type name `tok` (`T` or `pkg.T`) written in `fi` becomes. A bare name is
    /// its own package's (or a dot import's), a qualified one the imported package's; neither
    /// is a loaded declaration of another package, so a name no loaded file of its package
    /// declares is pinned outside (`io.Reader` for a repository `Reader`).
    /// Pin(fi, n, n@fk) <- Flag(go), (Twin(n) or Wrapper(n)), PkgOf(fi, q, d), DeclIn(fk, n),
    ///     (dir(fk) == d).
    /// Pin(fi, n, n@_lib) <- Flag(go), DeclIn(_, n), PkgOf(fi, q, d), !DeclIn(fk, n), (dir(fk) == d).
    /// Pin(fi, n, n@_lib) <- Flag(go), Import(fi, q, p), OutsideModule(p).
    /// Pin(fi, n, n@_any) <- Flag(go), DeclIn(_, n), Import(fi, q, p), Undecided(p).
    /// Pin(fi, n, n@_any) <- Flag(go), DeclIn(_, n), Written(fi, q.n), !PkgOf(fi, q, _).
    /// `PkgOf(fi, q, d)`: `q.n` names package directory `d` (an import), a bare `n` its own
    /// directory or a dot import's.
    fn pin_go(&self, fi: usize, tok: &str) -> Option<String> {
        let (q, n) = match tok.rsplit_once('.') {
            Some((q, n)) => (Some(q), n),
            None => (None, tok),
        };
        let f = self.files.get(fi)?.0;
        let pkgs = self.ctx.get(fi).map_or(&[][..], |c| c.pkgs.as_slice());
        // `bytes.Buffer`: a type of an outside package, whatever the repository declares.
        let outside = |q: &str| {
            let mut ds = pkgs.iter().filter(|(x, _)| x == q).map(|(_, d)| d);
            ds.clone().next().is_some() && ds.all(Option::is_none)
        };
        if !self.repo.contains(n) {
            return q.filter(|q| outside(q)).map(|_| format!("{n}@{LIB}"));
        }
        let named = |l: &str| -> Vec<Option<&Path>> {
            (pkgs.iter().filter(|(x, _)| x == l))
                .map(|(_, d)| d.as_deref())
                .collect()
        };
        let dirs: Vec<Option<&Path>> = match q {
            Some(q) => named(q),
            None => std::iter::once(f.path.parent()).chain(named(".")).collect(),
        };
        // `x.T` with no import `x`: an import named otherwise than the facts tell, of any
        // package.
        if dirs.is_empty() {
            return Some(format!("{n}@{ANY}"));
        }
        // An undecided import (no go.mod tells its directory) may be any package, one outside
        // the repository too.
        if dirs.iter().flatten().any(|d| d.as_os_str().is_empty()) {
            return Some(format!("{n}@{ANY}"));
        }
        let decl = (dirs.iter().flatten())
            .flat_map(|d| self.by_dir.get(d).into_iter().flatten())
            .find(|&&fk| self.decl.contains(&(fk, n)));
        // A generic type named like a wrapper the type functions see through (`Box[T]`,
        // `Result[T]`) is pinned too: Go has no such wrappers.
        match decl {
            Some(fk) if self.twins.contains(n) || WRAPPERS.contains(&n) => {
                Some(format!("{n}@{fk}"))
            }
            Some(_) => None,
            None => Some(format!("{n}@{LIB}")),
        }
    }

    /// C++: the twin a type name `tok` (maybe qualified) written at byte `at` of `fi` means,
    /// pinned `Name@ns` (`Name@_any` when nothing decides); `None` for a name of no twins.
    /// Pin(fi, n, n@k) <- Flag(5), Twin(n), Written(fi, q::n, at), LookupNs(fi, q, at, n, k).
    /// Pin(fi, n, n@k) <- Flag(5), Twin(n), Written(fi, n, at), Decide(fi, n, at, k).
    /// Pin(fi, n, n@_any) <- Flag(5), Twin(n), Written(fi, n, at), !Decide(fi, n, at, _).
    fn pin_cxx(&self, fi: usize, tok: &str, at: usize) -> Option<String> {
        let (qual, n) = match tok.rsplit_once("::") {
            Some((q, n)) => (Some(q), n),
            None => (None, tok),
        };
        let cands = self.ns_of.get(n).filter(|_| self.twins.contains(n))?;
        let k = match qual {
            Some(q) => self.lookup_ns(fi, q, at, n, cands, true),
            None => self.decide_cxx(fi, n, at, cands),
        };
        Some(format!("{n}@{}", k.as_deref().unwrap_or(ANY)))
    }

    /// Which namespace of `cands` the namespace name `q` written at byte `at` of `fi` names for
    /// the type `n`, as C++ looks up its first component: from the enclosing namespace outward to
    /// the global one (only that behind a leading `::`), the first declaring `n` in a file `fi`
    /// sees; else (`fuzzy`) the hand-written match.
    /// A namespace alias written before `at` stands for its namespace, looked up where it is.
    /// LookupNs(fi, a.r, at, n, k) <- NsAlias(fi, b, a, w), (b < at), LookupNs(fi, w.r, b, n, k).
    /// LookupNs(fi, ::q, at, n, q) <- NsOf(n, q).
    /// LookupNs(fi, q, at, n, e.q) <- Enclosing(fi, at, e), NsOf(n, e.q), SeenIn(fi, n, e.q),
    ///     !(Enclosing(fi, at, e2), (len(e2) > len(e)), NsOf(n, e2.q), SeenIn(fi, n, e2.q)).
    /// LookupNs(fi, q, at, n, k) <- Fuzzy, !(Enclosing(fi, at, e), NsOf(n, e.q), SeenIn(..)),
    ///     (!q.starts_with("::")), MatchNs(q, k).
    fn lookup_ns(
        &self,
        fi: usize,
        q: &str,
        at: usize,
        n: &str,
        cands: &[String],
        fuzzy: bool,
    ) -> Option<String> {
        let q = q.replace("::", ".");
        let (head, rest) = q.split_once('.').unwrap_or((&q, ""));
        // shortcut: a namespace alias counts to the file's end, not its block's; scope it if a
        // block-local alias shadowing a namespace name ever shows up.
        let alias = (self.scopes.get(fi).into_iter().flat_map(|s| &s.ns_aliases))
            .rfind(|(b, a, _)| *b < at && a == head && !head.is_empty());
        if let Some((b, _, w)) = alias {
            let w = if rest.is_empty() {
                w.clone()
            } else {
                format!("{w}.{rest}")
            };
            return self.lookup_ns(fi, &w, *b, n, cands, fuzzy);
        }
        if let Some(g) = q.strip_prefix('.') {
            return cands.iter().find(|k| *k == g).cloned();
        }
        let mut e = Some(ns_in(self.scopes.get(fi), at));
        while let Some(x) = e {
            let k = match x == GLOBAL {
                true => q.clone(),
                false => format!("{x}.{q}"),
            };
            if cands.contains(&k) && self.seen_in(fi, n, &k) {
                return Some(k);
            }
            e = match x.rsplit_once('.') {
                Some((outer, _)) => Some(outer.to_string()),
                None => (x != GLOBAL).then(|| GLOBAL.to_string()),
            };
        }
        fuzzy.then(|| match_ns(&q, cands)).flatten()
    }

    /// SeenIn(fi, n, k) <- TypeDef(fj, n), NamespaceAt(fj, _, k), Sees(fi, fj).
    /// A file that sees no declaration of `n` sees any: it includes it in a way the scanner
    /// does not follow (`#include <..>`, another include root).
    /// SeenIn(fi, n, k) <- NsOf(n, k), !(TypeDef(fj, n), Sees(fi, fj)).
    fn seen_in(&self, fi: usize, n: &str, k: &str) -> bool {
        let ds = self.ns_decl.get(n).map_or(&[][..], Vec::as_slice);
        let seen: Vec<&str> = (ds.iter())
            .filter(|(fj, _)| self.sees(fi, *fj))
            .map(|(_, x)| x.as_str())
            .collect();
        seen.is_empty() || seen.contains(&k)
    }

    /// Which namespace of `cands` the bare name `n` written at byte `at` of `fi` means, as the
    /// hand-written resolver decides it (`twins.rs` `decide_home`), in the order of C++ lookup:
    /// Decide(fi, n, at, k) <- TypeAround(fi, n, at, t), NsOf(t, k).
    /// Here(fi, n, at, x, x) <- Enclosing(fi, at, x), (x != global), NsOf(n, x), SeenIn(fi, n, x).
    /// Here(fi, n, at, x, k) <- Enclosing(fi, at, x), (x != global), UsingNamespace(fi, w, b, at),
    ///     LookupNs(fi, w, b, n, k), (x == CommonNs(NamespaceAt(fi, b), k)).
    /// Decide(fi, n, at, k) <- !TypeAround(..), Here(fi, n, at, x, k), !(Here(fi, n, at, x, k2),
    ///     k2 != k), !(Here(fi, n, at, x2, _), x2 inside x).
    /// Decide(fi, n, at, k) <- !TypeAround(..), !Enclosed(..), OwnTypes(fi, n) = {k}.
    /// Decide(fi, n, at, k) <- !OwnType(fi, n), !Enclosed(..), Import(fi, n, _, q::n), MatchNs(q, k).
    /// Decide(fi, n, at, global) <- !OwnType(fi, n), !Enclosed(..), !Imported(fi, n), NsOf(n, global).
    /// Decide(fi, n, at, k) <- ..., UsingNamespace(fi, w, b, at), LookupNs(fi, w, b, n, k),
    ///     (exactly one).
    fn decide_cxx(&self, fi: usize, n: &str, at: usize, cands: &[String]) -> Option<String> {
        let (f, _) = self.files.get(fi)?;
        let lines = self.scopes.get(fi);
        let own: Vec<&TypeDef> = f.types.iter().filter(|t| t.name == n).collect();
        let around = (own.iter())
            .filter(|t| t.span.start_byte <= at && at < t.span.end_byte)
            .max_by_key(|t| t.span.start_byte);
        if let Some(t) = around {
            return Some(ns_in(lines, t.span.start_byte));
        }
        // The enclosing namespace and those around it hide the file's own type of another
        // namespace and a `using ns::T` at the top level (g++'s lookup), which in turn win over
        // the global namespace; a namespace's declaration only in a file this one does not see
        // hides nothing. A `using namespace w;` brings `w`'s names into the innermost namespace
        // around both the directive and `w`.
        let via: Vec<(String, String)> = (self.opened(fi, at))
            .filter_map(|(b, w)| {
                let k = self.lookup_ns(fi, w, b, n, cands, false)?;
                Some((common_ns(&ns_in(lines, b), &k), k))
            })
            .collect();
        let here = ns_in(lines, at);
        let mut ns = Some(here.as_str()).filter(|x| *x != GLOBAL);
        while let Some(x) = ns {
            let mut hits: Vec<&str> = (via.iter())
                .filter(|(l, _)| l == x)
                .map(|(_, k)| k.as_str())
                .collect();
            if cands.iter().any(|k| k == x) && self.seen_in(fi, n, x) {
                hits.push(x);
            }
            hits.sort_unstable();
            hits.dedup();
            match hits.as_slice() {
                [] => {}
                [k] => return Some(k.to_string()),
                _ => return None,
            }
            ns = x.rsplit_once('.').map(|(outer, _)| outer);
        }
        let mut ks: Vec<String> = own
            .iter()
            .map(|t| ns_in(lines, t.span.start_byte))
            .collect();
        ks.sort_unstable();
        ks.dedup();
        if let [k] = ks.as_slice() {
            return Some(k.clone());
        }
        if own.is_empty()
            && let Some(im) = f.imports.iter().find(|i| i.local_name == n)
        {
            return (im.module_path.rsplit_once("::")).and_then(|(q, _)| match_ns(q, cands));
        }
        if cands.iter().any(|k| k == GLOBAL) {
            return Some(GLOBAL.to_string());
        }
        let mut opened: Vec<String> = (self.opened(fi, at))
            .filter_map(|(b, w)| self.lookup_ns(fi, w, b, n, cands, true))
            .collect();
        opened.sort_unstable();
        opened.dedup();
        match opened.as_slice() {
            [k] => Some(k.clone()),
            _ => None,
        }
    }

    /// UsingNamespace(fi, w, b, at): the `using namespace w;` written at byte `b` of `fi`, in
    /// scope at byte `at`.
    fn opened(&self, fi: usize, at: usize) -> impl Iterator<Item = (usize, &str)> {
        let us = self.scopes.get(fi).map_or(&[][..], |s| s.usings.as_slice());
        (us.iter())
            .filter(move |(b, _, e)| *b < at && at < *e)
            .map(|(b, w, _)| (*b, w.as_str()))
    }

    /// C++: what an alias name `tok` (maybe qualified) written at byte `at` of `fi` means, its
    /// chain followed; `None` where no alias of the name is meant. An alias is in scope in its
    /// namespace, through a `using namespace` or a qualifier naming it; one that shares its
    /// name with a declared type is meant only there and in the files that include its header.
    /// A block's alias is meant from it to the block's end, a class member's in the class body,
    /// the innermost before any other; then one of the deepest enclosing namespace.
    /// InScope(fi, at, k) <- (k == global) or Enclosing(fi, at, k) or UsingNamespace(fi, k, at).
    /// Visible(fi, n, at, o, r) <- CxxAlias(n, o, fi, _, (b, e)), (b < at < e), (r = (1, b)).
    /// Visible(fi, n, at, o, (0, 0)) <- CxxAlias(n, o, fa, c, (_, _)), Written(fi, q::n, at),
    ///     MatchNs(q, c), Sees(fi, fa).
    /// Visible(fi, n, at, o, r) <- CxxAlias(n, o, fa, k, none), InScope(fi, at, k),
    ///     (!TypeDef(_, n) or Sees(fi, fa)),
    ///     (r = (0, len(k) + 1) if Enclosing(fi, at, k) else (0, 0)).
    /// AliasAt(fi, n, at, o) <- Visible(fi, n, at, o, r), !(Visible(fi, n, at, _, r2), r2 > r),
    ///     !(Visible(fi, n, at, o2, r), o2 != o).
    /// AliasAt(fi, n, at, o) <- !Local(..), !TypeDef(_, n), CxxAlias(n, o, _, _, none),
    ///     !(CxxAlias(n, o2, _, _, none), o2 != o).
    /// Pin(fi, n, o) <- Flag(5), AliasAt(fi, n, at, o), !Twin(o).   (chains followed)
    fn alias_cxx(&self, fi: usize, tok: &str, at: usize) -> Option<String> {
        let (qual, mut n) = match tok.rsplit_once("::") {
            Some((q, n)) => (Some(q), n),
            None => (None, tok),
        };
        let around: Vec<&str> = (self.scopes.get(fi).into_iter())
            .flat_map(|s| &s.blocks)
            .filter(|(b, e, _)| *b < at && at < *e)
            .map(|(_, _, k)| k.as_str())
            .collect();
        let mut o = None;
        for _ in 0..8 {
            let Some(all) = self.aliases.get(n) else {
                break;
            };
            let in_scope = |k: &String| match qual.filter(|_| o.is_none()) {
                Some("") => k == GLOBAL,
                Some(q) => match_ns(q, std::slice::from_ref(k)).is_some(),
                None => {
                    k == GLOBAL
                        || around.contains(&k.as_str())
                        || self
                            .opened(fi, at)
                            .any(|(_, w)| match_ns(w, std::slice::from_ref(k)).is_some())
                }
            };
            let declared = self.repo.contains(n);
            let unqualified = qual.filter(|_| o.is_none()).is_none();
            // The innermost scope that has the name hides the others: a block or a class body
            // (the one starting last), then the deepest enclosing namespace (a longer path),
            // then the rest.
            let ranked: Vec<((u8, usize), &str)> = (all.iter())
                .filter_map(|(t, fa, k, l)| match l {
                    Some((b, e)) if unqualified => {
                        (*fa == fi && *b < at && at < *e).then_some(((1, *b), *t))
                    }
                    Some(_) if !k.is_empty() && in_scope(k) && self.sees(fi, *fa) => {
                        Some(((0, 0), *t))
                    }
                    Some(_) => None,
                    None if in_scope(k) && (!declared || self.sees(fi, *fa)) => {
                        let inner = unqualified && around.contains(&k.as_str());
                        Some(((0, if inner { k.len() + 1 } else { 0 }), *t))
                    }
                    None => None,
                })
                .collect();
            let top = ranked.iter().map(|r| r.0).max();
            let meant: Vec<&str> = (ranked.iter())
                .filter(|r| Some(r.0) == top)
                .map(|r| r.1)
                .collect();
            let meant = match meant.is_empty() && !declared {
                true => (all.iter().filter(|(.., l)| l.is_none()))
                    .map(|(t, ..)| *t)
                    .collect(),
                false => meant,
            };
            match meant.split_first() {
                Some((&t, rest)) if rest.iter().all(|&r| r == t) && t != n => {
                    o = Some(t);
                    n = t;
                }
                _ => break,
            }
        }
        o.filter(|o| !self.twins.contains(o)).map(str::to_string)
    }

    /// Sees(fi, fa): `fi` is `fa` or includes it, maybe through other headers.
    fn sees(&self, fi: usize, fa: usize) -> bool {
        let (mut seen, mut todo) = (HashSet::from([fi]), vec![fi]);
        while let Some(x) = todo.pop() {
            if x == fa {
                return true;
            }
            let next = self.includes.get(x).into_iter().flatten();
            todo.extend(next.filter(|&&j| seen.insert(j)));
        }
        false
    }

    fn loaded(&self, p: &Path) -> Option<usize> {
        self.by_path.get(p).copied()
    }

    /// The directory a file's child modules live in.
    fn mod_dir(&self, fi: usize) -> Option<PathBuf> {
        let p = &self.files.get(fi)?.0.path;
        let stem = p.file_stem()?.to_str()?;
        Some(match stem {
            "mod" | "lib" | "main" => p.parent()?.to_path_buf(),
            _ => p.parent()?.join(stem),
        })
    }

    /// `RepoModule(fi, n)`: `n`, a path's first segment in `fi`, names a module of the
    /// repository: `crate`, `self`, `super`, a loaded child or crate-root module file, or an
    /// import of a loaded one (`use app::util`). Not an outside crate's (`pcre2::escape`).
    fn names_module(&self, fi: usize, n: &str) -> bool {
        if matches!(n, "crate" | "self" | "super") {
            return true;
        }
        let file = |d: Option<PathBuf>| {
            d.is_some_and(|d| {
                let m = d.join(n);
                [m.with_extension("rs"), m.join("mod.rs")]
                    .iter()
                    .any(|p| self.loaded(p).is_some())
            })
        };
        let imported = |(f, _): &(&FileFacts, &str)| {
            (f.imports.iter().filter(|i| i.local_name == n)).any(|i| {
                let segs: Vec<&str> = i.module_path.split("::").collect();
                !self.module_files(fi, &segs).is_empty()
            })
        };
        file(self.mod_dir(fi))
            || file(self.crate_dir(fi))
            || self.files.get(fi).is_some_and(imported)
    }

    /// The crate root's directory: the nearest with a loaded `lib.rs`/`main.rs`, or named `src`;
    /// a file in neither (an integration test) is its own crate root.
    fn crate_dir(&self, fi: usize) -> Option<PathBuf> {
        let p = &self.files.get(fi)?.0.path;
        p.ancestors()
            .skip(1)
            .find(|a| {
                self.loaded(&a.join("lib.rs")).is_some()
                    || self.loaded(&a.join("main.rs")).is_some()
                    || a.file_name().is_some_and(|n| n == "src")
            })
            .or_else(|| p.parent())
            .map(Path::to_path_buf)
    }

    /// The loaded files of module path `segs` written in file `fi`.
    fn module_files(&self, fi: usize, segs: &[&str]) -> Vec<usize> {
        // shortcut: a crate-root re-export (`pub extern crate grep_searcher as searcher;`) is
        // not followed, so `grep::searcher::T` stays probable; follow it when the loader also
        // loads the crate roots a path names.
        let at = |dir: &Path, rest: &[&str]| -> Vec<usize> {
            let mut d = dir.to_path_buf();
            for s in rest {
                d.push(s);
            }
            let cands = match rest.is_empty() {
                true => vec![d.join("mod.rs"), d.join("lib.rs"), d.join("main.rs")],
                false => vec![d.with_extension("rs"), d.join("mod.rs")],
            };
            cands.iter().filter_map(|c| self.loaded(c)).collect()
        };
        match segs.first().copied() {
            Some("crate") => self
                .crate_dir(fi)
                .map_or_else(Vec::new, |d| at(&d, &segs[1..])),
            Some("self") if segs.len() == 1 => vec![fi],
            Some("self") => self
                .mod_dir(fi)
                .map_or_else(Vec::new, |d| at(&d, &segs[1..])),
            Some("super") => {
                let ups = segs.iter().take_while(|s| **s == "super").count();
                let mut d = self.mod_dir(fi);
                for _ in 0..ups {
                    d = d.and_then(|d| d.parent().map(Path::to_path_buf));
                }
                d.map_or_else(Vec::new, |d| at(&d, &segs[ups..]))
            }
            Some(first) => {
                // A child of the file's own module (2018 paths), one of the crate root's (2015).
                for d in [self.mod_dir(fi), self.crate_dir(fi)].into_iter().flatten() {
                    let own = at(&d, segs);
                    if !own.is_empty() {
                        return own;
                    }
                }
                // Another crate's, by its path's tail in a crate the first segment names; a
                // crate root the loader did not reach is no file, never another loaded one.
                let dashed = first.replace('_', "-");
                let of_crate = |i: usize| {
                    (self.ctx.get(i))
                        .is_some_and(|c| c.crates.iter().any(|n| *n == first || *n == dashed))
                };
                let tail: PathBuf = segs.iter().skip(1).collect();
                let key = match segs.len() {
                    1 => Some(OsStr::new("lib")),
                    _ => tail.file_name(),
                };
                let cands: Vec<usize> = match key {
                    Some(k) => self.by_stem.get(k).cloned().unwrap_or_default(),
                    None => (0..self.files.len()).collect(),
                };
                (cands.into_iter())
                    .filter(|&i| {
                        of_crate(i)
                            && self.files.get(i).is_some_and(|(f, _)| {
                                let p = &f.path;
                                match segs.len() {
                                    1 => p.ends_with("lib.rs"),
                                    _ => {
                                        p.with_extension("").ends_with(&tail)
                                            || p.ends_with(tail.join("mod.rs"))
                                    }
                                }
                            })
                    })
                    .collect()
            }
            None => Vec::new(),
        }
    }

    /// `Means(fi, n, o, fk)`: the declarations (name, file) the name `n` written in `fi` means.
    fn means(&self, fi: usize, n: &'a str) -> Vec<(&'a str, usize)> {
        let start = (fi, n);
        if let Some(hit) = (self.meant.try_borrow().ok()).and_then(|m| m.get(&start).cloned()) {
            return hit;
        }
        // Memoised per (file, name) for the run, and the pairs of one cycle of re-exports
        // (modules globbing each other) mean the same: each strongly connected component is
        // resolved once (Tarjan's algorithm, iterative), so the walk is linear in the imports
        // it follows where a walk from every start was cubic.
        let done = |x: &(usize, &'a str)| self.meant.try_borrow().is_ok_and(|m| m.contains_key(x));
        // Per pair on the walk: its visit index and lowest index reached, and where it leads.
        let mut low: HashMap<(usize, &'a str), (usize, usize)> = HashMap::from([(start, (0, 0))]);
        let mut next_of = HashMap::from([(start, self.means_next(fi, n))]);
        let mut stack = vec![start];
        let mut frames = vec![(start, 0)];
        while let Some(&(v, at)) = frames.last().filter(|_| !done(&start)) {
            if let Some(w) = next_of.get(&v).and_then(|ws| ws.get(at)).copied() {
                if let Some(top) = frames.last_mut() {
                    top.1 += 1;
                }
                if done(&w) {
                    continue;
                }
                match low.get(&w).copied() {
                    // Visited, not done: on the stack, in the component being built.
                    Some((k, _)) => {
                        if let Some(e) = low.get_mut(&v) {
                            e.1 = e.1.min(k);
                        }
                    }
                    None => {
                        low.insert(w, (low.len(), low.len()));
                        next_of.insert(w, self.means_next(w.0, w.1));
                        stack.push(w);
                        frames.push((w, 0));
                    }
                }
                continue;
            }
            frames.pop();
            let (k, l) = low.get(&v).copied().unwrap_or_default();
            if let Some(e) = frames.last().and_then(|(p, _)| low.get_mut(p)) {
                e.1 = e.1.min(l);
            }
            if l != k {
                continue;
            }
            // `v` roots a component: its declarations and what its pairs lead to outside it.
            let pos = stack.iter().rposition(|x| *x == v).unwrap_or(0);
            let comp = stack.split_off(pos);
            let mut out = Vec::new();
            if let Ok(m) = self.meant.try_borrow() {
                for x in &comp {
                    if self.decl.contains(x) {
                        out.push((x.1, x.0));
                    }
                    let ws = next_of.get(x).into_iter().flatten();
                    out.extend(ws.filter_map(|w| m.get(w)).flatten());
                }
            }
            out.sort_unstable();
            out.dedup();
            if let Ok(mut m) = self.meant.try_borrow_mut() {
                m.extend(comp.into_iter().map(|x| (x, out.clone())));
            }
        }
        (self.meant.try_borrow().ok())
            .and_then(|m| m.get(&start).cloned())
            .unwrap_or_default()
    }

    /// The pairs (file, name) the name `n` written in `fi` leads to: an import's target in its
    /// module's files or, not imported, the name in each module the file globs; none from a
    /// declaration.
    fn means_next(&self, fi: usize, n: &'a str) -> Vec<(usize, &'a str)> {
        let mut next = Vec::new();
        if self.files.get(fi).is_none() || self.decl.contains(&(fi, n)) {
            return next;
        }
        let mut imported = false;
        for im in self.imports_of(fi, n) {
            imported = true;
            let o = im.original_name.as_str();
            let segs: Vec<&str> = im.module_path.split("::").collect();
            match segs.split_last() {
                Some((_, m)) if !m.is_empty() => {
                    let to = self.module_files(fi, m).into_iter();
                    next.extend(to.filter(|&fj| fj != fi || o != n).map(|fj| (fj, o)));
                }
                _ if o != n => next.push((fi, o)),
                _ => {}
            }
        }
        if !imported {
            for im in self.imports_of(fi, "*") {
                let segs: Vec<&str> = im.module_path.split("::").collect();
                let to = self.module_files(fi, &segs).into_iter();
                next.extend(to.filter(|&j| j != fi).map(|fj| (fj, n)));
            }
        }
        next
    }

    /// The imports of `fi` naming `n`, in order.
    fn imports_of(&self, fi: usize, n: &str) -> &[&'a Import] {
        (self.imports.get(fi).and_then(|m| m.get(n))).map_or(&[], Vec::as_slice)
    }

    /// `Pin(fi, n, p)`: what the type name `n` written in `fi` becomes, when it changes.
    fn pin(&self, fi: usize, n: &str) -> Option<String> {
        memo(&self.pinned, fi, n, || self.pin_once(fi, n))
    }

    fn pin_once(&self, fi: usize, n: &str) -> Option<String> {
        let im = self.imports_of(fi, n).first().copied();
        if !self.twins.contains(n) && im.is_none() {
            return None;
        }
        let key = (self.repo.get(n).copied()).or(im.map(|i| i.local_name.as_str()))?;
        let ms = self.means(fi, key);
        let orig = ms
            .first()
            .map(|m| m.0)
            .or(im.map(|i| i.original_name.as_str()))?;
        let ext = self.ctx.get(fi).is_some_and(|c| c.external.contains(n));
        if ext && !self.decl.contains(&(fi, n)) && self.repo.contains(orig) {
            return Some(format!("{orig}@{LIB}"));
        }
        if self.twins.contains(orig) {
            return Some(match ms.as_slice() {
                [(_, fk)] => format!("{orig}@{fk}"),
                _ => format!("{orig}@{ANY}"),
            });
        }
        (orig != n).then(|| orig.to_string())
    }

    /// A qualified name (`crate::a::Error`, `io::Error`): its module's declaration, another
    /// crate's (`std::`, an import from another crate), or an undecided twin.
    fn pin_path(&self, fi: usize, path: &str) -> Option<String> {
        memo(&self.pinned_paths, fi, path, || {
            self.pin_path_once(fi, path)
        })
    }

    fn pin_path_once(&self, fi: usize, path: &str) -> Option<String> {
        let segs: Vec<&str> = path.split("::").collect();
        let (n, m) = segs.split_last()?;
        if !self.repo.contains(n) || m.is_empty() {
            return None;
        }
        let first = *m.first()?;
        let ext = matches!(first, "std" | "core" | "alloc")
            || self.ctx.get(fi).is_some_and(|c| c.external.contains(first));
        if ext {
            return Some(format!("{n}@{LIB}"));
        }
        // `a::Error` with `use crate::a;`: the module the import names.
        let mut full: Vec<&str> = Vec::new();
        if let Some(im) = self.imports_of(fi, first).first() {
            full.extend(im.module_path.split("::"));
            full.extend(m.iter().skip(1));
        } else {
            full.extend(m);
        }
        let n = self.repo.get(*n).copied()?;
        let mut ms: Vec<(&str, usize)> = (self.module_files(fi, &full).into_iter())
            .flat_map(|fj| self.means(fj, n))
            .collect();
        ms.dedup();
        if !self.twins.contains(n) {
            return None;
        }
        Some(match ms.as_slice() {
            [(o, fk)] => format!("{o}@{fk}"),
            _ => format!("{n}@{ANY}"),
        })
    }

    /// `Elsewhere(fi)`: files whose receiver-less calls of `m` mean their own function, not
    /// the one in file `home`.
    /// Elsewhere(fi) <- Home(h), (fi != h), FnIn(fi, m).
    /// Elsewhere(fi) <- Home(h), (fi != h), Import(fi, m, _, p), ModuleFile(fi, p, _),
    ///     !ModuleFile(fi, p, h).
    fn elsewhere(&self, home: usize, m: &str) -> HashSet<usize> {
        if self.go {
            return self.go_elsewhere(&[home]);
        }
        // Dart: a bare call names the function its library declares, else an unprefixed
        // import's, as the combinators let it through.
        // Elsewhere(fi) <- Flag(dart), Home(h), (lib(fi) != lib(h)), FnIn(lib(fi), m).
        // Elsewhere(fi) <- Flag(dart), Home(h), (lib(fi) != lib(h)), !(Sees(fi, lib(h)), Admits(m)).
        if self.dart {
            let lib = |i: usize| self.ctx.get(i).map(|c| c.lib.as_str());
            let hl = lib(home);
            let declares = |l: Option<&str>| {
                (l.and_then(|l| self.by_lib.get(l)).into_iter().flatten()).any(|&j| {
                    (self.files.get(j)).is_some_and(|f| {
                        (f.0.symbols.iter()).any(|s| s.name == m && s.owner_type.is_none())
                    })
                })
            };
            let sees = |i: usize| {
                (self.ctx.get(i).into_iter().flat_map(|c| &c.dart))
                    .any(|l| l.prefix.is_empty() && l.key() == hl && l.admits(m))
            };
            return (0..self.files.len())
                .filter(|&i| lib(i) != hl && (declares(lib(i)) || !sees(i)))
                .collect();
        }
        let own = |fi: usize, f: &FileFacts| {
            let free = |s: &crate::ir::SymbolDef| {
                s.name == m && s.owner_type.is_none() && s.kind == SymbolKind::Function
            };
            f.symbols.iter().any(free)
                || (f.imports.iter().filter(|im| im.local_name == m)).any(|im| {
                    let segs: Vec<&str> = im.module_path.split("::").collect();
                    let fs = (segs.split_last())
                        .map_or_else(Vec::new, |(_, p)| self.module_files(fi, p));
                    !fs.is_empty() && !fs.contains(&home)
                })
        };
        (self.files.iter().enumerate())
            .filter(|&(fi, (f, _))| fi != home && own(fi, f))
            .map(|(fi, _)| fi)
            .collect()
    }

    /// Go: a bare call names its own package's function, or a dot import's: files of no
    /// package of `homes` (an external test package `package svc_test` is another package of
    /// the directory, a `//go:build ignore` file its own) call none of theirs.
    /// Elsewhere(fi) <- Flag(go), Home(h), (pkg(fi) != pkg(h)), !PkgOf(fi, ".", dir(h)).
    fn go_elsewhere(&self, homes: &[usize]) -> HashSet<usize> {
        let pkg = |i: usize| self.files.get(i).map(|f| go_pkg(f.0, f.1));
        let hs: Vec<_> = (homes.iter())
            .map(|&h| (pkg(h), self.files.get(h).and_then(|f| f.0.path.parent())))
            .collect();
        (0..self.files.len())
            .filter(|&i| {
                let p = pkg(i);
                let dots = self.ctx.get(i).map_or(&[][..], |c| c.pkgs.as_slice());
                !(hs.iter()).any(|(hp, hd)| {
                    *hp == p || dots.iter().any(|(l, d)| l == "." && d.as_deref() == *hd)
                })
            })
            .collect()
    }

    /// Type text `t` written in `fi` with its names pinned; `None` when nothing changes.
    fn rewrite(&self, fi: usize, t: &str, pos: usize) -> Option<String> {
        let is_tok = |c: char| {
            c.is_alphanumeric() || c == '_' || c == ':' || (self.go || self.dart) && c == '.'
        };
        // Built only once a name changes: most texts pin nothing.
        let mut out: Option<String> = None;
        // `t[..copied]` is in `out`; `t[..at]` is scanned.
        let (mut copied, mut at) = (0, 0);
        while let Some(start) =
            (t.get(at..)).and_then(|r| r.find(|c: char| c.is_alphabetic() || c == '_'))
        {
            let start = at + start;
            let tail = &t[start..];
            let end = tail.find(|c: char| !is_tok(c)).unwrap_or(tail.len());
            let tok = tail[..end].trim_end_matches([':', '.']);
            let last = tok.rsplit("::").next().unwrap_or(tok);
            // C++ `::util::T`: the global namespace's.
            let full = match self.cxx && t[..start].ends_with("::") {
                true => t.get(start - 2..start + tok.len()).unwrap_or(tok),
                false => tok,
            };
            let new = match tok.contains("::") {
                _ if self.go => memo(&self.pinned, fi, tok, || self.pin_go(fi, tok)),
                _ if self.dart => memo(&self.pinned, fi, tok, || self.pin_dart(fi, tok)),
                _ if self.cxx && self.twins.contains(last) => self.pin_cxx(fi, full, pos),
                _ if self.cxx && self.aliases.contains_key(last) => self.alias_cxx(fi, full, pos),
                true => self.pin_path(fi, tok),
                false => self.pin(fi, tok),
            };
            at = start + tok.len();
            if let Some(r) = new {
                let o = out.get_or_insert_with(String::new);
                o.push_str(&t[copied..start]);
                o.push_str(&r);
                copied = at;
            }
        }
        out.map(|mut o| {
            o.push_str(&t[copied..]);
            o
        })
    }
}

/// One C++ source's scopes, read once per file: its named `namespace` blocks (open byte, close
/// byte, dotted full name: `a.util` for `util` in `a`), its `using namespace` directives (byte, namespace, the end of
/// the braces around it), its namespace aliases (byte, name, namespace as written) and its
/// `#include "..."` paths.
#[derive(Default)]
struct CxxScopes {
    blocks: Vec<(usize, usize, String)>,
    usings: Vec<(usize, String, usize)>,
    ns_aliases: Vec<(usize, String, String)>,
    includes: Vec<String>,
}

/// Reads [`CxxScopes`] by brace depth, past comments, strings, preprocessor lines and the
/// `#else` branches.
fn cxx_scopes(src: &str) -> CxxScopes {
    let b = src.as_bytes();
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    // A `'` at `i` opens a character literal, maybe prefixed (`L'}'`, `u8'}'`); after any other
    // word it separates digits (`1'000`).
    let char_quote = |i: usize| {
        let w = src.get(..i).unwrap_or("");
        let start = w.trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
        matches!(w.get(start.len()..), Some("" | "L" | "u" | "U" | "u8"))
    };
    let skip_ws = |mut i: usize| {
        while b.get(i).is_some_and(|c| c.is_ascii_whitespace()) {
            i += 1;
        }
        i
    };
    // A (qualified) name from `i`: its end and its text, dotted.
    let name_at = |i: usize| {
        let mut j = i;
        while b.get(j).is_some_and(|&c| ident(c) || c == b':') {
            j += 1;
        }
        (j, src.get(i..j).unwrap_or("").replace("::", "."))
    };
    let mut out = CxxScopes::default();
    // Per open brace: the namespace block it opens, and the first `using` written inside it.
    let mut open: Vec<(Option<usize>, usize)> = Vec::new();
    let mut pending: Option<(usize, String)> = None;
    let (mut i, mut line_start) = (0, true);
    while let Some(&c) = b.get(i) {
        let at_line_start = line_start;
        line_start = c == b'\n' || line_start && c.is_ascii_whitespace();
        match c {
            b'/' if b.get(i + 1) == Some(&b'/') => {
                i = src
                    .get(i..)
                    .and_then(|r| r.find('\n'))
                    .map_or(b.len(), |j| i + j);
                continue;
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                i = src
                    .get(i + 2..)
                    .and_then(|r| r.find("*/"))
                    .map_or(b.len(), |j| i + j + 4);
                continue;
            }
            b'#' if at_line_start => {
                let (j, word) = name_at(skip_ws(i + 1));
                let k = skip_ws(j);
                if word == "include" && b.get(k) == Some(&b'"') {
                    let path = src.get(k + 1..).and_then(|r| r.split(['"', '\n']).next());
                    out.includes.extend(path.map(str::to_string));
                }
                // To the line's end, continued lines too (`\` before LF or CRLF).
                let line_end = |mut j: usize| {
                    while let Some(&x) = b.get(j) {
                        let cr = usize::from(b.get(j.wrapping_sub(1)) == Some(&b'\r'));
                        if x == b'\n' && b.get(j.wrapping_sub(1 + cr)) != Some(&b'\\') {
                            break;
                        }
                        j += 1;
                    }
                    j
                };
                i = line_end(i);
                // Only an `#if`'s first branch counts: each branch may open or close the same
                // brace. From `#else` on, to the line break before the matching `#endif`.
                if matches!(word.as_str(), "else" | "elif" | "elifdef" | "elifndef") {
                    let mut depth = 0usize;
                    while i < b.len() {
                        let k = skip_ws(i);
                        if b.get(k) == Some(&b'#') {
                            let (_, w) = name_at(skip_ws(k + 1));
                            match w.as_str() {
                                "if" | "ifdef" | "ifndef" => depth += 1,
                                "endif" if depth == 0 => break,
                                "endif" => depth -= 1,
                                _ => {}
                            }
                        }
                        i = line_end(k);
                    }
                }
                continue;
            }
            b'"' | b'\'' if c == b'"' || char_quote(i) => {
                // A raw string `R"d(..)d"` ends at its delimiter, others at the unescaped quote.
                let raw = c == b'"' && i > 0 && b.get(i - 1) == Some(&b'R');
                let end = match raw {
                    true => src.get(i + 1..).and_then(|r| {
                        let d = r.split('(').next()?;
                        r.find(&format!("){d}\"")).map(|j| i + 1 + j + d.len() + 1)
                    }),
                    false => {
                        let mut j = i + 1;
                        while let Some(&x) = b.get(j) {
                            match x {
                                b'\\' => j += 1,
                                b'\n' => break,
                                _ if x == c => break,
                                _ => {}
                            }
                            j += 1;
                        }
                        Some(j)
                    }
                };
                i = end.unwrap_or(b.len()) + 1;
                continue;
            }
            b'{' => {
                // A nested block's name is its full path: `b::util` and `a::util` are two.
                let outer = open.iter().rev().find_map(|(ns, _)| *ns);
                let ns = pending.take().map(|(start, n)| {
                    let n = match outer.and_then(|k| out.blocks.get(k)) {
                        Some((.., o)) => format!("{o}.{n}"),
                        None => n,
                    };
                    out.blocks.push((start, usize::MAX, n));
                    out.blocks.len() - 1
                });
                open.push((ns, out.usings.len()));
            }
            b'}' => {
                if let Some((ns, first)) = open.pop() {
                    if let Some(blk) = ns.and_then(|k| out.blocks.get_mut(k)) {
                        blk.1 = i;
                    }
                    for u in out
                        .usings
                        .iter_mut()
                        .skip(first)
                        .filter(|u| u.2 == usize::MAX)
                    {
                        u.2 = i;
                    }
                }
            }
            b';' => pending = None,
            _ if ident(c) && (i == 0 || !b.get(i - 1).copied().is_some_and(ident)) => {
                let (j, word) = name_at(i);
                match word.as_str() {
                    "namespace" => {
                        let (k, n) = name_at(skip_ws(j));
                        let eq = skip_ws(k);
                        if b.get(eq) == Some(&b'=') {
                            // `namespace ab = a::b;`
                            let (k2, to) = name_at(skip_ws(eq + 1));
                            out.ns_aliases.push((i, n, to));
                            i = k2;
                            continue;
                        }
                        // An anonymous namespace's braces are plain ones.
                        pending = (!n.is_empty()).then_some((i, n));
                        i = k;
                    }
                    "using" => {
                        let (k, w) = name_at(skip_ws(j));
                        if w == "namespace" {
                            let (k2, n) = name_at(skip_ws(k));
                            out.usings.push((i, n, usize::MAX));
                            i = k2;
                        } else {
                            i = j;
                        }
                    }
                    _ => i = j,
                }
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    out
}

/// The innermost namespace around both namespaces `a` and `b` (full paths).
fn common_ns(a: &str, b: &str) -> String {
    let segs: Vec<&str> = (a.split('.').zip(b.split('.')))
        .take_while(|(x, y)| x == y && *x != GLOBAL)
        .map(|(x, _)| x)
        .collect();
    match segs.is_empty() {
        true => GLOBAL.to_string(),
        false => segs.join("."),
    }
}

/// NamespaceAt(fi, at, k): the innermost named `namespace` block around byte `at` (its full
/// path), else the global one.
fn ns_in(scopes: Option<&CxxScopes>, at: usize) -> String {
    (scopes.into_iter().flat_map(|s| &s.blocks))
        .rfind(|(b, e, _)| *b < at && at < *e)
        .map_or_else(|| GLOBAL.to_string(), |(_, _, k)| k.clone())
}

/// `f()` for name `n` written in file `fi`, memoised in `cell`; a hit allocates no key.
fn memo(
    cell: &RefCell<Pinned>,
    fi: usize,
    n: &str,
    f: impl FnOnce() -> Option<String>,
) -> Option<String> {
    let hit = (cell.try_borrow().ok()).and_then(|m| m.get(&fi).and_then(|by| by.get(n)).cloned());
    if let Some(hit) = hit {
        return hit;
    }
    let out = f();
    if let Ok(mut m) = cell.try_borrow_mut() {
        m.entry(fi).or_default().insert(n.to_string(), out.clone());
    }
    out
}

/// A type impact put back after a diff removed it: placed on line 0, where no use can sit.
fn readded(t: &TypeDef) -> bool {
    t.span.start_line == 0
}

/// Go: a function's first result type, what `x := f()` and `x, err := f()` bind `x` to:
/// `(*T, error)` gives `*T`, a named `(t *T, err error)` gives `*T`.
/// The qualified name `q.sup` a Go type's body `body` embeds, written as a field of its own
/// (after `{`, `;` or a line break, maybe behind `*`, and ending the field).
fn go_embedded<'s>(body: &'s str, sup: &str) -> Option<&'s str> {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let pat = format!(".{sup}");
    body.match_indices(&pat).find_map(|(i, _)| {
        let after = body.get(i + pat.len()..)?.chars().next();
        if after.is_some_and(ident) {
            return None;
        }
        let before = body.get(..i)?;
        let q_start = before.trim_end_matches(ident).len();
        let lead = before
            .get(..q_start)?
            .trim_end_matches('*')
            .trim_end_matches([' ', '\t']);
        let at_field = lead.is_empty() || lead.ends_with(['{', ';', '\n']);
        (q_start < i && at_field)
            .then(|| body.get(q_start..i + pat.len()))
            .flatten()
    })
}

/// Go: the package of a file, as a key: its directory, `{dir}/_test` for an external test
/// package (`package svc_test` beside `svc`); a file `//go:build ignore` keeps out of every
/// build is one of its own.
fn go_pkg<'a>(f: &'a FileFacts, src: &str) -> Cow<'a, str> {
    let dir = (f.path.parent().and_then(Path::to_str)).unwrap_or("");
    let Some(name) = go_package_clause(src) else {
        return f.path.to_string_lossy();
    };
    match f.path.to_string_lossy().ends_with("_test.go") && name.ends_with("_test") {
        true => Cow::Owned(format!("{dir}/_test")),
        false => Cow::Borrowed(dir),
    }
}

/// Go: the collection or function type a defined type or alias is made of (`type Bs []*B`,
/// `type BsA = []*B`), which its values index and range as; none for a generic one
/// (`type L[T any] []T`, whose brackets a space follows, as gofmt writes it; `[2 * 2]*B`
/// is an array).
fn go_under<'s>(body: &'s str, name: &str) -> Option<&'s str> {
    let u = body.strip_prefix(name)?.trim();
    let u = u.strip_prefix('=').map_or(u, str::trim);
    let ok = match u.starts_with('[') {
        true => (closing(u, 0).and_then(|i| u.get(i + 1..)))
            .is_some_and(|r| !r.is_empty() && !r.starts_with(char::is_whitespace)),
        false => ["map[", "chan ", "<-chan ", "func("]
            .iter()
            .any(|p| u.starts_with(p)),
    };
    ok.then_some(u)
}

const GO_BASIC: &[&str] = &[
    "int",
    "int8",
    "int16",
    "int32",
    "int64",
    "uint",
    "uint8",
    "uint16",
    "uint32",
    "uint64",
    "uintptr",
    "float32",
    "float64",
    "complex64",
    "complex128",
    "string",
    "bool",
    "byte",
    "rune",
];

/// Go: what `type name ..` is written over: `struct`, `interface`, a name (`int`, `pkg.T`) or a
/// composite type without spaces (`[]byte`); none for a generic type, whose terms are open.
fn go_core(body: &str, name: &str) -> Option<String> {
    let u = body.strip_prefix(name)?.trim();
    let u = u.strip_prefix('=').map_or(u, str::trim);
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '.';
    let end = u.find(|c: char| !word(c)).unwrap_or(u.len());
    match &u[..end] {
        "" => go_under(body, name).map(|c| c.split_whitespace().collect()),
        w => Some(w.to_string()),
    }
}

/// Go: the type parameters a function's signature declares (`func f[T Doer, K, V any]`) or
/// its receiver names (`func (l *List[T])`), each with the type a value of it is read as: its
/// constraint where that names a type (an interface: its implementers through the hierarchy),
/// else `any`, no type.
fn go_tparams(sig: &str) -> Vec<(&str, &str)> {
    let Some(r) = sig.strip_prefix("func").map(str::trim_start) else {
        return Vec::new();
    };
    let (part, receiver) = match r.starts_with('(') {
        true => (r.get(1..closing(r, 0).unwrap_or(0)).unwrap_or(""), true),
        false => (r, false),
    };
    let Some(open) = part
        .find(['[', '('])
        .filter(|&i| part[i..].starts_with('['))
    else {
        return Vec::new();
    };
    let inner = closing(part, open).and_then(|c| part.get(open + 1..c));
    let (mut out, mut pending) = (Vec::new(), Vec::new());
    for p in split_top_level(inner.unwrap_or(""), ',') {
        let (n, c) = match p.trim().split_once(char::is_whitespace) {
            Some((n, c)) if !receiver => (n, c.trim()),
            _ => {
                pending.push(p.trim());
                continue;
            }
        };
        let named = c
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.');
        // An interface literal is a type known by its text as written (see the extractor).
        let literal = c.starts_with("interface") && c.ends_with('}');
        // A core type (`S ~[]E`) is the type a value of the parameter is read as.
        let core = c.trim_start_matches('~');
        let core = (core.starts_with("[]") || core.starts_with("map[")) && !core.contains('|');
        let c = match (named || literal) && !matches!(c, "any" | "comparable") {
            true => c,
            false if core => c.trim_start_matches('~'),
            false => "any",
        };
        out.extend(pending.drain(..).chain([n]).map(|n| (n, c)));
    }
    // A receiver's parameter stays itself: the type's own parameter, which an instance's
    // arguments replace (`List[U].Get()`).
    out.extend(
        pending
            .into_iter()
            .map(|n| (n, if receiver { n } else { "any" })),
    );
    out
}

/// `t` with each type parameter of `tps` written in it replaced (a `pkg.T` is no parameter).
fn go_tparam_subst(t: &str, tps: &[(&str, &str)]) -> Option<String> {
    if tps.is_empty() {
        return None;
    }
    // Twice: a core type (`S` -> `[]E`) names a parameter itself.
    let once = go_tparam_subst_once(t, tps)?;
    Some(go_tparam_subst_once(&once, tps).unwrap_or(once))
}

fn go_tparam_subst_once(t: &str, tps: &[(&str, &str)]) -> Option<String> {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let (mut out, mut last, mut at) = (String::new(), 0, 0);
    while let Some(i) = t.get(at..).and_then(|r| r.find(ident)).map(|i| at + i) {
        let j = (t[i..].find(|c: char| !ident(c))).map_or(t.len(), |j| i + j);
        let rep = tps.iter().find(|(n, _)| *n == &t[i..j]).map(|(_, r)| r);
        if let Some(r) = rep.filter(|_| !t[..i].ends_with('.')) {
            out.push_str(&t[last..i]);
            out.push_str(r);
            last = j;
        }
        at = j;
    }
    (last > 0).then(|| out + &t[last..])
}

fn raw_results(t: &Option<TypeRef>) -> &str {
    t.as_ref().map_or("", |t| t.raw.as_str())
}

/// Go: what a method's signature must share with an interface's for it to satisfy it, the
/// parameter types and the number of results.
/// shortcut: result types are not compared (named results make the text differ), nor are type
/// aliases (`byte`/`uint8`) in parameters; compare them if a wrong implementer shows up.
/// A Go type reduced to its shape, see `go_sigs_compatible`.
fn go_type_shape(t: &str) -> String {
    const BUILTIN: &[&str] = &[
        "bool",
        "string",
        "byte",
        "rune",
        "int",
        "int8",
        "int16",
        "int32",
        "int64",
        "uint",
        "uint8",
        "uint16",
        "uint32",
        "uint64",
        "uintptr",
        "float32",
        "float64",
        "complex64",
        "complex128",
        "error",
        "any",
        "func",
        "map",
        "chan",
        "struct",
        "interface",
    ];
    let mut out = String::new();
    let mut word = String::new();
    let flush = |w: &mut String, out: &mut String| {
        if !w.is_empty() {
            let last = w.rsplit('.').next().unwrap_or("");
            // `_`: a qualified (so named) type; `?`: an unqualified name that may be a type
            // parameter or the same type seen from its own package, so it matches anything.
            out.push_str(if w.contains('.') {
                "_"
            } else if BUILTIN.contains(&last) {
                last
            } else {
                "?"
            });
            w.clear();
        }
    };
    for c in t.chars().filter(|c| !c.is_whitespace()) {
        if c.is_alphanumeric() || c == '_' || c == '.' {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out.push(c);
        }
    }
    flush(&mut word, &mut out);
    out
}

fn go_method_sig(params: &[ParamDef], results: &str) -> String {
    let ty = |p: &ParamDef| {
        let t = p.type_ref.as_ref().map_or("", |t| t.raw.as_str());
        let v = if p.is_variadic { "..." } else { "" };
        format!("{v}{}", go_type_shape(t))
    };
    let r = results.trim();
    let n = match r.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        _ if r.is_empty() => 0,
        Some(inner) => split_top_level(inner, ',').len(),
        None => 1,
    };
    let ps: Vec<String> = params.iter().map(ty).collect();
    format!("{};{n}", ps.join("|"))
}

/// Two shaped signatures may describe the same method: equal arity and, per parameter, equal
/// shapes, where a `?` (unknown or unqualified name) on either side matches the rest.
fn go_sigs_compatible(a: &str, b: &str) -> bool {
    let (Some((pa, ra)), Some((pb, rb))) = (a.split_once(';'), b.split_once(';')) else {
        return a == b;
    };
    let (xa, xb): (Vec<_>, Vec<_>) = (pa.split('|').collect(), pb.split('|').collect());
    ra == rb
        && xa.len() == xb.len()
        && xa.iter().zip(&xb).all(|(x, y)| {
            let strip = |t: &str| t.trim_start_matches(['*', '[', ']', '.']).to_string();
            x == y || x.contains('?') || y.contains('?') || strip(x) == strip(y)
        })
}

fn go_result(raw: &str) -> &str {
    let t = raw.trim();
    let Some(inner) = t.strip_prefix('(').and_then(|r| r.strip_suffix(')')) else {
        return t;
    };
    let parts = split_top_level(inner, ',');
    // Results are all named or none; grouped names (`(x, y *T)`) share the type after the last.
    let named = parts.iter().find_map(|&p| match p.trim().split_once(' ') {
        Some((n, ty))
            if !matches!(n, "chan" | "func" | "map" | "struct" | "interface")
                && n.chars().all(|c| c.is_alphanumeric() || c == '_') =>
        {
            Some(ty.trim())
        }
        _ => None,
    });
    named.unwrap_or_else(|| parts.first().map_or("", |p| p.trim()))
}

/// Go: whether the call at `at` is a composite literal `T{..}` (`pkg.T{`, `T[int]{`).
fn go_literal(src: &str, at: usize, name: &str) -> bool {
    let rest = src.get(at..).unwrap_or("");
    let Some(head) = rest.find('{').and_then(|i| rest.get(..i)) else {
        return false;
    };
    let head = head.split('[').next().unwrap_or("").trim_end();
    head.chars()
        .all(|c| c.is_alphanumeric() || c == '_' || c == '.')
        && head.rsplit('.').next() == Some(name)
}

/// Go: the arguments of the call of `m` written at `at`, read from the source (the file's call
/// sites are trimmed to the queried name). One line with several calls of `m`
/// (`a, b := Id(x), Id(y)`, a case list, a package variable) gives none unless the call is
/// written exactly at `at`; an explicit instantiation `Id[T](x)` gives none.
fn go_call_args<'s>(
    src: &'s str,
    recv: Option<&ReceiverExpr>,
    m: &str,
    at: usize,
) -> Vec<Option<(bool, &'s str)>> {
    let needle = match recv {
        None => m.to_string(),
        Some(ReceiverExpr::Ident(p)) => format!("{p}.{m}("),
        Some(_) => return Vec::new(),
    };
    let needle = if recv.is_none() {
        format!("{needle}(")
    } else {
        needle
    };
    let Some(rest) = src.get(at..) else {
        return Vec::new();
    };
    let line = rest.find('\n').unwrap_or(rest.len());
    let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '.';
    let hits: Vec<usize> = rest[..line]
        .match_indices(&needle)
        .map(|(i, _)| i)
        .filter(|&i| !rest[..i].ends_with(ident))
        .collect();
    let at_call = hits.first().copied().filter(|&i| i == 0);
    let alone = (hits.len() == 1 && !rest[..line].trim_end().ends_with(',')).then(|| hits[0]);
    let Some(i) = at_call.or(alone) else {
        return Vec::new();
    };
    let open = i + needle.len() - 1;
    let Some(inner) = closing(rest, open).and_then(|c| rest.get(open + 1..c)) else {
        return Vec::new();
    };
    split_top_level(inner, ',')
        .into_iter()
        .map(|a| {
            let a = a.trim().trim_start_matches('&');
            if !a.starts_with(|c: char| c.is_ascii_digit())
                && a.chars().all(|c| c.is_alphanumeric() || c == '_')
                && !a.is_empty()
            {
                return Some((false, a));
            }
            match a.split_once('{') {
                Some((head, _)) if a.ends_with('}') && !head.contains(['(', ' ']) => {
                    Some((true, head))
                }
                _ => None,
            }
        })
        .collect()
}

/// C++: whether the call of `name` at `at` is written after `.` (`p.reset(`), not `->`.
fn dot_call(src: &str, at: usize, name: &str) -> bool {
    let rest = src.get(at..).unwrap_or("");
    let called = |&(i, _): &(usize, &str)| {
        let after = rest.get(i + name.len()..).unwrap_or("").trim_start();
        after.starts_with(['(', '<'])
    };
    (rest.match_indices(name).find(called))
        .is_some_and(|(i, _)| rest.get(..i).unwrap_or("").trim_end().ends_with('.'))
}

/// Whether the call at `at` is written on a value the extractor left unparsed (`a.b().m(`,
/// C++ `X::make()->m(`).
fn method_call(src: &str, at: usize, name: &str, cxx: bool) -> bool {
    let rest = src.get(at..).unwrap_or("");
    called_at(rest, name, cxx).is_some_and(|i| {
        let before = rest[..i].trim_end();
        before.ends_with('.') || before.ends_with("->")
    })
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
        cxx: matches!(l, C | Cpp),
        go: l == Go,
        dart: l == Dart,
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
        Dart => (&[Dart], f(this, false, ext)),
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
    /// C++: namespaces are the homes of types, a class inherits its bases' methods.
    cxx: bool,
    /// Go in the rules-only mode: packages are directories, embedding promotes methods
    /// without subtyping, interfaces are satisfied by method sets.
    go: bool,
    /// Dart in the rules-only mode: libraries are files (with their parts), imported with or
    /// without a prefix; every method is virtual; mixins apply over the superclass.
    dart: bool,
}

/// Whether the rules decide the call sites of `f`: a file of `langs`, or with `headers` a C
/// header (`.h`, parsed as C++).
pub(super) fn decided(langs: &[LangId], headers: bool, f: &FileFacts) -> bool {
    let h = || (f.path.extension()).is_some_and(|x| x.eq_ignore_ascii_case("h"));
    langs.contains(&f.lang) || headers && f.lang == LangId::C && h()
}

/// A call the rules found: file index, call index, label, reason.
type Hit = (usize, usize, Confidence, String);
/// What [`callers`] returns: the hits, the type and function names whose declarations the
/// rules looked up, the receiver types looked up as aliases only, and how many calls of the
/// name stayed out with a receiver of unknown type.
pub(super) type Callers = (Vec<Hit>, Vec<String>, Vec<String>, usize);
/// A hit call, its label (0 exact, 1 hierarchy, 2 probable), its receiver type and how it was typed.
type Ruled = (Id, u8, Id, How);

/// The rules-only mode's inputs beyond the facts: per file its home and other crates' names,
/// and the files declaring the queried owner (its pinned name there is the queried type).
#[derive(Clone, Copy)]
pub(super) struct Only<'a> {
    pub(super) ctx: &'a [FileCtx],
    /// Where each definition starts: its namespace pins a C++ twin.
    pub(super) def_files: &'a [(PathBuf, usize)],
    /// A bare name's query: its definitions' owners, and whether one is a free function.
    pub(super) bare: Option<(&'a [String], bool)>,
    /// A free function's file the query named (`src/main.rs print_help`).
    pub(super) home: Option<&'a Path>,
    /// The languages whose call sites the rules decide, and whether C headers (see
    /// [`decided`]).
    pub(super) langs: &'a [LangId],
    pub(super) headers: bool,
    /// The twin the query names (`billing.Client.send`): its home, a C++ namespace.
    pub(super) meant: Option<&'a str>,
}

/// How a receiver got its type, as the reason text says it.
#[derive(Clone, Copy)]
enum How {
    This,
    Super,
    Local,
    Param,
    Field,
    Static,
    FieldOf(Id),
    Via(Id),
    Callback(Id),
    Read(Id),
    /// A local read for its value's: a call's result, a field, a construction (`how_ty`).
    Bound(Id),
    Element,
    Ty(Id),
    /// Dart: an extension's member on a receiver of unknown type.
    ExtOn,
    Other,
}

/// Calls of `owner.name` (`owner` empty for a free function) among `files` (facts, source):
/// `(file index, call index, label, reason)`, plus the type and function names whose
/// declarations the rules looked up (the next round loads the files declaring them), and the
/// receiver types they looked up as aliases only. With `only`, the rules decide every call of
/// the name: they pin type names to their homes and label as the hand-written matcher would.
pub(super) fn callers<'a>(
    files: &'a [(&'a FileFacts, &'a str)],
    owner: &str,
    name: &str,
    flags: Flags,
    skip: &HashSet<(PathBuf, usize)>,
    only: Option<&Only<'a>>,
) -> Callers {
    let cxx = flags.cxx && only.is_some();
    let go = flags.go && only.is_some();
    let dart = flags.dart && only.is_some();
    let homes = only.map(|o| Homes::new(files, o.ctx, cxx, go, dart));
    let mut b = Builder {
        s: Strings::default(),
        i: Input::default(),
        next: 0,
        homes: homes.as_ref(),
        fi: 0,
        how_ty: HashMap::new(),
        cxx,
        at: 0,
        go,
        dart,
        tparams: Vec::new(),
    };
    let mut sites = Vec::new();
    let mut path_calls = HashSet::new();
    let mut qual_calls = HashSet::new();
    let mut dot_calls = HashSet::new();
    let mut lex = Vec::new();
    let mut sym_base: Id = 0;
    for (fi, (f, src)) in files.iter().enumerate() {
        let decided = only.is_none_or(|o| decided(o.langs, o.headers, f));
        let site = |c: &&CallSite| {
            decided && c.callee_name == name && !skip.contains(&(f.path.clone(), c.line))
        };
        // Go: a method value (`f := t.M`, `r.Get(p, h.List)`) is judged as a call of it; its
        // index follows the calls'.
        let refs = f.method_refs.iter().filter(|_| go);
        let mut hot = vec![false; f.symbols.len()];
        for c in f.calls.iter().chain(refs.clone()).filter(site) {
            if let Some(h) = c.enclosing_symbol.and_then(|i| hot.get_mut(i)) {
                *h = true;
            }
        }
        b.fi = fi;
        b.load_file(f, src, sym_base, &hot, fi as Id);
        for (ci, c) in f
            .calls
            .iter()
            .chain(refs)
            .enumerate()
            .filter(|(_, c)| site(c))
        {
            let id = sites.len() as Id;
            if ci >= f.calls.len() {
                b.i.ref_site.insert(id);
            }
            let top = sym_base + f.symbols.len() as Id;
            let s = c.enclosing_symbol.map_or(top, |i| sym_base + i as Id);
            b.i.call_file.push((id, fi as Id));
            b.at = c.byte_offset;
            if let Some(t) = &c.enclosing_type {
                let t = b.t(t);
                b.i.call_in.push((id, t));
            }
            // Dart: a bare `m()` in a class or extension means what the lexical scope declares
            // first: the class's own member (not an inherited one), an extension's own member
            // (`E(this).m()`); else a top-level `m` (decided below), else `this.m()`.
            let lexical = (dart && matches!(c.receiver, Some(ReceiverExpr::This)))
                .then(|| src.get(c.byte_offset..))
                .flatten()
                .is_some_and(|r| r.starts_with(name));
            let ext = (c.enclosing_symbol.and_then(|i| f.symbols.get(i)))
                .and_then(|s| s.trait_name.as_deref())
                .filter(|_| lexical);
            let own = |s: &SymbolDef| match ext {
                Some(e) => s.trait_name.as_deref() == Some(e),
                None => s.trait_name.is_none() && s.owner_type == c.enclosing_type,
            };
            let declared = f.symbols.iter().any(|s| s.name == name && own(s))
                || (f.types.iter().filter(|_| ext.is_none()))
                    .filter(|t| Some(&t.name) == c.enclosing_type.as_ref())
                    .any(|t| t.fields.iter().any(|fd| fd.name == name));
            // Dart, Go: a bare `m()` of a parameter, local variable or local function `m` calls
            // that value, no member nor top-level function.
            // LocalCall(c) <- (Flag(dart) or Flag(go)), BareName(c), CallAt(c, s, at),
            //     (ParamName(s, m) or Local(s, m, d, hi, _), (d < at && at <= hi)).
            let bare = lexical
                || c.receiver.is_none()
                    && (src.get(c.byte_offset..)).is_some_and(|r| r.starts_with(name));
            let local = (c.enclosing_symbol.and_then(|i| f.symbols.get(i))).is_some_and(|s| {
                let at = c.byte_offset;
                s.params.iter().any(|p| p.name == name)
                    || (s.locals.iter())
                        .any(|l| l.name == name && l.decl_byte < at && at <= l.scope_span.end_byte)
            });
            if (dart || go) && bare && local {
                sites.push((fi, ci));
                continue;
            }
            match &c.receiver {
                Some(_) if let Some(e) = ext.filter(|_| declared) => {
                    let e = b.ty(e, s, c.byte_offset);
                    b.how_ty.insert(e, "this/self");
                    b.i.call_recv.push((id, e));
                }
                Some(r) => {
                    let e = b.recv(r, s, c.byte_offset);
                    b.i.call_recv.push((id, e));
                    if lexical && !declared {
                        lex.push((id, fi as Id));
                    }
                }
                // C++ `const_cast<const Node*>(this)->m(`: the cast names a declared class.
                None if let Some(t) = cxx_cast(src, c.byte_offset, name)
                    .filter(|t| homes.as_ref().is_some_and(|h| h.repo.contains(t))) =>
                {
                    let e = b.ty(t, s, c.byte_offset);
                    b.how_ty.insert(e, "cast");
                    b.i.call_recv.push((id, e));
                }
                None if method_call(src, c.byte_offset, name, cxx) => {
                    let e = b.node(s, c.byte_offset);
                    b.i.call_recv.push((id, e));
                    if cxx && crtp_call(src, c.byte_offset, name) {
                        b.i.crtp_call.push(id);
                    }
                }
                None => b.i.call_bare.push(id),
            }
            if path_call(src, c.byte_offset, name) {
                path_calls.insert(id);
            }
            if qualified_call(src, c.byte_offset, name, cxx) {
                qual_calls.insert(id);
            }
            if cxx && c.receiver.is_some() && dot_call(src, c.byte_offset, name) {
                dot_calls.insert(id);
            }
            if go && c.receiver.is_none() && go_literal(src, c.byte_offset, name) {
                b.i.go_new.insert(id);
            }
            sites.push((fi, ci));
        }
        sym_base += f.symbols.len() as Id + 1;
    }
    // Go: the predeclared `error` interface, which no file declares.
    // TraitDef(error) <- Flag(go).
    // Method(error, Error, string, s) <- Flag(go), (s a symbol of no file).
    if go {
        let (e, m, r) = (b.s.id("error"), b.s.id("Error"), b.s.id("string"));
        b.i.trait_def.push(e);
        b.i.method.push((e, m, r, sym_base));
        let g = b.s.cow(Cow::Owned(go_method_sig(&[], "string")));
        b.i.method_sig.push((e, m, g));
        let gs: HashSet<Id> = b.i.method_sig.iter().map(|&(_, _, g)| g).collect();
        for &x in &gs {
            for &y in &gs {
                let (sx, sy) = (&b.s.strs[x as usize], &b.s.strs[y as usize]);
                if x == y || go_sigs_compatible(sx, sy) {
                    b.i.sig_compat.insert((x, y));
                }
            }
        }
    }
    // Go: which names are imports, of a package of the module (its directory) or outside it.
    // PkgRef(e, d) <- Flag(go), EName(e, n), EFile(e, fi), PkgOf(fi, n, d).
    // PkgOut(e) <- Flag(go), EName(e, n), EFile(e, fi), Import(fi, n, p), OutsideModule(p).
    // Dart: a prefix names each library its import reaches (`PkgOf(fi, p, d)`).
    if let Some(o) = only.filter(|_| go || dart) {
        let named: Vec<(Id, Option<&Path>)> = (b.i.e_name.iter())
            .flat_map(|&(e, n)| {
                let fi = b.i.e_file.get(e as usize).map(|&fi| fi as usize);
                let n = b.s.strs.get(n as usize);
                let pkgs = (fi.and_then(|fi| o.ctx.get(fi)).zip(n))
                    .map(|(c, n)| (c.pkgs.iter()).filter(move |(l, _)| l == n.as_ref()));
                pkgs.into_iter()
                    .flatten()
                    .map(move |(_, d)| (e, d.as_deref()))
            })
            .collect();
        // PkgRef(e, d) <- Flag(go), EName(e, n), EFile(e, fi), Undecided(fi, n), FileDir(_, d).
        let all_dirs: Vec<Id> = {
            let mut v = b.i.file_dir.clone();
            v.sort_unstable();
            v.dedup();
            v
        };
        for (e, d) in named {
            match d.and_then(Path::to_str) {
                Some("") => b.i.pkg_ref.extend(all_dirs.iter().map(|&d| (e, d))),
                Some(d) => {
                    let d = b.s.cow(Cow::Owned(d.to_string()));
                    b.i.pkg_ref.push((e, d));
                }
                None => b.i.pkg_out.push(e),
            }
        }
        // Go: a dot import's package is seen as the file's own is.
        // Sees(fi, d) <- Flag(go), PkgOf(fi, ".", d), (d != "").
        for (fi, c) in o.ctx.iter().enumerate().filter(|_| go) {
            for d in (c.pkgs.iter())
                .filter(|(l, _)| l == ".")
                .filter_map(|(_, d)| d.as_deref())
            {
                if let Some(d) = d.to_str().filter(|d| !d.is_empty()) {
                    let d = b.s.cow(Cow::Owned(d.to_string()));
                    b.i.sees.push((fi as Id, d));
                }
            }
        }
        // Sees(fi, d) <- Flag(dart), DartLib(fi, "", d).
        // Open(fi) <- Flag(dart), DartLib(fi, _, d), (Undecided(d) or !Loaded(d)).
        // An extension applies where its library is imported, a prefix's too.
        // ExtSees(fi, d, x) <- Flag(dart), Query(_, m), ExtOf(x, m, _, _), DartLib(fi, _, d),
        //     Admits(d, x).
        // SeesName(fi, d) <- Flag(dart), Query(_, m), DartLib(fi, "", d), Admits(d, m),
        //     (!m.starts_with('_') or Lib(fi, d)).
        let private = name.starts_with('_');
        let m = b.s.ids.get(name).copied();
        let exts: Vec<Id> = (b.i.ext_of.iter())
            .filter(|&&(_, mm, ..)| Some(mm) == m)
            .map(|&(x, ..)| x)
            .collect();
        for (fi, c) in o.ctx.iter().enumerate().filter(|_| dart) {
            let by_lib = homes.as_ref().map(|h| &h.by_lib);
            for l in &c.dart {
                let key = l
                    .key()
                    .filter(|k| by_lib.is_some_and(|m| m.contains_key(k)));
                if let Some(k) = key {
                    let d = b.s.cow(Cow::Owned(k.to_string()));
                    for &x in (exts.iter())
                        .filter(|&&x| b.s.strs.get(x as usize).is_some_and(|n| l.admits(n)))
                    {
                        b.i.ext_sees.insert((fi as Id, d, x));
                    }
                }
                match key {
                    Some(k) if l.prefix.is_empty() => {
                        let d = b.s.cow(Cow::Owned(k.to_string()));
                        b.i.sees.push((fi as Id, d));
                        if l.admits(name) && (!private || k == c.lib) {
                            b.i.sees_name.insert((fi as Id, d));
                        }
                    }
                    Some(_) => {}
                    None if l.file.is_some() => {
                        b.i.dart_open.insert(fi as Id);
                    }
                    None => {}
                }
            }
        }
    }
    // Dart: a bare `m()` its class does not declare is the top-level function (or variable)
    // `m` of its library or of a library it sees; with none, `this.m()`, only probably when it
    // sees a library no loaded file answers.
    // LexFree(c) <- Flag(dart), Lex(c), CallFile(c, fi), FileDir(fi, l), (FnIn(l, m, _) or
    //     PkgVar(l, m, _)).
    // LexFree(c) <- Flag(dart), Lex(c), CallFile(c, fi), SeesName(fi, d), (FnIn(d, m, _) or
    //     PkgVar(d, m, _)).
    // LexOpen(c) <- Flag(dart), Lex(c), !LexFree(c), CallFile(c, fi), Open(fi).
    let mut lex_open = HashSet::new();
    if dart && !lex.is_empty() {
        let mi = b.s.id(name);
        let libs: HashSet<Id> = (b.i.fn_in.iter().map(|&(d, n, _)| (d, n)))
            .chain(b.i.pkg_var.iter().map(|&(d, n, _)| (d, n)))
            .filter(|&(_, n)| n == mi)
            .map(|(d, _)| d)
            .collect();
        let free: HashSet<Id> = (lex.iter())
            .filter(|&&(_, fi)| {
                let own = b.i.file_dir.get(fi as usize);
                own.is_some_and(|l| libs.contains(l))
                    || libs.iter().any(|&d| b.i.sees_name.contains(&(fi, d)))
            })
            .map(|&(c, _)| c)
            .collect();
        b.i.call_recv.retain(|(c, _)| !free.contains(c));
        b.i.call_bare.extend(free.iter().copied());
        lex_open = (lex.iter())
            .filter(|&&(c, fi)| !free.contains(&c) && b.i.dart_open.contains(&fi))
            .map(|&(c, _)| c)
            .collect();
    }
    let (o, m) = (b.s.id(owner), b.s.id(name));
    // The queried owner as each of its definitions' files names it, and undecided.
    let mut os = vec![o];
    let mut any = None;
    let mut lib_o = None;
    if let (Some(h), Some(only)) = (&homes, only)
        && !owner.is_empty()
    {
        for (p, at) in only.def_files {
            let pin = |fi| match () {
                _ if cxx => h.pin_cxx(fi, owner, *at),
                _ if go => h.pin_go(fi, owner),
                _ if dart => h.pin_dart(fi, owner),
                _ => h.pin(fi, owner),
            };
            match h.loaded(p).and_then(pin) {
                // Go: a definition outside the owner's packages (`Titled.Title` promoted into
                // `Page`): every package's owner, kept in `solve` if its method set has it.
                Some(pinned) if go && pinned.ends_with(LIB) => {
                    let twins = (h.decl.iter()).filter(|&&(_, n)| n == owner);
                    let pins: Vec<String> = twins.filter_map(|&(fk, _)| pin(fk)).collect();
                    os.extend(pins.into_iter().map(|p| b.s.cow(Cow::Owned(p))));
                }
                Some(pinned) => os.push(b.s.cow(Cow::Owned(pinned))),
                None => {}
            }
        }
        // C++: a twin's definitions in a source without its class are named by the query.
        // Query(n@k, m) <- Flag(5), Meant(q), Twin(n), NsOf(n, k), MatchNs(q, k).
        // The query's namespace is the hand-written resolver's, which may name only the
        // innermost one of a nested path (`util` for `a.util`).
        let meant = (only.meant.filter(|_| cxx && h.twins.contains(owner)))
            .and_then(|q| match_ns(q, h.ns_of.get(owner)?));
        if let Some(k) = meant {
            os.retain(|&x| x == o);
            os.push(b.s.cow(Cow::Owned(format!("{owner}@{k}"))));
        }
        any = Some(b.s.cow(Cow::Owned(format!("{owner}@{ANY}"))));
        lib_o = go.then(|| b.s.cow(Cow::Owned(format!("{owner}@{LIB}"))));
    }
    os.sort_unstable();
    os.dedup();
    let home = (homes.as_ref())
        .zip(only.and_then(|o| o.home))
        .and_then(|(h, p)| h.loaded(p));
    // Go: with no home, a bare call is of a listed free function in its packages only.
    // Home(h) <- Flag(go), Query("", m), !Home(_), Def(h, m), !SymOwner(m, _).
    let go_homes = |h: &Homes| -> Vec<usize> {
        (only.map_or(&[][..], |o| o.def_files).iter())
            .filter_map(|(p, at)| {
                let fi = h.loaded(p)?;
                let f = h.files.get(fi)?.0;
                let free = |s: &SymbolDef| s.span.start_byte == *at && s.owner_type.is_none();
                f.symbols.iter().any(free).then_some(fi)
            })
            .collect()
    };
    let elsewhere: HashSet<Id> = match (homes.as_ref(), home) {
        (Some(h), Some(hf)) => h.elsewhere(hf, name),
        (Some(h), None) if go && owner.is_empty() => match go_homes(h).as_slice() {
            [] => HashSet::new(),
            hs => h.go_elsewhere(hs),
        },
        _ => HashSet::new(),
    }
    .into_iter()
    .map(|fi| fi as Id)
    .collect();
    // A free function named with its file is reached through a path naming its module: by the
    // module's name (`util::join` for `src/util.rs`) or a file's import of it (`use app::util`).
    // HomeMod(fi, n) <- Home(h), EName(_, n), (in_module(h, n)).
    // HomeMod(fi, n) <- Home(h), Import(fi, n, p), (in_module(h, last(p))).
    let mut home_mods: HashSet<(Id, Id)> = HashSet::new();
    if let Some(h) = only.and_then(|o| o.home).filter(|_| home.is_some()) {
        let mut names: Vec<Id> = (b.i.e_name.iter())
            .map(|&(_, n)| n)
            .filter(|&n| b.s.strs.get(n as usize).is_some_and(|t| in_module(h, t)))
            .collect();
        names.sort_unstable();
        names.dedup();
        for (fi, (f, _)) in files.iter().enumerate() {
            home_mods.extend(names.iter().map(|&n| (fi as Id, n)));
            for i in f
                .imports
                .iter()
                .filter(|i| in_module(h, &module_dir_name(i)))
            {
                home_mods.insert((fi as Id, b.s.id(&i.local_name)));
            }
        }
    }
    // RepoModule(fi, n) for each receiver name of a call of the name (see `names_module`).
    let mut repo_mods: HashSet<(Id, Id)> = HashSet::new();
    if let Some(h) = &homes {
        let names: HashMap<Id, Id> = b.i.e_name.iter().copied().collect();
        let files_of: HashMap<Id, Id> = b.i.call_file.iter().copied().collect();
        for &(c, e) in &b.i.call_recv {
            if let (Some(&n), Some(&fi)) = (names.get(&e), files_of.get(&c))
                && (b.s.strs.get(n as usize)).is_some_and(|t| h.names_module(fi as usize, t))
            {
                repo_mods.insert((fi, n));
            }
        }
    }
    // `impl Trait for str` declares no `str` of the repository's.
    let builtin = (super::BUILTIN_RECEIVER_TYPES.iter())
        .filter(|t| homes.as_ref().is_none_or(|h| !h.repo.contains(*t)))
        .map(|t| b.s.id(t))
        .collect();
    let consts = Consts {
        o,
        os,
        any,
        undecided: Vec::new(),
        m,
        empty: b.s.id(""),
        passthrough: PASSTHROUGH.iter().map(|p| b.s.id(p)).collect(),
        elem_methods: ELEM_METHODS.iter().map(|p| b.s.id(p)).collect(),
        f1: flags.implicit_this,
        f2: flags.structural,
        f3: flags.extensions,
        f4: flags.trait_supers,
        f5: cxx,
        only: only.is_some(),
        path_calls,
        qual_calls,
        dot_calls,
        bare: None,
        builtin,
        home: home.is_some(),
        elsewhere,
        home_mods,
        repo_mods,
        go,
        lib_o,
        // The named file's directory, else the definitions' (one the diff removed too); Dart:
        // their libraries, of the loaded ones.
        fn_dirs: (only.into_iter())
            .flat_map(|o| match o.home {
                Some(h) => vec![h],
                None => o.def_files.iter().map(|(p, _)| p.as_path()).collect(),
            })
            .filter_map(|p| match dart {
                true => (homes.as_ref()?.loaded(p))
                    .and_then(|fi| only?.ctx.get(fi))
                    .map(|c| c.lib.clone()),
                false => p.parent()?.to_str().map(str::to_string),
            })
            .map(|d| b.s.cow(Cow::Owned(d)))
            .collect(),
        dart,
        lex_open,
        elem_fields: ["first", "last", "single"].map(|x| b.s.id(x)).into(),
        pair_methods: ["forEach", "map"].map(|x| b.s.id(x)).into(),
    };
    let funcs = Funcs::new(&mut b.s, cxx);
    let mut consts = consts;
    if only.is_some() {
        let pinned: Vec<(&str, &str, Id)> = (b.s.strs.iter().enumerate())
            .filter_map(|(i, t)| t.split_once('@').map(|(n, h)| (n, h, i as Id)))
            .collect();
        for &(n, h, a) in pinned.iter().filter(|(_, h, _)| *h == ANY) {
            let vs = pinned
                .iter()
                .filter(|(n2, h2, _)| *n2 == n && *h2 != h && *h2 != LIB);
            consts.undecided.extend(vs.map(|&(_, _, v)| (a, v)));
            // Go: an undecided name of no twins is the repository's one, if any.
            // Super(n@_any, n) <- Flag(go), Undecided(n@_any), !Twin(n).
            let twin = homes.as_ref().is_some_and(|h| h.twins.contains(n));
            if let Some(v) =
                (b.s.strs.iter().position(|t| t == n)).filter(|_| (go || dart) && !twin)
            {
                consts.undecided.push((a, v as Id));
            }
        }
        // A bare name's definitions' owners, by name wherever they are pinned.
        consts.bare = only.and_then(|o| o.bare).map(|(owners, free)| {
            let own = (b.s.strs.iter().enumerate())
                .filter(|(_, t)| owners.iter().any(|o| t.split('@').next() == Some(o)))
                .map(|(i, _)| i as Id)
                .collect();
            (own, free)
        });
    }
    let (hits, wants, aliases, unresolved) = solve(&b.i, &funcs, &consts);
    let label = |l: u8| match l {
        0 => Confidence::Exact,
        1 => Confidence::Hierarchy,
        2 => Confidence::Unresolved,
        _ => Confidence::Probable,
    };
    let strs = &b.s.strs;
    let text = |i: Id| strs.get(i as usize).map_or("", |s| s.as_ref());
    // Go: an undecided pin shows as a file wrote it (`storage.Storage`).
    let written: HashMap<String, String> = {
        let pins = homes
            .as_ref()
            .filter(|_| go)
            .and_then(|h| h.pinned.try_borrow().ok());
        let mut v: Vec<(String, String)> = (pins.iter().flat_map(|m| m.values()).flatten())
            .filter_map(|(tok, out)| Some((out.clone()?, tok.clone())))
            .filter(|(out, tok)| out.ends_with(ANY) && tok.contains('.'))
            .collect();
        v.sort_unstable_by(|a, b| b.cmp(a));
        v.into_iter().collect()
    };
    // `Name@fk` shows as the type its home qualifies, a marker pin as the bare name.
    let shown = |x: Id| {
        if let Some(w) = written.get(text(x)) {
            return w.clone();
        }
        let t = text(x);
        match t.split_once('@') {
            Some((n, h)) => match (h.parse::<usize>().ok()).and_then(|fk| only?.ctx.get(fk)) {
                Some(_) if (go || dart) && !homes.as_ref().is_some_and(|h| h.twins.contains(n)) => {
                    n.to_string()
                }
                Some(c) => format!("{}.{n}", c.key),
                // C++: the namespace the pin names (`billing.Client`).
                None if cxx && h != LIB && h != ANY => format!("{h}.{n}"),
                None => n.to_string(),
            },
            None => t.to_string(),
        }
    };
    let how_text = |h: How| match h {
        How::This => "this/self".to_string(),
        How::Super => "super".to_string(),
        How::Local => "local".to_string(),
        How::Param => "param".to_string(),
        How::Field => "field".to_string(),
        How::Static => "static".to_string(),
        How::FieldOf(f) => format!("field .{}", text(f)),
        How::Via(m) => format!("inferred via {}()", text(m)),
        How::Callback(m) => format!("callback of {}()", text(m)),
        How::Element => "element".to_string(),
        How::Read(fl) => format!("inferred field .{}", text(fl)),
        How::Bound(v) => b.how_ty.get(&v).copied().unwrap_or("local").to_string(),
        How::Ty(e) => b.how_ty.get(&e).copied().unwrap_or("new").to_string(),
        How::ExtOn => "extension on it, receiver type unknown".to_string(),
        How::Other => "receiver rules".to_string(),
    };
    // Go: a method value on a line with a listed call of the name is that call's row.
    let line_of = |&(fi, ci): &(usize, usize)| -> Option<(usize, usize)> {
        let f = files.get(fi)?.0;
        let c = f
            .calls
            .get(ci)
            .or_else(|| f.method_refs.get(ci - f.calls.len()))?;
        Some((fi, c.line))
    };
    let call_lines: HashSet<(usize, usize)> = (hits.iter())
        .filter(|h| !b.i.ref_site.contains(&h.0))
        .filter_map(|h| sites.get(h.0 as usize).and_then(line_of))
        .collect();
    let out = (hits.into_iter())
        .filter_map(|(c, l, x, how)| {
            let &(fi, ci) = sites.get(c as usize)?;
            let reason = match (only.is_some(), l) {
                (false, _) => "receiver rules".to_string(),
                (true, 2) if owner.is_empty() => "unresolved receiver".to_string(),
                (true, 2) => super::UNKNOWN_RECEIVER.to_string(),
                // Go: `Site{}` constructs the type it names.
                (true, _) if x == consts.empty && b.i.go_new.contains(&c) => "new".to_string(),
                (true, _) if x == consts.empty => "direct call".to_string(),
                (true, 1) => format!("{} via hierarchy ({})", shown(x), how_text(how)),
                (true, _) => format!("{} ({})", shown(x), how_text(how)),
            };
            if !b.i.ref_site.contains(&c) {
                return Some((fi, ci, label(l), reason));
            }
            if call_lines.contains(&line_of(&(fi, ci))?) {
                return None;
            }
            let f = files.get(fi)?.0;
            let r = f.method_refs.get(ci - f.calls.len())?;
            // `handlers.List`: a function of an imported package.
            let pkg = match &r.receiver {
                Some(ReceiverExpr::Ident(p)) if matches!(how, How::Static) => {
                    f.imports.iter().any(|i| i.local_name == *p).then_some(p)
                }
                _ => None,
            };
            let reason = match pkg {
                Some(p) => format!("function ref: {p}"),
                None if x == consts.empty => "function ref".to_string(),
                None => format!("method ref: {reason}"),
            };
            Some((fi, ci, label(l), reason))
        })
        .collect();
    let names = |v: Vec<Id>| -> Vec<String> {
        (v.into_iter())
            .filter_map(|w| strs.get(w as usize))
            .map(|w| w.to_string())
            .collect()
    };
    (out, names(wants), names(aliases), unresolved)
}

/// Dart: what `Runs(t, _)` holds (see `solve`), `t` reached at `depth` up the heritage.
fn dart_runs(
    t: Id,
    her: &HashMap<Id, (Vec<Id>, Vec<Id>)>,
    supers: &Relation<(Id, Id)>,
    defines: &dyn Fn(Id) -> bool,
    depth: u8,
) -> Vec<Id> {
    if defines(t) {
        return vec![t];
    }
    if depth > 32 {
        return Vec::new();
    }
    let up: Vec<Id> = match her.get(&t) {
        Some((bases, mixins)) => match mixins.iter().rev().find(|&&y| defines(y)) {
            Some(&y) => return vec![y],
            None => bases.clone(),
        },
        None => get(supers, t).collect(),
    };
    (up.into_iter())
        .flat_map(|b| dart_runs(b, her, supers, defines, depth + 1))
        .collect()
}

/// Whether the call at `at` is written on `static_cast<D*>(this)` (or `<D&>(*this)`), as a
/// C++ class template calls its derived class (CRTP).
fn crtp_call(src: &str, at: usize, name: &str) -> bool {
    let rest = src.get(at..).unwrap_or("");
    rest.find(name).is_some_and(|i| {
        let before = src.get(..at + i).unwrap_or("").trim_end();
        let on = (before
            .strip_suffix("->")
            .or_else(|| before.strip_suffix('.')))
        .unwrap_or("");
        let cast = (on.trim_end().strip_suffix("(this)"))
            .or_else(|| on.trim_end().strip_suffix("(*this)"))
            .unwrap_or("");
        // The `<..>` right before `(this)` is the cast's, not another template's after it.
        (cast.rsplit_once("static_cast<"))
            .is_some_and(|(_, t)| t.ends_with('>') && !t.contains(['(', ')', ';', '{', '}']))
    })
}

/// The class a C++ cast names when the call at `at` is written on it:
/// `static_cast<const T*>(e)->m(` gives `T`; a qualified or template type gives none.
fn cxx_cast<'s>(src: &'s str, at: usize, name: &str) -> Option<&'s str> {
    let i = src.get(at..)?.find(name)?;
    let before = src.get(..at + i)?.trim_end();
    let on = before
        .strip_suffix("->")
        .or_else(|| before.strip_suffix('.'))?;
    let on = on.trim_end().strip_suffix(')')?;
    // The cast's operand: back to its matching `(`.
    let mut depth = 1;
    let open = on.char_indices().rev().find_map(|(j, ch)| {
        depth += match ch {
            ')' => 1,
            '(' => -1,
            _ => 0,
        };
        (depth == 0).then_some(j)
    })?;
    let head = on[..open].trim_end().strip_suffix('>')?;
    let (kind, t) = head.rsplit_once('<')?;
    let kind = kind.trim_end();
    let cast = [
        "static_cast",
        "const_cast",
        "dynamic_cast",
        "reinterpret_cast",
    ];
    if !cast.iter().any(|c| kind.ends_with(c)) {
        return None;
    }
    let t = t
        .trim()
        .trim_start_matches("const ")
        .trim_end_matches(['*', '&', ' ']);
    let t = t.trim().strip_suffix(" const").unwrap_or(t.trim());
    (!t.is_empty() && t.chars().all(|c| c.is_alphanumeric() || c == '_')).then_some(t)
}

/// Whether the call at `at` is written after `::`: a path names its scope, never `this`.
fn qualified_call(src: &str, at: usize, name: &str, cxx: bool) -> bool {
    let rest = src.get(at..).unwrap_or("");
    called_at(rest, name, cxx)
        .is_some_and(|i| src.get(..at + i).unwrap_or("").trim_end().ends_with("::"))
}

/// Where in `rest`, a call's text, its called `name` is written. C++ skips a qualified receiver
/// that merely contains the name (`Reg::sendq->send(`); other languages take the first.
fn called_at(rest: &str, name: &str, cxx: bool) -> Option<usize> {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let called = |&(i, _): &(usize, &str)| {
        let after = rest.get(i + name.len()..).unwrap_or("");
        !(rest.get(..i).unwrap_or("").chars().next_back()).is_some_and(ident)
            && after.trim_start().starts_with(['(', '<'])
    };
    let first = rest.find(name);
    match cxx {
        true => (rest.match_indices(name).find(called).map(|(i, _)| i)).or(first),
        false => first,
    }
}

/// Whether the call at `at` is written through a module path (`util::save(`), not on a value
/// or a type (`Repo::save(`).
fn path_call(src: &str, at: usize, name: &str) -> bool {
    let rest = src.get(at..).unwrap_or("");
    // A call in a macro's arguments starts at its name, any other at its path.
    rest.find(name).is_some_and(|i| {
        let before = src.get(..at + i).unwrap_or("").trim_end();
        let q = before.strip_suffix("::").unwrap_or("");
        let q = q
            .get(
                q.rfind(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
                    .map_or(0, |j| j + 1)..,
            )
            .unwrap_or("");
        let last = q.rsplit("::").next().unwrap_or("");
        last.starts_with(|c: char| c.is_ascii_lowercase()) && !q.ends_with('>')
    })
}

struct Consts {
    o: Id,
    /// The queried owner's names: `o` and its pinned forms (rules-only mode).
    os: Vec<Id>,
    /// `Owner@_any`: the owner's name where a file does not say which twin it means.
    any: Option<Id>,
    /// `Undecided(a, v)`: `Name@_any` may be any twin `Name@home`.
    undecided: Vec<(Id, Id)>,
    m: Id,
    empty: Id,
    passthrough: HashSet<Id>,
    elem_methods: HashSet<Id>,
    f1: bool,
    f2: bool,
    f3: bool,
    f4: bool,
    /// C++ in the rules-only mode (see [`Flags`]).
    f5: bool,
    /// The rules decide every call of the name (pins, reasons, unique receiver types).
    only: bool,
    /// Calls written through a path (`util::save(`).
    path_calls: HashSet<Id>,
    /// Calls written after `::` (`util::save(`, `::save(`, `Repo::save(`).
    qual_calls: HashSet<Id>,
    /// C++: calls written after `.`, on the value itself (`p.reset(`), not on what it points
    /// to (`p->reset(`).
    dot_calls: HashSet<Id>,
    /// A bare name's query (rules-only): the names of its definitions' owners, and whether one
    /// definition is a free function.
    bare: Option<(HashSet<Id>, bool)>,
    /// Built-in receiver types (`str`, `String`) the repository declares no type of, so no
    /// repository method is called on them.
    builtin: HashSet<Id>,
    /// `HomeMod(fi, n)`: in file `fi`, the name `n` names the home's module.
    home_mods: HashSet<(Id, Id)>,
    /// `RepoModule(fi, n)`: in file `fi`, the name `n` names a module of the repository.
    repo_mods: HashSet<(Id, Id)>,
    /// The query named the free function's file; `Elsewhere(fi)`: files calling their own.
    home: bool,
    elsewhere: HashSet<Id>,
    /// Go in the rules-only mode; the owner's name pinned outside (`Reader@_lib`); the
    /// package directory of the query's named file.
    go: bool,
    lib_o: Option<Id>,
    fn_dirs: Vec<Id>,
    /// Dart in the rules-only mode (`fn_dirs` holds the function's libraries); `LexOpen(c)`.
    dart: bool,
    lex_open: HashSet<Id>,
    /// Dart: a collection's element getters; the map methods whose closure takes a key and a
    /// value.
    elem_fields: HashSet<Id>,
    pair_methods: HashSet<Id>,
}

/// The string functions as relations over every interned string, closed under themselves
/// (`elem(elem(t))`, `head(targ(t, i))`).
struct Funcs {
    head: Relation<(Id, Id)>,
    head_pair: ByPair<()>,
    targ: Relation<((Id, usize), Id)>,
    elem: Relation<(Id, Id)>,
    held: Relation<(Id, Id)>,
    key: Relation<(Id, Id)>,
    /// Go: `ret(t)`, what a call of a value of function type `t` gives.
    ret: Relation<(Id, Id)>,
    self_head: Relation<(Id, ())>,
    type_name: HashSet<Id>,
    /// C++: a smart pointer's or optional's own name (`unique_ptr<T>` gives `unique_ptr`),
    /// which `head` sees through to `T`.
    wrapper: Relation<(Id, Id)>,
}

impl Funcs {
    fn new(s: &mut Strings, cxx: bool) -> Self {
        let (mut head_v, mut targ_v, mut elem_v, mut held_v, mut type_name) = (
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            HashSet::new(),
        );
        let (mut wrapper_v, mut key_v, mut ret_v) = (Vec::new(), Vec::new(), Vec::new());
        let mut i = 0;
        while let Some(t) = s.strs.get(i).cloned() {
            let id = i as Id;
            let w = Some(base_name(&t))
                .filter(|w| cxx && CXX_WRAPPERS.contains(w))
                .map(str::to_string);
            // A borrowed text's parts borrow the facts too; an owned (pinned) one's are copied.
            let (h, el, args, hv, kv, rv) = match t {
                Cow::Borrowed(b) => {
                    let (h, el, args, hv, kv, rv) = parts(b, cxx);
                    (
                        Cow::Borrowed(h),
                        el.map(Cow::Borrowed),
                        args.into_iter().map(Cow::Borrowed).collect(),
                        hv.map(Cow::Borrowed),
                        kv.map(Cow::Borrowed),
                        rv.map(Cow::Borrowed),
                    )
                }
                Cow::Owned(o) => {
                    let (h, el, args, hv, kv, rv) = parts(&o, cxx);
                    let own = |x: &str| Cow::Owned(x.to_string());
                    (
                        own(h),
                        el.map(own),
                        args.into_iter().map(own).collect::<Vec<_>>(),
                        hv.map(own),
                        kv.map(own),
                        rv.map(own),
                    )
                }
            };
            if h.starts_with(|c: char| c.is_ascii_uppercase()) {
                type_name.insert(id);
            }
            if let Some(w) = w {
                wrapper_v.push((id, s.cow(Cow::Owned(w))));
            }
            head_v.push((id, s.cow(h)));
            if let Some(el) = el {
                elem_v.push((id, s.cow(el)));
            }
            if let Some(hv) = hv {
                held_v.push((id, s.cow(hv)));
            }
            if let Some(kv) = kv {
                key_v.push((id, s.cow(kv)));
            }
            if let Some(rv) = rv {
                ret_v.push((id, s.cow(rv)));
            }
            for (j, a) in args.into_iter().enumerate() {
                targ_v.push(((id, j), s.cow(a)));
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
            head,
            targ: Relation::from_vec(targ_v),
            elem: Relation::from_vec(elem_v),
            held: Relation::from_vec(held_v),
            key: Relation::from_vec(key_v),
            ret: Relation::from_vec(ret_v),
            type_name,
            wrapper: Relation::from_vec(wrapper_v),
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
fn solve(inp: &Input, f: &Funcs, k: &Consts) -> (Vec<Ruled>, Vec<Id>, Vec<Id>, usize) {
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
    // Defines(o, m) <- Method(o, m, _, s), !ExtSym(s), !Static(s).    (an extension's member is
    //     no override; a static one no instance member)
    let defines: Relation<(Id, Id)> = Relation::from_iter(
        (inp.method.iter())
            .filter(|&&(_, _, _, s)| !inp.ext_sym.contains(&s) && !inp.static_sym.contains(&s))
            .map(|&(o, m, _, _)| (o, m)),
    );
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
    // An undecided twin has the members of every twin of its name.
    // Super(a, v) <- Undecided(a, v).
    supers.extend(k.undecided.iter().copied());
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
    // Rules-only: an impl's own method overrides the trait's default.
    // MethodOf(t, m, r, s) <- Flag(only), Sub(t, tr), Method(tr, m, r, s), !Defines(t, m).
    let method_of: Relation<(Id, Id, Id, Id)> = Relation::from_iter(
        inp.method.iter().copied().chain(
            Relation::from_join(&sub_by_s, &method_by_o, |_, &t, &(mm, r, s)| (t, mm, r, s))
                .iter()
                .copied()
                .filter(|&(t, mm, _, _)| !k.only || !set(&defines, (t, mm))),
        ),
    );

    // ---- Demand (magic set): type only the receivers of calls named like the query.
    // Need(e) <- Query(_, m), Call(c, m), CallRecv(c, e).    (every listed call is named `m`)
    // Need(b) <- Need(e), EField(e, b, _).
    // Need(b) <- Need(e), ECall(e, b, _).
    // Need(b) <- Need(e), ECb(e, b, _, _, _).
    // Need(b) <- Need(e), EElem(e, b).
    // Need(b) <- Need(e), EKey(e, b).
    // Need(b) <- Need(e), EAlt(e, b).
    // Need(p) <- Need(e), Promote(e, _, p).
    // Need(v) <- Need(e), Bound(e, v).
    // Need(v) <- Need(e), EField(e, _, f), FieldInit(_, f, v).
    // Need(v) <- Need(e), EName(e, n), FieldInit(_, n, v).
    // Need(v) <- Need(e), ECall(e, _, m), RetVal(m, _, v).
    // Need(v) <- Need(e), ECallFree(e, m), RetVal(m, _, v).
    // Need(v) <- Flag(go), Need(e), ECallVal(e, v).
    // `util::is_cross()`: a lowercase name that is no local, parameter or field is a module path.
    // ModPath(e) <- EName(e, n), !HasLocal(e), !ParamHit(e), !HasField(e), (!is_type_name(n)).
    // Go: a type name is a declared type's (a package's variables are capitalised too), a
    // module path an import of the module's package.
    // TypeName(n) <- Flag(go), TypeDecl(n).
    // ModPath(e) <- Flag(go), PkgRef(e, _), !HasLocal(e), !ParamHit(e).
    let type_decl: Relation<Id> = Relation::from_iter(inp.type_decl.iter().copied());
    let is_type_name = |n: Id| match k.go {
        true => set(&type_decl, n),
        false => f.type_name.contains(&n),
    };
    // TyName(e, p) <- EPin(e, p).
    // TyName(e, n) <- EName(e, n), !EPin(e, _).
    let ty_name = |e: Id, n: Id| inp.e_pin.get(&e).copied().unwrap_or(n);
    let bare_name = |e: Id| !set(&has_local, e) && !set(&param_hit, e) && !set(&has_field, e);
    let pkg_ref: Relation<(Id, Id)> =
        Relation::from_iter((inp.pkg_ref.iter()).copied().filter(|&(e, _)| bare_name(e)));
    // Dart: a module path is an import's prefix.
    // ModPath(e) <- Flag(dart), PkgRef(e, _), !HasLocal(e), !ParamHit(e), !HasField(e).
    let mod_path: Relation<Id> = match k.go || k.dart {
        true => Relation::from_iter(pkg_ref.iter().map(|&(e, _)| e)),
        false => Relation::from_iter(
            inp.e_name
                .iter()
                .filter(|&&(e, n)| bare_name(e) && !is_type_name(n))
                .map(|&(e, _)| e),
        ),
    };
    // Go: a package's variable, named bare in any of its files or through the package's import.
    // PkgVal(e, v) <- Flag(go), EName(e, n), !HasLocal(e), !ParamHit(e), !PkgRef(e, _), EFile(e, fi),
    //     FileDir(fi, d), PkgVar(d, n, v).
    // PkgVal(e, v) <- Flag(go), EName(e, n), !HasLocal(e), !ParamHit(e), !PkgRef(e, _), EFile(e, fi),
    //     FileDir(fi, l), !PkgVar(l, n, _), Sees(fi, d), PkgVar(d, n, v).
    // PkgVal(e, v) <- Flag(go), EField(e, b, f), PkgRef(b, d), PkgVar(d, f, v).
    // Dart: a library's top-level variable, named bare in a file seeing the library or
    // through a prefix.
    // PkgVal(e, v) <- Flag(dart), EName(e, n), !HasLocal(e), !ParamHit(e), !HasField(e),
    //     !PkgRef(e, _), EFile(e, fi), Sees(fi, d), PkgVar(d, n, v).
    let sees: Relation<(Id, Id)> = Relation::from_iter(inp.sees.iter().copied());
    let mut pkg_val: Vec<(Id, Id)> = Vec::new();
    if k.go || k.dart {
        let vars: ByPair<Id> =
            Relation::from_iter(inp.pkg_var.iter().map(|&(d, n, v)| ((d, n), v)));
        let dirs_of = |e: Id, n: Id| -> Vec<Id> {
            let Some(&fi) = inp.e_file.get(e as usize) else {
                return Vec::new();
            };
            let own = inp.file_dir.get(fi as usize).copied();
            match k.dart {
                true => get(&sees, fi).collect(),
                false if own.is_some_and(|d| get(&vars, (d, n)).next().is_some()) => {
                    own.into_iter().collect()
                }
                false => get(&sees, fi).collect(),
            }
        };
        for &(e, n) in inp.e_name.iter() {
            if bare_name(e) && get(&pkg_ref, e).next().is_none() {
                for d in dirs_of(e, n) {
                    pkg_val.extend(get(&vars, (d, n)).map(|v| (e, v)));
                }
            }
        }
        for &(e, b, fl) in inp.e_field.iter() {
            for d in get(&pkg_ref, b) {
                pkg_val.extend(get(&vars, (d, fl)).map(|v| (e, v)));
            }
        }
    }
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
            .chain(inp.e_cb.iter().map(|&(e, b, ..)| (e, b)))
            .chain(inp.e_elem.iter().copied())
            .chain(inp.e_key.iter().copied())
            .chain(inp.e_call_val.iter().copied())
            .chain(inp.e_alt.iter().copied())
            .chain(inp.e_arg.iter().map(|&(e, _, x)| (e, x)))
            .chain(inp.promote.iter().map(|&(e, _, p)| (e, p)))
            .chain(bound.iter().copied())
            .chain(pkg_val.iter().copied())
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

    // ---- Expression types.
    let param_by_sn: ByPair<Id> =
        Relation::from_iter(inp.param.iter().map(|&(s, n, t)| ((s, n), t)));
    let fn_def: Relation<(Id, Id)> = Relation::from_iter(inp.fn_def.iter().copied());
    let fn_ret = |mm: Id| get(&fn_def, mm).filter(|&r| r != k.empty);
    // Go: a function or conversion of one package, the call's own or an import's.
    let fn_in: ByPair<Id> = Relation::from_iter(inp.fn_in.iter().map(|&(d, mm, r)| ((d, mm), r)));
    let gen_ret: Relation<((Id, Id), (usize, u8))> =
        Relation::from_iter(inp.gen_ret.iter().map(|&(d, mm, i, kd)| ((d, mm), (i, kd))));
    let e_arg: Relation<((Id, usize), Id)> =
        Relation::from_iter(inp.e_arg.iter().map(|&(e, i, x)| ((e, i), x)));
    // (kind, argument, call) of each generic call whose result is its argument's type, read
    // as itself, element or key.
    let mut bind: Vec<(u8, Id, Id)> = Vec::new();
    let fn_in_ret = |d: Id, mm: Id| get(&fn_in, (d, mm)).filter(|&r| r != k.empty);
    let file_dir_of = |e: Id| {
        let fi = inp.e_file.get(e as usize)?;
        inp.file_dir.get(*fi as usize).copied()
    };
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
        // ExprType(e, t) <- Need(e), EName(e, _), TyName(e, t), !HasLocal(e), !ParamHit(e),
        //     !HasField(e), (is_type_name(t)).
        let t = ty_name(e, n);
        if bare_name(e) && is_type_name(t) {
            seeds.push((e, t));
        }
    }
    // Go: `g()` of a local or parameter `g` calls its value (below), no function.
    // ValCall(e) <- Flag(go), ECallVal(e, v), (HasLocal(v) or ParamHit(v)).
    let val_call: HashSet<Id> = (inp.e_call_val.iter())
        .filter(|&&(_, v)| set(&has_local, v) || set(&param_hit, v))
        .map(|&(e, _)| e)
        .collect();
    for &(e, mm) in inp.e_call_free.iter().filter(|(e, _)| needed(e)) {
        // Go: `f()` is its own package's function (or conversion), else a dot import's.
        // ExprType(e, r) <- Flag(go), Need(e), ECallFree(e, m), !ValCall(e), EFile(e, fi),
        //     FileDir(fi, d), FnIn(d, m, r), (!r.is_empty()).
        // ExprType(e, r) <- Flag(go), Need(e), ECallFree(e, m), !ValCall(e), EFile(e, fi),
        //     FileDir(fi, l), !FnIn(l, m, _), Sees(fi, d), FnIn(d, m, r), (!r.is_empty()).
        if k.go {
            if val_call.contains(&e) {
                continue;
            }
            let own = file_dir_of(e).filter(|&d| get(&fn_in, (d, mm)).next().is_some());
            let fi = inp
                .e_file
                .get(e as usize)
                .copied()
                .filter(|_| own.is_none());
            let ds = own
                .into_iter()
                .chain(fi.into_iter().flat_map(|fi| get(&sees, fi)));
            let ds: Vec<Id> = ds.collect();
            seeds.extend(ds.iter().flat_map(|&d| fn_in_ret(d, mm)).map(|r| (e, r)));
            // Bind(e, x, k) <- Flag(go), Need(e), ECallFree(e, m), (its package d as for FnIn),
            //     GenRet(d, m, i, k), EArg(e, i, x).
            for &d in &ds {
                for (i, kd) in get(&gen_ret, (d, mm)) {
                    bind.extend(get(&e_arg, (e, i)).map(|x| (kd, x, e)));
                }
            }
            continue;
        }
        // Dart: `f()`, `Foo()` is a function or class of a library the file sees; with none,
        // any declaration of the name (a library no loaded file answers).
        // ExprType(e, r) <- Flag(dart), Need(e), ECallFree(e, m), EFile(e, fi), Sees(fi, d),
        //     FnIn(d, m, r), (!r.is_empty()).
        if k.dart {
            let fi = inp.e_file.get(e as usize).copied();
            let rs: Vec<Id> = (fi.into_iter().flat_map(|fi| get(&sees, fi)))
                .flat_map(|d| fn_in_ret(d, mm))
                .collect();
            if !rs.is_empty() {
                seeds.extend(rs.into_iter().map(|r| (e, r)));
                continue;
            }
        }
        // ExprType(e, r) <- Need(e), ECallFree(e, m), FnDef(m, r), (!r.is_empty()).
        seeds.extend(fn_ret(mm).map(|r| (e, r)));
        // `Foo()` constructs in Python, Kotlin, Swift, Scala.
        // ExprType(e, m) <- Need(e), ECallFree(e, m), TypeDecl(m).
        if set(&type_decl, mm) {
            seeds.push((e, mm));
        }
        // C++: a bare call in a method is `this->m()`, the class's own or inherited method.
        // ExprType(e, r) <- Flag(5), Need(e), ECallFree(e, m), EAt(e, s, _), SymOwner(s, o),
        //     MethodOf(o, m, r, _), (!r.is_empty()).
        if k.f5
            && let Some(&(s, _)) = e_at.get(&e)
        {
            for ow in owner_of(s) {
                let rs = (method_of.iter())
                    .filter(|&&(t, m2, r, _)| t == ow && m2 == mm && r != k.empty);
                seeds.extend(rs.map(|&(_, _, r, _)| (e, r)));
            }
        }
    }
    // A closure's parameter typed by the callee's callback parameter (`F: Fn(&Order)`).
    // ExprType(e, t) <- Need(e), ECbFree(e, m, i, j), FnSym(m, s), CbArg(s, i, j, t).
    let fn_sym: Relation<(Id, Id)> = Relation::from_iter(inp.fn_sym.iter().copied());
    let cb_arg: Relation<((Id, usize, usize), Id)> =
        Relation::from_iter(inp.cb_arg.iter().map(|&(s, i, j, t)| ((s, i, j), t)));
    for &(e, mm, i, j) in inp.e_cb_free.iter().filter(|(e, ..)| needed(e)) {
        for s in get(&fn_sym, mm) {
            seeds.extend(get(&cb_arg, (s, i, j)).map(|t| (e, t)));
        }
    }
    // `service.New()`, `utils.load()`: a function called through a module or package name.
    // ExprType(e, r) <- Need(e), ECall(e, b, m), ModPath(b), FnDef(m, r), (!r.is_empty()).
    // Go: `pkg.New()`, `pkg.T(x)`: the function or conversion of the imported package.
    // ExprType(e, r) <- Flag(go), Need(e), ECall(e, b, m), PkgRef(b, d), FnIn(d, m, r),
    //     (!r.is_empty()).
    for &(e, b, mm) in inp.e_call.iter().filter(|(e, _, _)| needed(e)) {
        if k.go || k.dart {
            seeds.extend(
                get(&pkg_ref, b)
                    .flat_map(|d| fn_in_ret(d, mm))
                    .map(|r| (e, r)),
            );
            // Bind(e, x, k) <- Flag(go), Need(e), ECall(e, b, m), PkgRef(b, d), GenRet(d, m, i, k),
            //     EArg(e, i, x).
            for d in get(&pkg_ref, b).filter(|_| k.go) {
                for (i, kd) in get(&gen_ret, (d, mm)) {
                    bind.extend(get(&e_arg, (e, i)).map(|x| (kd, x, e)));
                }
            }
        } else if set(&mod_path, b) {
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
    let need_pkg_val: Relation<(Id, Id)> = Relation::from_iter(
        (pkg_val.iter())
            .filter(|(e, _)| needed(e))
            .map(|&(e, v)| (v, e)),
    );
    let need_call_val: Relation<(Id, Id)> = Relation::from_iter(
        (inp.e_call_val.iter())
            .filter(|(e, _)| needed(e))
            .map(|&(e, v)| (v, e)),
    );
    let need_alt: Relation<(Id, Id)> = Relation::from_iter(
        inp.e_alt
            .iter()
            .filter(|(e, _)| needed(e))
            .map(|&(e, x)| (x, e))
            .chain(bind.iter().filter(|b| b.0 == 0).map(|&(_, x, e)| (x, e))),
    );
    let need_promote: Relation<(Id, (Id, Id))> = Relation::from_iter(
        (inp.promote.iter())
            .filter(|(e, _, _)| needed(e))
            .map(|&(e, t, p)| (p, (e, t))),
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
            .map(|&(e, b)| (b, e))
            .chain(bind.iter().filter(|b| b.0 == 1).map(|&(_, x, e)| (x, e))),
    );
    let need_key: Relation<(Id, Id)> = Relation::from_iter(
        inp.e_key
            .iter()
            .filter(|(e, _)| needed(e))
            .map(|&(e, b)| (b, e))
            .chain(bind.iter().filter(|b| b.0 == 2).map(|&(_, x, e)| (x, e))),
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

    let need_cb: Relation<(Id, (Id, Id, usize, usize))> = Relation::from_iter(
        (inp.e_cb.iter())
            .filter(|(e, ..)| needed(e))
            .map(|&(e, b, mm, i, j)| (b, (e, mm, i, j))),
    );
    let method_sym: ByPair<Id> =
        Relation::from_iter(method_of.iter().map(|&(h, mm, _, s)| ((h, mm), s)));
    let self_heads: Relation<Id> = Relation::from_iter(f.self_head.iter().map(|&(t, ())| t));
    // Dart: types of a declared type, whose members are its own; outside ones of two type
    // arguments (a map's key and value).
    let declared_t: Relation<Id> = Relation::from_iter(
        (f.head.iter())
            .filter(|&&(_, h)| set(&type_decl, h))
            .map(|&(t, _)| t),
    );
    let pairs: Relation<(Id, ())> = Relation::from_iter(
        (f.targ.iter())
            .filter(|&&((t, i), _)| i == 1 && !set(&declared_t, t))
            .filter(|&&((t, _), _)| get(&f.targ, (t, 2)).next().is_none())
            .map(|&((t, _), _)| (t, ())),
    );
    let need_elem_field: Relation<(Id, Id)> = Relation::from_iter(
        (inp.e_field.iter())
            .filter(|&&(e, _, fl)| k.dart && needed(&e) && k.elem_fields.contains(&fl))
            .map(|&(e, b, _)| (b, e)),
    );
    let need_cb_pair: Relation<(Id, (Id, usize))> = Relation::from_iter(
        (inp.e_cb.iter())
            .filter(|&&(e, _, mm, ..)| k.dart && needed(&e) && k.pair_methods.contains(&mm))
            .map(|&(e, b, _, _, j)| (b, (e, j))),
    );
    let mut it = Iteration::new();
    let et = it.variable::<(Id, Id)>("expr_type");
    let et_by_t = it.variable::<(Id, Id)>("expr_type_by_type");
    let field_at = it.variable::<(Id, (Id, Id))>("field_of_type");
    let field_at_h = it.variable::<((Id, Id), (Id, Id))>("field_of_head");
    let field_tp_at = it.variable::<((Id, usize), Id)>("field_type_param");
    let field_v_at = it.variable::<(Id, Id)>("field_value");
    let elem_at = it.variable::<(Id, Id)>("element_of_type");
    let key_at = it.variable::<(Id, Id)>("key_of_type");
    let call_val_at = it.variable::<(Id, Id)>("call_of_value_type");
    let (elem_h, key_h) = (it.variable("element_of_head"), it.variable("key_of_head"));
    let (elem_u, key_u) = (it.variable("element_of_under"), it.variable("key_of_under"));
    let under: Relation<(Id, Id)> = Relation::from_iter(inp.under.iter().copied());
    let elem_call_at = it.variable::<(Id, Id)>("element_call_of_type");
    let unheld_at = it.variable::<(Id, Id)>("element_of_unheld_type");
    let held_keys: Relation<Id> = Relation::from_iter(f.held.iter().map(|&(t, _)| t));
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
    let cb_at = it.variable::<(Id, (Id, Id, usize, usize))>("callback_on_type");
    let cb_at_h = it.variable::<((Id, Id), (Id, usize, usize))>("callback_on_head");
    let cb_sym = it.variable::<((Id, usize, usize), Id)>("callback_of_method");
    let elem_field_at = it.variable::<(Id, Id)>("element_getter_of_type");
    let elem_field_out = it.variable::<(Id, Id)>("element_getter_of_outside_type");
    let pair_at = it.variable::<(Id, (Id, usize))>("pair_callback_on_type");
    let pair_arg = it.variable::<((Id, usize), Id)>("pair_callback_type_arg");
    et.extend(seeds);
    while it.changed() {
        // ExprType(e, t) <- Need(e), Bound(e, v), ExprType(v, t).
        et.from_join(&et, &need_bound, |_, &t, &e| (e, t));
        // ExprType(e, t) <- Need(e), HasField(e), EName(e, n), EAt(e, s, _), SymOwner(s, o),
        //     FieldV(o, n, v), ExprType(v, t).
        et.from_join(&et, &need_field_v, |_, &t, &e| (e, t));
        // ExprType(e, t) <- Need(e), EAlt(e, x), ExprType(x, t).
        et.from_join(&et, &need_alt, |_, &t, &e| (e, t));
        // Dart promotes only to a subtype; else, or undecided, the variable keeps its type.
        // ExprType(e, t) <- Need(e), Promote(e, t, p), ExprType(p, d),
        //     (head(t) == head(d) or Sub(head(t), head(d))).
        // ExprType(e, d) <- Need(e), Promote(e, t, p), ExprType(p, d), !(head(t) == head(d) or
        //     Sub(head(t), head(d))).
        et.from_join(&et, &need_promote, |_, &d, &(e, t)| {
            let (ht, hd) = (get(&f.head, t).next(), get(&f.head, d).next());
            let promotes = ht.zip(hd).is_some_and(|(a, b)| a == b || set(&sub, (a, b)));
            (e, if promotes { t } else { d })
        });
        // ExprType(e, t) <- Flag(go), Need(e), PkgVal(e, v), ExprType(v, t).
        et.from_join(&et, &need_pkg_val, |_, &t, &e| (e, t));
        // ExprType(e, r) <- Flag(go), Need(e), ECallVal(e, v), ExprType(v, t),
        //     let Some(r) = ret(t).
        call_val_at.from_join(&et, &need_call_val, |_, &t, &e| (t, e));
        et.from_join(&call_val_at, &f.ret, |_, &e, &r| (e, r));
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
        // ExprType(e, el) <- Need(e), EElem(e, b), ExprType(b, t), let Some(el) = elem(t),
        //     (!Flag(only) or held(t).is_none()).
        // Rules-only: a closure of an `Option` or `Result` takes the value it holds.
        // ExprType(e, v) <- Flag(only), Need(e), EElem(e, b), ExprType(b, t), let Some(v) = held(t).
        elem_at.from_join(&et, &need_elem, |_, &t, &e| (t, e));
        match k.only {
            true => {
                unheld_at.from_antijoin(&elem_at, &held_keys, |&t, &e| (t, e));
                et.from_join(&unheld_at, &f.elem, |_, &e, &el| (e, el));
                et.from_join(&elem_at, &f.held, |_, &e, &v| (e, v));
            }
            false => et.from_join(&elem_at, &f.elem, |_, &e, &el| (e, el)),
        }
        // ExprType(e, kt) <- Flag(go), Need(e), EKey(e, b), ExprType(b, t), let Some(kt) = key(t).
        key_at.from_join(&et, &need_key, |_, &t, &e| (t, e));
        et.from_join(&key_at, &f.key, |_, &e, &kt| (e, kt));
        // A defined collection type indexes and ranges as the type it is made of.
        // ExprType(e, el) <- Flag(go), Need(e), EElem(e, b), ExprType(b, t), let h = head(t),
        //     Under(h, u), let Some(el) = elem(u).
        // ExprType(e, kt) <- Flag(go), Need(e), EKey(e, b), ExprType(b, t), let h = head(t),
        //     Under(h, u), let Some(kt) = key(u).
        elem_h.from_join(&elem_at, &f.head, |_, &e, &h| (h, e));
        elem_u.from_join(&elem_h, &under, |_, &e, &u| (u, e));
        et.from_join(&elem_u, &f.elem, |_, &e, &el| (e, el));
        key_h.from_join(&key_at, &f.head, |_, &e, &h| (h, e));
        key_u.from_join(&key_h, &under, |_, &e, &u| (u, e));
        et.from_join(&key_u, &f.key, |_, &e, &kt| (e, kt));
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
        // ExprType(e, t) <- Need(e), ECb(e, b, m, i, j), ExprType(b, bt), let h = head(bt),
        //     MethodOf(h, m, _, s), CbArg(s, i, j, t).
        cb_at.from_join(&et, &need_cb, |_, &t, &x| (t, x));
        cb_at_h.from_join(&cb_at, &f.head, |_, &(e, mm, i, j), &h| {
            ((h, mm), (e, i, j))
        });
        cb_sym.from_join(&cb_at_h, &method_sym, |_, &(e, i, j), &s| ((s, i, j), e));
        et.from_join(&cb_sym, &cb_arg, |_, &e, &t| (e, t));
        // Dart: `xs.first` (`.last`, `.single`) of an outside collection is an element.
        // ExprType(e, el) <- Flag(dart), Need(e), EField(e, b, f), ElemField(f), ExprType(b, t),
        //     !TypeDecl(head(t)), let Some(el) = elem(t).
        elem_field_at.from_join(&et, &need_elem_field, |_, &t, &e| (t, e));
        elem_field_out.from_antijoin(&elem_field_at, &declared_t, |&t, &e| (t, e));
        et.from_join(&elem_field_out, &f.elem, |_, &e, &el| (e, el));
        // Dart: `m.forEach((k, v) => ..)` on an outside type of two type arguments takes them.
        // ExprType(e, a) <- Flag(dart), Need(e), ECb(e, b, m, _, j), PairMethod(m),
        //     ExprType(b, t), !TypeDecl(head(t)), (targ(t, 1).is_some()), (targ(t, 2).is_none()),
        //     let Some(a) = targ(t, j).
        pair_at.from_join(&et, &need_cb_pair, |_, &t, &x| (t, x));
        pair_arg.from_join(&pair_at, &pairs, |&t, &(e, j), _| ((t, j), e));
        et.from_join(&pair_arg, &f.targ, |_, &e, &a| (e, a));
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
    // Rules-only: a name is imported by its own file; otherwise by any.
    // Imported(e, n) <- EName(e, n), EAt(e, s, _), SymTop(s, t), ImportIn(t, n).
    // Imported(e, n) <- EName(e, n), EAt(e, t, _), ImportIn(t, n).
    // Imported(e, n) <- !Flag(only), EName(e, n), ImportIn(_, n).
    let import_in: HashSet<(Id, Id)> = inp.import_in.iter().copied().collect();
    let import_any: HashSet<Id> = inp.import_in.iter().map(|&(_, n)| n).collect();
    let imported = |e: Id, n: Id| match k.only {
        false => import_any.contains(&n),
        true => e_at.get(&e).is_some_and(|&(s, _)| {
            let top = get(&sym_top, s).next().unwrap_or(s);
            import_in.contains(&(top, n))
        }),
    };
    let undeclared_head = |b: Id| get(&expr_head, b).any(|h| !set(&type_decl, h));
    let mut ext_seed: Vec<(Id, ())> = Vec::new();
    // Ext(e) <- !Flag(only), Need(e), ECallFree(e, m), EAt(e, s, _), !LocalName(s, m),
    //     !ParamName(s, m), !FnDef(m, _), !TypeDecl(m).
    // (Rules-only: an unknown function's value is of unknown type, as the hand-written matcher
    // has it: listed when no other type defines the name.)
    let free_ext = inp.e_call_free.iter().filter(|_| !k.only);
    for &(e, mm) in free_ext.filter(|(e, _)| needed(e)) {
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
    // Ext(e) <- Need(e), EName(e, n), !HasLocal(e), !ParamHit(e), !HasField(e), Imported(e, n),
    //     !TypeDecl(n).
    // Go: only an import of a package outside the module.
    // Ext(e) <- Flag(go), Need(e), PkgOut(e), !HasLocal(e), !ParamHit(e).
    for &(e, n) in inp.e_name.iter().filter(|(e, _)| needed(e)) {
        let outside = match k.go || k.dart {
            true => inp.pkg_out.contains(&e),
            false => imported(e, n) && !set(&type_decl, n),
        };
        if bare_name(e) && outside {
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
            // Ext(e) <- Flag(go), Need(e), PkgVal(e, v), Ext(v).    (`var Epoch = time.Unix(0, 0)`)
            ext.from_join(&ext, &need_pkg_val, |_, _, &e| (e, ()));
        }
        Relation::from_iter(ext.complete().iter().map(|&(e, ())| e))
    };

    // ---- The receiver type of each call.
    // RecvTy(c, h) <- Query(_, m), Call(c, m), CallRecv(c, e), ExprType(e, t), let h = head(t),
    //     (!h.is_empty()), !(DotCall(c), Wrapper(t, _)).
    // C++: `p.reset()` on a smart pointer or optional calls its own method, a library type's.
    // RecvTy(c, w) <- Flag(5), DotCall(c), CallRecv(c, e), ExprType(e, t), Wrapper(t, w).
    let recv_by_e: Relation<(Id, Id)> =
        Relation::from_iter(inp.call_recv.iter().map(|&(c, e)| (e, c)));
    let recv_t = Relation::from_join(&recv_by_e, &expr_type, |_, &c, &t| (t, c));
    let mut recv_ty: Vec<(Id, Id)> = Vec::new();
    for &(t, c) in recv_t.iter() {
        match get(&f.wrapper, t)
            .next()
            .filter(|_| k.dot_calls.contains(&c))
        {
            Some(w) => recv_ty.push((c, w)),
            None => recv_ty.extend(get(&f.head, t).filter(|&h| h != k.empty).map(|h| (c, h))),
        }
    }
    // Rust facts drop `v[i]` (`let g = &self.globs[i]`): a receiver typed as a collection may
    // be its element; a repository type's (`Match<&Glob>`) has its own methods.
    // RecvTy(c, h) <- Flag(only), CallRecv(c, e), ExprType(e, t), !TypeDecl(head(t)),
    //     let Some(el) = elem(t), let h = head(el), (!h.is_empty()).
    // Dart writes an element as one (`xs[i]`, `await f`, for-in): not so.
    if k.only && !k.dart {
        let rt = Relation::from_iter(
            (recv_t.iter().copied()).filter(|&(t, _)| !get(&f.head, t).any(|h| set(&type_decl, h))),
        );
        let re = Relation::from_join(&rt, &f.elem, |_, &c, &el| (el, c));
        let rh = Relation::from_join(&re, &f.head, |_, &c, &h| (c, h));
        recv_ty.extend(rh.iter().copied().filter(|&(_, h)| h != k.empty));
    }
    let call_in: Relation<(Id, Id)> = Relation::from_iter(inp.call_in.iter().copied());
    let defines_m = |t: Id| set(&defines, (t, m));
    // Dart: the extractor writes the implicit `this`; a bare call left is a function's.
    if k.f1 && o != k.empty && !k.dart {
        // Implicit `this`: a bare call inside a class calls its own (or an inherited) method.
        // RecvTy(c, t) <- Flag(1), Query(o, m), (!o.is_empty()), Call(c, m), CallBare(c),
        //     CallIn(c, t), !QualCall(c).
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
        for &c in inp.call_bare.iter().filter(|c| !k.qual_calls.contains(c)) {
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
    // C++ CRTP: the template calls each class that derives from it with itself.
    // RecvTy(c, d) <- Flag(5), CrtpCall(c), CallIn(c, b), CrtpOf(b, d).
    let crtp_of: Relation<(Id, Id)> = Relation::from_iter(inp.crtp_of.iter().copied());
    let mut crtp_open = Vec::new();
    for &c in inp.crtp_call.iter().filter(|_| k.f5) {
        let ds: Vec<Id> = get(&call_in, c).flat_map(|b| get(&crtp_of, b)).collect();
        if ds.is_empty() {
            crtp_open.push(c);
        }
        recv_ty.extend(ds.into_iter().map(|d| (c, d)));
    }
    let recv_ty = Relation::from_vec(recv_ty);
    // Typed(c) <- RecvTy(c, _).
    let typed: HashSet<Id> = recv_ty.iter().map(|&(c, _)| c).collect();

    // ---- Hits: 0 exact, 1 hierarchy, 2 unresolved, 3 probable; each with the receiver's head.
    // `Query(o, m)` holds for every name of the queried owner (`k.os`: pinned in the rules-only
    // mode); `Undecided(u)` for the owner's name a file leaves undecided among its twins.
    let mut hits: Vec<(Id, u8, Id)> = Vec::new();
    let recv_of: HashMap<Id, Id> = inp.call_recv.iter().copied().collect();
    let call_bare: HashSet<Id> = inp.call_bare.iter().copied().collect();
    // ---- Go: embedding promotes the embedded type's methods and fields without making a
    // subtype; an interface is satisfied by a method set (the methods a type declares and those
    // its embedded fields promote), as far as the loaded declarations tell.
    // Embeds(t, e) <- Flag(go), Implements(t, e).
    // Reach(t, e) <- Embeds(t, e).
    // Reach(t, e) <- Reach(t, x), Embeds(x, e).
    // MethodSet(t, m) <- Defines(t, m).
    // MethodSet(t, m) <- Reach(t, e), Defines(e, m).
    // Lacks(x, i) <- MethodSet(i, m), !MethodSet(x, m).
    // Sat(x, i) <- TraitDef(i), MethodSet(i, _), !Lacks(x, i).
    let implements_r: Relation<(Id, Id)> = Relation::from_iter(inp.implements.iter().copied());
    let core: Relation<(Id, Id)> = Relation::from_iter(inp.core.iter().copied());
    let term: Relation<(Id, Id)> = Relation::from_iter(inp.term.iter().copied());
    let reach = |x: Id| -> HashSet<Id> {
        let (mut seen, mut todo) = (HashSet::new(), vec![x]);
        while let Some(t) = todo.pop() {
            todo.extend(get(&implements_r, t).filter(|&e| e != x && seen.insert(e)));
        }
        seen
    };
    let mset = |x: Id| -> HashSet<Id> {
        let mut ms: HashSet<Id> = get(&defines, x).collect();
        for e in reach(x) {
            ms.extend(get(&defines, e));
        }
        ms
    };
    // A constraint with type terms admits the types written over one of them: a type written
    // over another (a struct) is out. Types of unknown core stay in.
    // shortcut: a type's core is one step (`type E D` is not followed) and a named term
    // (`T1 | T2`) is not read; follow them if a wrong implementer shows up.
    let in_type_set = |x: Id, i: Id| {
        let mut terms = get(&term, i).peekable();
        terms.peek().is_none() || {
            let cores: Vec<Id> = get(&core, x).collect();
            cores.is_empty() || terms.any(|u| cores.contains(&u))
        }
    };
    // Sat compares the signatures too: `M(int)` does not satisfy `M()`.
    let sigs = |x: Id| -> Vec<(Id, Id)> {
        let owners: HashSet<Id> = reach(x).into_iter().chain([x]).collect();
        (inp.method_sig.iter())
            .filter(|(ow, _, _)| owners.contains(ow))
            .map(|&(_, mm, g)| (mm, g))
            .collect()
    };
    let sat = |x: Id, i: Id| {
        let need = sigs(i);
        let have = sigs(x);
        set(&trait_def, i)
            && !need.is_empty()
            && need.iter().all(|&(nm, ng)| {
                have.iter()
                    .any(|&(hm, hg)| nm == hm && inp.sig_compat.contains(&(ng, hg)))
            })
            && in_type_set(x, i)
    };
    // Go: the owner's name in each package declaring it, as far as it has `m`, a method or a
    // field of function type, its own or promoted (a twin inheriting it through embedding too).
    // Query(n@k, m) <- Flag(go), Twin(n), Decl(k, n), (MethodSet(n@k, m) or FieldName(n@k, m)).
    let field_m = |x: Id| get(&field_name, (x, m)).next().is_some();
    let os: Vec<Id> = (k.os.iter().copied())
        .filter(|&x| {
            !k.go
                || x == o
                || mset(x).contains(&m)
                || field_m(x)
                || reach(x).into_iter().any(field_m)
        })
        .collect();
    let os = &os;
    let is_sub = |t: Id, s: Id| set(&sub, (t, s));
    let is_o = |x: Id| os.contains(&x);
    let sub_o = |x: Id| os.iter().any(|&o| is_sub(x, o));
    let o_sub = |x: Id| os.iter().any(|&o| is_sub(o, x));
    let o_defines = os.iter().any(|&o| defines_m(o));
    // Related(x) <- Flag(go), Query(o, _), (Reach(x, o) or Reach(o, x) or Sat(x, o) or Sat(o, x)).
    let go_related = |x: Id| {
        os.iter()
            .any(|&o| reach(x).contains(&o) || reach(o).contains(&x) || sat(x, o) || sat(o, x))
    };
    // C++: a call of `m` on `x` dispatches when a declaration of `m` in `x`'s hierarchy is
    // virtual (an `override` below `x` implies a virtual one above it); otherwise it binds to
    // the first declaration up from `x`.
    // Virtual(x) <- Flag(5), VirtualDecl(t, m), (t == x or Sub(x, t) or Sub(t, x)).
    // Dart: every method is virtual.
    // Virtual(x) <- Flag(dart).
    let virt = |x: Id| {
        k.dart
            || (inp.virt.iter()).any(|&(t, mm)| mm == m && (t == x || is_sub(x, t) || is_sub(t, x)))
    };
    let cxx_like = k.f5 || k.dart;
    let overriders: Vec<Id> = match cxx_like {
        true => (defines.iter())
            .filter(|&&(_, mm)| mm == m)
            .map(|&(y, _)| y)
            .collect(),
        false => Vec::new(),
    };
    // C++: a class below `x` may inherit an override from another of its bases (`VW : V, W`,
    // `W` overriding `M1::f`), which a call through `x` reaches.
    // Sibling(x) <- Flag(5), Sub(z, x), Sub(z, y), Defines(y, m), !Query(y, m), Sub(y, b),
    //     (b == x or Sub(x, b)), Defines(b, m).
    let ov = &overriders;
    let sibling: HashSet<Id> = (sub.iter())
        .filter(|&&(_, y)| k.f5 && ov.contains(&y) && !is_o(y))
        .flat_map(|&(z, y)| {
            let over = move |x: Id| ov.iter().any(|&b| (b == x || is_sub(x, b)) && is_sub(y, b));
            get(&sub, z).filter(move |&x| x != y && over(x))
        })
        .collect();
    // Rules-only: a receiver typed several ways is the owner only probably.
    // Multi(c) <- Flag(only), RecvTy(c, x), RecvTy(c, y), (x != y), TypeDecl(x), TypeDecl(y).
    let mut multi: HashSet<Id> = HashSet::new();
    if k.only {
        let decl: Vec<&(Id, Id)> = (recv_ty.iter())
            .filter(|(_, x)| set(&type_decl, *x))
            .collect();
        for w in decl.windows(2) {
            // Go: `type J I` names `I`'s type again, no other receiver type.
            if let [(c1, x), (c2, y)] = w
                && c1 == c2
                && !(k.go && (get(&alias, *x).any(|a| a == *y) || get(&alias, *y).any(|a| a == *x)))
            {
                multi.insert(*c1);
            }
        }
    }
    // Rules-only: a receiver typed through an alias or re-export the homes did not follow to
    // its declaration is the aliased type only probably.
    // AliasTyped(e) <- Flag(only), ExprType(e, t), let h = head(t), Alias(h, a), !TypeDecl(h),
    //     !(Flag(go), TypeDecl(a)).
    let alias_typed: HashSet<Id> = match k.only {
        true => (expr_head.iter())
            .filter(|&&(_, h)| {
                // Go's `type A = T` of a declared `T` is followed to it.
                let mut to = get(&alias, h).peekable();
                to.peek().is_some()
                    && !set(&type_decl, h)
                    && !(k.go && to.any(|a| set(&type_decl, a)))
            })
            .map(|&(e, _)| e)
            .collect(),
        false => HashSet::new(),
    };
    // A bare name (rules-only) lists every call of the name, as the hand-written matcher does.
    // Hit(c, 0) <- Bare, CallBare(c), CallFile(c, fi), !Elsewhere(fi).
    // Hit(c, 0) <- Bare, !Home, CallRecv(c, e), !BuiltinRecv(c), RecvTy(c, x), Own(x).
    // Hit(c, 0) <- Bare, !Home, CallRecv(c, e), !BuiltinRecv(c), RecvTy(c, x), TyName(e, n),
    //     (is_type_name(n)), !HasLocal(e), !ParamHit(e), !HasField(e).   (`Repo::save()`)
    // Hit(c, 3) <- Bare, !Home, FreeDef, CallRecv(c, e), !BuiltinRecv(c), RecvTy(c, x), !Own(x).
    // Hit(c, 0) <- Bare, !Home, !FreeDef, CallRecv(c, e), !BuiltinRecv(c), RecvTy(c, x), !Own(x),
    //     (!Flag(go) or (let h = head(x), TypeDecl(h))).
    // Hit(c, 3) <- Bare, Flag(go), !Home, CallRecv(c, e), !BuiltinRecv(c), RecvTy(c, x), !Own(x),
    //     let h = head(x), !TypeDecl(h).
    // Hit(c, 2) <- Bare, !Home, CallRecv(c, _), !Typed(c).
    // Go: `pkg.F()` calls a package's function (an outside one: `errors.New`), no method.
    // GoPkg(e) <- Flag(go), (PkgRef(e, _) or PkgOut(e)).
    let pkg_names: HashSet<Id> = (inp.pkg_out.iter().copied())
        .chain(pkg_ref.iter().map(|&(e, _)| e))
        .collect();
    let go_pkg = |e: Id| (k.go || k.dart) && pkg_names.contains(&e);
    if let Some((own, free)) = &k.bare {
        let call_file: Relation<(Id, Id)> = Relation::from_iter(inp.call_file.iter().copied());
        for &c in &inp.call_bare {
            if !get(&call_file, c).any(|fi| k.elsewhere.contains(&fi)) {
                hits.push((c, 0, k.empty));
            }
        }
        let names: HashMap<Id, Id> = inp.e_name.iter().copied().collect();
        let stat = |e: &Id| {
            names
                .get(e)
                .is_some_and(|&n| bare_name(*e) && is_type_name(ty_name(*e, n)))
        };
        for &(c, e) in inp.call_recv.iter().filter(|_| !k.home) {
            if !typed.contains(&c) && !go_pkg(e) {
                hits.push((c, 2, k.empty));
            }
            // A built-in's call (`String::new()`, an element of a `Vec<u8>`) is no call of a
            // repository definition, as the matcher has it.
            // BuiltinRecv(c) <- RecvTy(c, x), Builtin(x), !Own(x).
            if get(&recv_ty, c).any(|x| k.builtin.contains(&x) && !own.contains(&x)) {
                continue;
            }
            // `save(1)` read as `this->save(1)` in a class without `save` is the free function,
            // for sure, as the hand-written matcher has it.
            // Hit(c, 0) <- Bare, Flag(1), !Home, CallRecv(c, e), ESelf(e), RecvTy(c, x).
            let implicit = k.f1 && inp.e_self.binary_search(&e).is_ok();
            for x in get(&recv_ty, c) {
                match () {
                    _ if own.contains(&x) || stat(&e) || implicit => hits.push((c, 0, x)),
                    // Go: a type the repository does not declare (`types.Object`) has methods
                    // of its own, which may be the call's.
                    _ if k.go && !get(&f.head, x).any(|h| set(&type_decl, h)) => {
                        hits.push((c, 3, x))
                    }
                    // Go: a call of a field of function type is no call of the package function
                    // of its name.
                    _ if k.go && *free && !defines_m(x) && field_m(x) => {}
                    _ => hits.push((c, if *free { 3 } else { 0 }, x)),
                }
            }
        }
    }
    // Go: a struct receiver of type `x` runs the `m` at the shallowest depth of its embedding
    // tree that declares `m` (a method or a field): the owner's own or promoted one (exact,
    // through an interface hierarchy); an embedded interface the owner satisfies (hierarchy),
    // not a type shadowing the owner's method on the way; two at that depth
    // are ambiguous (a compile error: probable). An interface `x` embedding the owner reaches
    // it unless a type on the way declares `m`. Else, reaching no owner, `x` is an interface
    // the owner satisfies (or, the owner an interface, `x` satisfies it, or the other way
    // round); a struct `x` satisfying the queried interface runs its own method, never the
    // interface's (`i.(T).M()`). A struct embedding an outside type named
    // like the owner (`io.Reader`) may promote a method of the name: probable.
    // An embedded interface brings its whole method set at its own depth: the embedding tree
    // goes on below structs only.
    // Has(t) <- Defines(t, m) or FieldName(t, m) or (TraitDef(t), MethodSet(t, m)).
    // Depth(x, x, 0).
    // Depth(x, e, d + 1) <- Depth(x, t, d), !TraitDef(t), Embeds(t, e).
    // Picked(x, t) <- Depth(x, t, d), Has(t), !(Depth(x, u, e), (e < d), Has(u)).
    // Ours(x, t) <- Query(o, m), (t == o or (Reach(x, o), Reach(o, t))).
    // Ours(x, t) <- Query(o, m), TraitDef(t), Reach(t, o).
    // Ifc(t) <- TraitDef(t), Query(o, m), (Sat(o, t) if !TraitDef(o) else Reach(o, t)).
    // Hit(c, 0) <- Flag(go), Query(o, m), RecvTy(c, x), !TraitDef(x), Picked(x, t),
    //     !(Picked(x, u), u != t), Ours(x, t).    (the owner's method itself, even an interface's)
    // Hit(c, 1) <- Flag(go), RecvTy(c, x), !TraitDef(x), Picked(x, t), !(Picked(x, u), u != t),
    //     Ifc(t).
    // Hit(c, 3) <- Flag(go), RecvTy(c, x), !TraitDef(x), Picked(x, t), Picked(x, u), (u != t),
    //     (Ours(x, t) or Ifc(t)).
    // Hit(c, 0) <- Flag(go), Query(o, m), RecvTy(c, x), !TraitDef(x), Reach(x, o), !Picked(x, _).
    // Hit(c, 0) <- Flag(go), Query(o, m), RecvTy(c, x), TraitDef(x), Reach(x, o), !Defines(x, m),
    //     !(Reach(x, y), Reach(y, o), Defines(y, m)).
    // Hit(c, 1) <- Flag(go), Query(o, m), !TraitDef(o), RecvTy(c, x), !Reach(x, o), TraitDef(x),
    //     MethodSet(x, m), Sat(o, x).
    // Hit(c, 1) <- Flag(go), Query(o, m), TraitDef(o), RecvTy(c, x), !Reach(x, o), TraitDef(x),
    //     MethodSet(x, m), Reach(o, x).
    // Hit(c, 3) <- Flag(go), Query(o, m), RecvTy(c, x), Reach(x, o@_lib), !MethodSet(x, m).
    let picked = |x: Id| -> Vec<Id> {
        let (mut seen, mut level) = (HashSet::from([x]), vec![x]);
        while !level.is_empty() {
            let has =
                |t: Id| defines_m(t) || field_m(t) || set(&trait_def, t) && mset(t).contains(&m);
            let at: Vec<Id> = level.iter().copied().filter(|&t| has(t)).collect();
            if !at.is_empty() {
                return at;
            }
            level = (level.iter())
                .filter(|&&t| !set(&trait_def, t))
                .flat_map(|&t| get(&implements_r, t))
                .filter(|&e| seen.insert(e))
                .collect();
        }
        Vec::new()
    };
    let ifc = |t: Id| {
        set(&trait_def, t)
            && (os.iter()).any(|&o| match set(&trait_def, o) {
                false => sat(o, t),
                true => reach(o).contains(&t),
            })
    };
    let go_hit = |x: Id| -> Option<u8> {
        let rx = reach(x);
        let x_iface = set(&trait_def, x);
        let to_o = rx.iter().any(|&t| is_o(t));
        if x_iface && to_o {
            let shadowed = defines_m(x)
                || (rx.iter())
                    .any(|&y| !is_o(y) && defines_m(y) && reach(y).iter().any(|&t| is_o(t)));
            return (!shadowed).then_some(0);
        }
        if !x_iface {
            // An embedded interface embedding the owner interface brings the owner's method.
            let ours = |t: Id| {
                is_o(t)
                    || to_o && os.iter().any(|&o| reach(o).contains(&t))
                    || set(&trait_def, t) && reach(t).iter().any(|&u| is_o(u))
            };
            match picked(x).as_slice() {
                [t] if ours(*t) => return Some(0),
                [t] if ifc(*t) => return Some(1),
                [] if to_o => return Some(0),
                [_] => {}
                ts if ts.iter().any(|&t| ours(t) || ifc(t)) => return Some(3),
                _ => {}
            }
            if to_o {
                return None;
            }
        }
        let ms = mset(x);
        // Two interfaces relate by embedding only: identical method sets in two packages are
        // still two interfaces, and neither names the other's implementers.
        let through = || {
            os.iter().any(|&o| match (set(&trait_def, o), x_iface) {
                (false, true) => sat(o, x),
                (true, true) => reach(o).contains(&x),
                // A concrete receiver runs its own method, never the queried interface's.
                (_, false) => false,
            })
        };
        if ms.contains(&m) && through() {
            return Some(1);
        }
        let lib = k.lib_o.is_some_and(|l| rx.contains(&l));
        (lib && !ms.contains(&m)).then_some(3)
    };
    // Dart: `super.m()` binds statically, to the first `m` up from the superclass: no override
    // below it runs, nor the owner's when the superclass is above the owner.
    // SuperCall(c) <- Flag(dart), CallRecv(c, e), ESuper(e).
    let on_super = |c: Id| {
        k.dart
            && recv_of
                .get(&c)
                .is_some_and(|e| inp.e_super.binary_search(e).is_ok())
    };
    // ... but in a mixin `super` is whatever precedes the mixin where it is applied: the `on`
    // type's `m` or an override of it (a class or an `on` mixin below the type) through the
    // hierarchy, another mixin's probably.
    // MixSuper(c) <- SuperCall(c), CallIn(c, t), TraitDef(t).
    // Hit(c, 3) <- MixSuper(c), CallIn(c, t), Query(o, m), TraitDef(o), Defines(o, m), (o != t).
    let mix_super = |c: Id| on_super(c) && get(&call_in, c).any(|t| set(&trait_def, t));
    for &(c, _) in inp.call_recv.iter().filter(|&&(c, _)| mix_super(c)) {
        let other = |o: Id| set(&trait_def, o) && defines_m(o) && !get(&call_in, c).any(|t| t == o);
        hits.extend(os.iter().copied().filter(|&o| other(o)).map(|o| (c, 3, o)));
    }
    for &(c, x) in recv_ty.iter().filter(|_| k.bare.is_none()) {
        if is_o(x) {
            // Hit(c, 0) <- Query(o, m), Call(c, m), RecvTy(c, o), CallRecv(c, e), !Erased(e),
            //     !MixSuper(c).
            // Hit(c, 1) <- Query(o, m), Call(c, m), RecvTy(c, o), CallRecv(c, e),
            //     (Erased(e) or MixSuper(c)).
            // Rust: a value typed by a trait (a bound, impl Trait, dyn, Self in the trait)
            // dispatches.
            // Hit(c, 1) <- Flag(4), Query(o, m), Call(c, m), RecvTy(c, o), TraitDef(o).
            if let Some(&e) = recv_of.get(&c) {
                let dispatch = k.f4 && set(&trait_def, x);
                hits.push((c, u8::from(set(&erased, e) || mix_super(c) || dispatch), x));
            }
            // Hit(c, 0) <- Query(o, m), Call(c, m), RecvTy(c, o), CallBare(c).
            if call_bare.contains(&c) {
                hits.push((c, 0, x));
            }
        }
        // Hit(c, 3) <- Flag(only), Undecided(u), Call(c, m), RecvTy(c, u).
        if k.any == Some(x) {
            hits.push((c, 3, x));
        }
        if k.go {
            if !is_o(x) && k.any != Some(x) {
                hits.extend(go_hit(x).map(|l| (c, l, x)));
            }
            continue;
        }
        // Hit(c, 0) <- Query(o, m), Call(c, m), RecvTy(c, x), Sub(x, o), !Defines(x, m).
        // Hit(c, 1) <- Query(o, m), Call(c, m), RecvTy(c, x), Sub(x, o), Defines(x, m).
        // C++: `x`'s call runs the method of the first class up from `x` that declares `m` (a
        // middle one's too is the owner's only through the hierarchy) or, `m` virtual, an
        // override below `x`.
        // Hit(c, 1) <- Flag(5), Query(o, m), Call(c, m), RecvTy(c, x), Sub(x, o), Sub(x, y),
        //     Sub(y, o), Defines(y, m).
        // Hit(c, 1) <- Flag(5), Query(o, m), Call(c, m), RecvTy(c, x), Sub(x, o), Virtual(x),
        //     (Sub(y, x), Defines(y, m)) or Sibling(x).
        // Dart: `x` runs the body `Runs` finds, following bodies only (a mixin applied later
        // wins; an interface gives none); the owner's is reached only through the hierarchy
        // when another runs or none is known.
        // Runs(t, t) <- Flag(dart), Defines(t, m).
        // Runs(t, y) <- Flag(dart), !Defines(t, m), Mixin(t, i, y), Defines(y, m),
        //     !(Mixin(t, j, z), (j > i), Defines(z, m)).
        // Runs(t, r) <- Flag(dart), !Defines(t, m), !(Mixin(t, _, y), Defines(y, m)), Base(t, b),
        //     Runs(b, r).
        // Runs(t, r) <- Flag(dart), !Defines(t, m), !Heritage(t, _, _), Super(t, s), Runs(s, r).
        // Hit(c, 1) <- Flag(dart), Query(o, m), Call(c, m), RecvTy(c, x), Sub(x, o),
        //     ((Runs(x, r), !Query(r, m)) or !Runs(x, _)).
        // C++: a qualified call (`X::m(`) never dispatches: it runs the body first up from `x`,
        // the owner's only when neither `x` nor a class on the way declares `m`.
        // Hit(c, 0) <- Flag(5), QualCall(c), Query(o, m), RecvTy(c, x), Sub(x, o),
        //     !Defines(x, m), !(Sub(x, y), Sub(y, o), Defines(y, m)).
        let qual = k.f5 && k.qual_calls.contains(&c);
        if sub_o(x) && k.any != Some(x) {
            let middle = || {
                (overriders.iter())
                    .any(|&y| is_sub(x, y) && !is_o(y) && os.iter().any(|&o| is_sub(y, o)))
            };
            let below = || {
                virt(x)
                    && !on_super(c)
                    && (overriders.iter().any(|&y| is_sub(y, x)) || sibling.contains(&x))
            };
            let runs = || dart_runs(x, &inp.heritage, &supers, &defines_m, 0);
            let shadowed = match k.dart {
                true => runs().is_empty() || !runs().into_iter().all(is_o),
                false => defines_m(x) || k.f5 && middle(),
            };
            match qual {
                true if shadowed => {}
                true => hits.push((c, 0, x)),
                false => hits.push((c, u8::from(shadowed || cxx_like && below()), x)),
            }
        }
        // Hit(c, 1) <- Query(o, m), Call(c, m), RecvTy(c, tr), Sub(o, tr), Defines(tr, m),
        //     (!Flag(4) or TraitDef(tr)), (!SuperCall(c) or (MixSuper(c), !CallIn(c, o))).
        // C++: or `tr` inherits the `m` the owner overrides (`Other* o; o->m()`, `Sub : Other`).
        // Hit(c, 1) <- Flag(5), Query(o, m), Defines(o, m), Call(c, m), RecvTy(c, tr),
        //     Sub(o, tr), Sub(tr, a), Defines(a, m).
        // ... but for a qualified call, which never reaches an override below `tr`: !QualCall(c).
        let inherits = || cxx_like && o_defines && overriders.iter().any(|&a| is_sub(x, a));
        if o_sub(x)
            && (defines_m(x) || inherits())
            && (!k.f4 || set(&trait_def, x))
            && (!on_super(c) || mix_super(c) && !get(&call_in, c).any(is_o))
            && !qual
        {
            hits.push((c, 1, x));
        }
        // A value known only by its bound (`S: Store`) may be the queried implementor.
        // Hit(c, 3) <- Query(o, m), Call(c, m), RecvTy(c, tr), TraitDef(tr), Sub(o, tr),
        //     Defines(o, m), !Defines(tr, m).
        if set(&trait_def, x) && o_sub(x) && o_defines && !defines_m(x) {
            hits.push((c, 3, x));
        }
    }
    // ... and, with no such class known, any class that defines `m` only probably.
    // Hit(c, 3) <- Flag(5), Query(o, m), Defines(o, m), CrtpCall(c), !RecvTy(c, _).
    if o_defines {
        hits.extend(crtp_open.iter().map(|&c| (c, 3, o)));
    }
    // Hit(c, 0) <- Query(o, m), (o.is_empty()), Call(c, m), CallBare(c), FnDef(m, _).
    // Rules-only: a function nested in a method is declared with the method's owner.
    // Hit(c, 0) <- Flag(only), Query(o, m), (o.is_empty()), Call(c, m), CallBare(c),
    //     Defines(_, m).
    let any_def = k.only && defines.iter().any(|&(_, mm)| mm == m);
    // Dart: the function of the file's own library, else of a library it sees; one it may see
    // through a library no loaded file answers, probably.
    // Hit(c, 0) <- Flag(dart), Query("", m), CallBare(c), CallFile(c, fi), FileDir(fi, l),
    //     FnIn(l, m, _), FnDir(l).
    // Hit(c, 0) <- Flag(dart), Query("", m), CallBare(c), CallFile(c, fi), FileDir(fi, l),
    //     !FnIn(l, m, _), SeesName(fi, d), FnIn(d, m, _), FnDir(d).
    // Hit(c, 3) <- Flag(dart), Query("", m), CallBare(c), CallFile(c, fi), !(SeesName(fi, d),
    //     FnIn(d, m, _)), Open(fi).
    let call_file_r: Relation<(Id, Id)> = Relation::from_iter(inp.call_file.iter().copied());
    let dart_free = |c: Id| -> Option<u8> {
        if !k.dart || k.fn_dirs.is_empty() {
            return Some(0);
        }
        let fi = get(&call_file_r, c).next()?;
        let has = |d: Id| get(&fn_in, (d, m)).next().is_some();
        let own = inp.file_dir.get(fi as usize).copied().filter(|&l| has(l));
        let mut from: Vec<Id> = own.into_iter().collect();
        if from.is_empty() {
            from = get(&sees, fi)
                .filter(|&d| has(d) && inp.sees_name.contains(&(fi, d)))
                .collect();
        }
        match from.is_empty() {
            true => inp.dart_open.contains(&fi).then_some(3),
            false => from.iter().any(|d| k.fn_dirs.contains(d)).then_some(0),
        }
    };
    // Hit(c, 3) <- Flag(dart), Query("", m), LexOpen(c).
    if k.bare.is_none() && o == k.empty && (fn_names.contains(&m) || any_def) {
        hits.extend((inp.call_bare.iter()).filter_map(|&c| dart_free(c).map(|l| (c, l, k.empty))));
        hits.extend(k.lex_open.iter().map(|&c| (c, 3, k.empty)));
    }
    // C#/VB extension methods: the receiver is the extended (`this`) parameter.
    // Dart: an instance member of the receiver's type (its own or a supertype's) wins over an
    // extension's, which applies only where its library is imported: probably where the file
    // imports a library no loaded file answers. Another extension's explicit application
    // (`OrderX(o).m()`) is none of it.
    // InstHas(t) <- Defines(t, m).
    // InstHas(t) <- Sub(t, y), Defines(y, m).
    // ExtName(t) <- ExtOf(t, _, _, _).
    // Seen(c, d, x, 0) <- CallFile(c, fi), ExtSees(fi, d, x).
    // Seen(c, d, x, 3) <- CallFile(c, fi), !ExtSees(fi, d, x), Open(fi).
    // Of the applicable extensions the one of the most specific on-type wins; two equally
    // specific ones are ambiguous. Neither applies to a class's name (`Order.m()`, static).
    // Rival(c, t, y, l) <- ExtOf(r, m, y, d2), (r != o), RecvTy(c, t), (t == y or Sub(t, y)),
    //     Seen(c, d2, r, l).
    // Beaten(c, t) <- ExtOf(o, m, x, _), Rival(c, t, y, 0), (y != x), Sub(y, x).
    // Tied(c, t) <- ExtOf(o, m, x, _), Rival(c, t, y, _), !(y != x, Sub(x, y)).
    // Hit(c, l) <- Flag(dart), Query(o, m), ExtOf(o, m, x, d), Call(c, m), RecvTy(c, t),
    //     (t == x or Sub(t, x)), !InstHas(t), Seen(c, d, o, l0), CallRecv(c, e), !TypeRef(e),
    //     !Beaten(c, t), (l = 3 if Tied(c, t) else l0).
    // Hit(c, 3) <- Flag(dart), Query(o, m), ExtOf(o, m, x, d), !TypeDecl(x), Call(c, m),
    //     RecvTy(c, t), !TypeDecl(t), (t != x), !ExtName(t), Seen(c, d, o, _).
    // TypeRef(e) <- EName(e, n), TyName(e, t), (is_type_name(t)), !HasLocal(e), !ParamHit(e),
    //     !HasField(e).
    let name_of: HashMap<Id, Id> = inp.e_name.iter().copied().collect();
    let type_ref =
        |e: Id| (name_of.get(&e)).is_some_and(|&n| bare_name(e) && is_type_name(ty_name(e, n)));
    let inst_has = |t: Id| defines_m(t) || get(&sub, t).any(defines_m);
    let ext_names: HashSet<Id> = inp.ext_of.iter().map(|&(cls, ..)| cls).collect();
    let seen = |c: Id, d: Id, x: Id| -> Option<u8> {
        let fi = get(&call_file_r, c).next()?;
        match inp.ext_sees.contains(&(fi, d, x)) {
            true => Some(0),
            false => inp.dart_open.contains(&fi).then_some(3),
        }
    };
    let rivals = |c: Id, t: Id| {
        (inp.ext_of.iter())
            .filter(move |&&(r, mm, y, _)| r != o && mm == m && (t == y || is_sub(t, y)))
            .filter_map(move |&(r, _, y, d)| seen(c, d, r).map(|l| (y, l)))
    };
    // Untyped receivers an extension's member is listed for: their reason names no inference.
    let mut ext_open: HashSet<(Id, Id)> = HashSet::new();
    if k.f3 {
        for &(_, _, x, d) in inp
            .ext_of
            .iter()
            .filter(|&&(cls, mm, _, _)| cls == o && mm == m)
        {
            for &(c, t) in recv_ty.iter() {
                if k.dart {
                    let on = t == x || is_sub(t, x);
                    let static_call = recv_of.get(&c).is_some_and(|&e| type_ref(e));
                    let label = seen(c, d, o).filter(|_| !ext_names.contains(&t) && !static_call);
                    let mut won = label.filter(|_| on && !inst_has(t));
                    for (y, l) in rivals(c, t) {
                        if won.is_none() {
                            break;
                        }
                        match (y != x && is_sub(y, x), y != x && is_sub(x, y)) {
                            (true, _) if l == 0 => won = None,
                            (_, false) => won = won.map(|_| 3),
                            _ => {}
                        }
                    }
                    if let Some(l) = won {
                        hits.push((c, l, t));
                    }
                    if label.is_some() && !set(&type_decl, x) && !set(&type_decl, t) && t != x {
                        hits.push((c, 3, t));
                    }
                    continue;
                }
                // Hit(c, 0) <- Flag(3), Query(o, m), ExtOf(o, m, x, _), Call(c, m), RecvTy(c, x).
                // Hit(c, 0) <- Flag(3), Query(o, m), ExtOf(o, m, x, _), Call(c, m), RecvTy(c, t),
                //     Sub(t, x).
                if t == x || is_sub(t, x) {
                    hits.push((c, 0, t));
                }
                // Hit(c, 3) <- Flag(3), Query(o, m), ExtOf(o, m, x, _), !TypeDecl(x), Call(c, m),
                //     RecvTy(c, t), !TypeDecl(t), (t != x).
                if !set(&type_decl, x) && !set(&type_decl, t) && t != x {
                    hits.push((c, 3, t));
                }
            }
            // Hit(c, 3) <- Flag(3), Query(o, m), ExtOf(o, m, x, _), !TypeDecl(x), Call(c, m),
            //     CallRecv(c, _), !Typed(c).
            // Dart: ... where the extension may apply: Seen(c, d, o, _), CallRecv(c, e), !TypeRef(e).
            if !set(&type_decl, x) {
                let untyped = (inp.call_recv.iter())
                    .filter(|(c, e)| !typed.contains(c) && (!k.dart || !type_ref(*e)))
                    .filter(|&&(c, _)| !k.dart || seen(c, d, o).is_some());
                for &(c, _) in untyped {
                    hits.push((c, 3, x));
                    if k.dart {
                        ext_open.insert((c, x));
                    }
                }
            }
        }
    }
    // Hit(c, 0) <- Query(o, m), (o.is_empty()), Call(c, m), CallRecv(c, e), ModPath(e),
    //     FnDef(m, _), (!Flag(only) or PathCall(c)).
    // Rules-only: a module path the extractor left unparsed (inside a macro's arguments).
    // Hit(c, 0) <- Flag(only), Query(o, m), (o.is_empty()), Call(c, m), CallRecv(c, _),
    //     PathCall(c), !Typed(c), FnDef(m, _).
    // Rules-only, a named path is one of a repository module (`CallFile(c, fi), EName(e, n),
    // RepoModule(fi, n)`), with a home the home's (`HomeMod(fi, n)`); the hit's head is the
    // module's name, shown as the matcher shows it (`util (static)`).
    // Go: `pkg.F()` calls the function of the imported package (with a named file, its own).
    // The function's package is its named file's directory, else its definitions' (a file the
    // diff removed too: impact), else any package declaring it; with no definition anywhere
    // (impact's removed one), any repository package's.
    // Hit(c, 0) <- Flag(go), Query("", m), FnDir(d), CallRecv(c, e), PkgRef(e, d).
    // Hit(c, 0) <- Flag(go), Query("", m), !FnDir(_), CallRecv(c, e), PkgRef(e, d), FnIn(d, m, _).
    // Hit(c, 0) <- Flag(go), Query("", m), !FnDir(_), CallRecv(c, e), PkgRef(e, _), !FnIn(_, m, _).
    if (k.go || k.dart) && o == k.empty {
        let e_names: HashMap<Id, Id> = inp.e_name.iter().copied().collect();
        let fn_anywhere = fn_in.iter().any(|&((_, mm), _)| mm == m);
        for &(c, e) in &inp.call_recv {
            let pkg = get(&pkg_ref, e).find(|&d| match k.fn_dirs.is_empty() {
                false => k.fn_dirs.contains(&d),
                true => get(&fn_in, (d, m)).next().is_some() || !fn_anywhere,
            });
            if pkg.is_some() {
                hits.push((c, 0, e_names.get(&e).copied().unwrap_or(k.empty)));
            }
        }
    }
    if o == k.empty && fn_names.contains(&m) && !k.go && !k.dart {
        let e_names: HashMap<Id, Id> = inp.e_name.iter().copied().collect();
        let files: HashMap<Id, Id> = inp.call_file.iter().copied().collect();
        let named_mod = |c: Id, e: Id| match (files.get(&c), e_names.get(&e)) {
            (Some(&fi), Some(&n)) => {
                set(&mod_path, e)
                    && k.repo_mods.contains(&(fi, n))
                    && (!k.home || k.home_mods.contains(&(fi, n)))
            }
            _ => !k.home && !typed.contains(&c),
        };
        let modp = (inp.call_recv.iter()).filter(|&&(c, e)| match k.only {
            true => k.path_calls.contains(&c) && named_mod(c, e),
            false => set(&mod_path, e),
        });
        let shown = |e: Id| match k.only {
            true => e_names.get(&e).copied().unwrap_or(k.empty),
            false => k.empty,
        };
        hits.extend(modp.map(|&(c, e)| (c, 0, shown(e))));
    }
    // An untyped receiver: listed only when no unrelated repository type defines the name.
    // Related(o, x) <- Query(o, _), Sub(o, x).
    // Related(o, x) <- Query(o, _), Sub(x, o).
    // Ambiguous(m) <- Query(o, m), Method(x, m, _, _), (x != o), !Related(o, x).
    // Hit(c, 2) <- Query(o, m), (!o.is_empty()), Call(c, m), CallRecv(c, e), !Typed(c),
    //     !Ambiguous(m), Open(e).
    // A value from outside is no repository type's, but may be an outside owner's (`Path`).
    // Foreign <- Flag(only), Query(o, _), !TypeDecl(o).
    // Open(e) <- !Ext(e).
    // Open(e) <- Foreign.
    let ambiguous = inp.method.iter().any(|&(x, mm, _, _)| {
        let related = match k.go {
            true => go_related(x),
            false => o_sub(x) || sub_o(x),
        };
        mm == m && !is_o(x) && Some(x) != k.any && !related
    });
    let foreign = k.only && !os.iter().any(|&x| set(&type_decl, x));
    let open = |e: Id| (foreign || !set(&ext, e)) && !go_pkg(e);
    if o != k.empty && !ambiguous {
        let untyped = inp
            .call_recv
            .iter()
            .filter(|(c, e)| !typed.contains(c) && open(*e));
        hits.extend(untyped.map(|&(c, _)| (c, 2, k.empty)));
    }
    // Dart: a static member is called through its class's name only (in the class, bare).
    // StaticQ <- Flag(dart), Query(o, m), Method(o, m, _, s), !ExtSym(s), Static(s),
    //     !(Method(o, m, _, s2), !ExtSym(s2), !Static(s2)).
    // ClassRef(e) <- ESelf(e).
    // ClassRef(e) <- EName(e, n), TyName(e, t), (is_type_name(t)), !HasLocal(e), !ParamHit(e),
    //     !HasField(e).
    // Drop Hit(c, _) <- StaticQ, CallRecv(c, e), !ClassRef(e).
    let own_syms = || {
        (inp.method.iter())
            .filter(|&&(x, mm, _, s)| mm == m && is_o(x) && !inp.ext_sym.contains(&s))
            .map(|&(.., s)| s)
    };
    if k.dart && own_syms().next().is_some() && own_syms().all(|s| inp.static_sym.contains(&s)) {
        let class_ref = |e: &Id| inp.e_self.binary_search(e).is_ok() || type_ref(*e);
        hits.retain(|h| recv_of.get(&h.0).is_none_or(class_ref));
    }
    // Hit(c, 3) <- Hit(c, 0), Multi(c).    (the exact label needs one receiver type)
    // Hit(c, 3) <- Hit(c, 0), CallRecv(c, e), AliasTyped(e).
    // Hit(c, 3) <- Hit(c, l), (l < 2), LexOpen(c).
    for h in hits.iter_mut() {
        let aliased = || recv_of.get(&h.0).is_some_and(|e| alias_typed.contains(e));
        if h.1 == 0 && (multi.contains(&h.0) || aliased()) || h.1 < 2 && k.lex_open.contains(&h.0) {
            h.1 = 3;
        }
    }
    hits.sort_unstable_by_key(|&(c, l, _)| (c, l));
    let mut best: Vec<(Id, u8, Id)> = Vec::new();
    for h in hits {
        if best.last().is_none_or(|b| b.0 != h.0) {
            best.push(h);
        }
    }
    // Go: a method value names a method of its receiver's type, or a package's function;
    // `foo(x.Name)` of an untyped `x`, or of a type with a field `Name`, reads a field.
    // Drop Hit(c, 2) <- Flag(go), ERef(c).
    // Drop Hit(c, _) <- Flag(go), ERef(c), CallRecv(c, e), !GoPkg(e), RecvTy(c, x),
    //     !MethodSet(x, m).
    best.retain(|&(c, l, x)| {
        let pkg = || recv_of.get(&c).is_some_and(|&e| go_pkg(e));
        !inp.ref_site.contains(&c) || l != 2 && (x == k.empty || pkg() || mset(x).contains(&m))
    });
    // Calls of the name left out with a receiver of unknown type (not from outside).
    // Unlisted(c) <- CallRecv(c, e), !ERef(c), !Typed(c), Open(e), !Hit(c, _).
    let listed: HashSet<Id> = best.iter().map(|b| b.0).collect();
    let unresolved = (inp.call_recv.iter())
        .filter(|(c, e)| !typed.contains(c) && open(*e) && !listed.contains(c))
        .filter(|(c, _)| !inp.ref_site.contains(c))
        .count();
    let how = |c: Id| -> How {
        let Some(&e) = recv_of.get(&c) else {
            return How::Other;
        };
        if inp.e_self.binary_search(&e).is_ok() {
            return How::This;
        }
        if inp.e_super.binary_search(&e).is_ok() {
            return How::Super;
        }
        let e_name = |e: Id| inp.e_name.iter().find(|(x, _)| *x == e).map(|x| x.1);
        if let Some(mut n) = e_name(e) {
            // A local as the hand-written matcher labels it, by the value it is bound to: the
            // callee's callback parameter, an element, a call's result, a field read.
            let of_value = |v: Id| {
                let cb = (inp
                    .e_cb
                    .iter()
                    .find(|x| x.0 == v)
                    .map(|x| How::Callback(x.2)))
                .or_else(|| (inp.e_cb_free.iter().find(|x| x.0 == v)).map(|x| How::Callback(x.1)));
                let elem = |x: &(Id, Id)| x.0 == v;
                cb.or_else(|| {
                    (inp.e_elem.iter().chain(&inp.e_key).any(elem)).then_some(How::Element)
                })
                .or_else(|| (inp.e_call.iter().find(|x| x.0 == v)).map(|x| How::Via(x.2)))
                .or_else(|| (inp.e_call_free.iter().find(|x| x.0 == v)).map(|x| How::Via(x.1)))
                .or_else(|| (inp.e_field.iter().find(|x| x.0 == v)).map(|x| How::Read(x.2)))
            };
            // A local bound to another name (`let r = Repo;`, `if let Some(x) = o`) takes that
            // name's label (`static`, `param`), as the matcher reads through the binding.
            let (mut e, mut first) = (e, None);
            for _ in 0..8 {
                let h = match () {
                    _ if let Some(h) = get(&bound, e).find_map(of_value) => h,
                    _ if let Some(v) = get(&bound, e).next() => {
                        if let Some(vn) = e_name(v) {
                            first.get_or_insert(v);
                            (e, n) = (v, vn);
                            continue;
                        }
                        How::Bound(v)
                    }
                    _ if set(&has_local, e) => How::Local,
                    _ if set(&param_hit, e) => How::Param,
                    _ if set(&has_field, e) => How::Field,
                    _ if is_type_name(n) || set(&mod_path, e) => How::Static,
                    _ => How::Other,
                };
                return match (h, first) {
                    (How::Other, Some(v)) => How::Bound(v),
                    (h, _) => h,
                };
            }
            return first.map_or(How::Other, How::Bound);
        }
        if let Some(&(_, _, fl)) = inp.e_field.iter().find(|(x, _, _)| *x == e) {
            return How::FieldOf(fl);
        }
        if let Some(&(_, _, mm)) = inp.e_call.iter().find(|(x, _, _)| *x == e) {
            return How::Via(mm);
        }
        if let Some(&(_, mm)) = inp.e_call_free.iter().find(|(x, _)| *x == e) {
            return How::Via(mm);
        }
        if inp.e_elem.iter().chain(&inp.e_key).any(|(x, _)| *x == e) {
            return How::Element;
        }
        if inp.e_ty.iter().any(|(x, _)| *x == e) {
            return How::Ty(e);
        }
        How::Other
    };
    let best: Vec<Ruled> = match k.only {
        true => best
            .into_iter()
            .map(|(c, l, x)| match ext_open.contains(&(c, x)) && l == 3 {
                true => (c, l, x, How::ExtOn),
                false => (c, l, x, how(c)),
            })
            .collect(),
        false => best
            .into_iter()
            .map(|(c, l, x)| (c, l, x, How::Other))
            .collect(),
    };

    // ---- Names whose declarations the rules looked up: the next round loads their files.
    // A base's type is looked up for the member read on it, until a loaded type declares it
    // (an element has no name: its base's type is looked up). A receiver's own type matters
    // only as an alias the loaded files do not declare (`use x::Engine as Motor`).
    // Known(t, f) <- MethodOf(t, f, _, _).
    // Known(t, f) <- FieldName(t, f).
    // Ask(h, f) <- Need(e), EField(e, b, f), ExprType(b, t), let h = head(t), !Known(h, f).
    // Ask(h, f) <- Need(e), ECall(e, b, f), ExprType(b, t), let h = head(t), !Known(h, f).
    // Ask(h, "") <- Need(e), EElem(e, b), ExprType(b, t), let h = head(t).
    // Ask(h, "") <- Need(e), EKey(e, b), ExprType(b, t), let h = head(t).
    // Ask(tr, f) <- Ask(t, f), Implements(t, tr).
    // Want(h) <- Ask(h, _).
    // Want(m) <- Need(e), ECallFree(e, m).
    // Want(m) <- Query(_, m), Hit(_, 2).    (an untyped call counts while no other type has `m`)
    // AliasWant(h) <- CallRecv(_, e), ExprType(e, t), let h = head(t), !TypeDecl(h).
    let known: HashSet<(Id, Id)> = (method_of.iter().map(|&(t, mm, _, _)| (t, mm)))
        .chain(field_name.iter().map(|&(tf, ())| tf))
        .collect();
    let reads = (inp.e_field.iter().chain(inp.e_call.iter()).copied())
        .chain((inp.e_elem.iter().chain(&inp.e_key)).map(|&(e, b)| (e, b, k.empty)))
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
        // Go: a package's value or function read through its import (`clock.Epoch`).
        // Want(f) <- Flag(go), Need(e), (EField(e, b, f) or ECall(e, b, f)), PkgRef(b, _).
        let pkg_reads = (inp.e_field.iter().chain(inp.e_call.iter()))
            .filter(|(e, b, _)| (k.go || k.dart) && needed(e) && get(&pkg_ref, *b).next().is_some())
            .map(|&(_, _, f)| f);
        let free = (inp.e_call_free.iter())
            .filter(|(e, _)| needed(e))
            .map(|&(_, mm)| mm)
            .chain(pkg_reads)
            .chain(best.iter().any(|&(_, l, _, _)| l == 2).then_some(m));
        Relation::from_iter(ask_v.complete().iter().map(|&(h, _)| h).chain(free))
    };
    let aliases = (inp.call_recv.iter())
        .flat_map(|&(_, e)| get(&expr_head, e))
        .filter(|&h| !set(&type_decl, h))
        .collect();
    (best, wants.iter().copied().collect(), aliases, unresolved)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Calls of `owner.name` the rules find among the Rust `files` (path under `/x/src/`, source),
    /// as `(file, line, label, reason)`; with `only`, in the rules-only mode with the queried
    /// owner declared in `def_file` and `external` taken from another crate by every file.
    fn run(
        files: &[(&str, &str)],
        owner: &str,
        name: &str,
        only: Option<(&str, &[&str])>,
    ) -> Vec<(String, usize, Confidence, String)> {
        run_q(files, owner, name, only, None, None).0
    }

    /// [`run`] for a bare name (its definitions' owners, whether one is a free function) or a
    /// free function's named file `home`; also gives the count of calls left out untyped.
    fn run_q(
        files: &[(&str, &str)],
        owner: &str,
        name: &str,
        only: Option<(&str, &[&str])>,
        bare: Option<(&[String], bool)>,
        home: Option<&str>,
    ) -> (Vec<(String, usize, Confidence, String)>, usize) {
        let facts: Vec<FileFacts> = (files.iter())
            .filter_map(|(p, src)| {
                crate::lang::parse_file(&PathBuf::from(format!("/x/src/{p}")), src.as_bytes())
            })
            .collect();
        let pairs: Vec<(&FileFacts, &str)> =
            facts.iter().zip(files).map(|(f, (_, s))| (f, *s)).collect();
        let ctx: Vec<FileCtx> = (files.iter())
            .map(|(p, _)| FileCtx {
                key: p.trim_end_matches(".rs").replace('/', "."),
                external: only.map_or_else(HashSet::new, |(_, e)| {
                    e.iter().map(|s| (*s).to_string()).collect()
                }),
                crates: Vec::new(),
                pkgs: Vec::new(),
                lib: String::new(),
                dart: Vec::new(),
            })
            .collect();
        // The definition: the first symbol of the name in the named file.
        let def_files: Vec<(PathBuf, usize)> = only
            .map(|(d, _)| {
                let p = PathBuf::from(format!("/x/src/{d}"));
                let at = (facts.iter().find(|f| f.path == p))
                    .and_then(|f| f.symbols.iter().find(|s| s.name == name))
                    .map_or(0, |s| s.span.start_byte);
                vec![(p, at)]
            })
            .unwrap_or_default();
        let home = home.map(|h| PathBuf::from(format!("/x/src/{h}")));
        let o = only.map(|_| Only {
            ctx: &ctx,
            def_files: &def_files,
            bare,
            home: home.as_deref(),
            langs: &[LangId::Rust, LangId::Cpp],
            headers: true,
            meant: None,
        });
        // The first file's language family: Rust, or C++ for `.cpp`/`.hpp` fixtures.
        let lang = facts.first().map_or(LangId::Rust, |f| f.lang);
        let (_, flags) = family(lang);
        let (hits, _, _, unresolved) =
            callers(&pairs, owner, name, flags, &HashSet::new(), o.as_ref());
        let mut out: Vec<_> = (hits.into_iter())
            .filter_map(|(fi, ci, l, r)| {
                let line = facts.get(fi)?.calls.get(ci)?.line;
                Some((files.get(fi)?.0.to_string(), line, l, r))
            })
            .collect();
        out.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
        (out, unresolved)
    }

    const REPO: &str = "pub struct Repo;\nimpl Repo { pub fn save(&self) {} }\n";

    #[test]
    fn field_and_return_type_the_receiver() {
        let svc = "use crate::repo::Repo;\npub struct Svc { repo: Repo }\nimpl Svc {\n\
                   fn get(&self) -> Repo { Repo }\n\
                   fn go(&self) {\n self.repo.save();\n self.get().save();\n }\n}\n";
        let got = run(
            &[("repo.rs", REPO), ("svc.rs", svc)],
            "Repo",
            "save",
            Some(("repo.rs", &[])),
        );
        let want = [
            ("svc.rs", 6, Confidence::Exact, "Repo (field .repo)"),
            ("svc.rs", 7, Confidence::Exact, "Repo (inferred via get())"),
        ];
        assert_eq!(got.len(), 2, "{got:?}");
        for ((f, l, c, r), w) in got.iter().zip(want) {
            assert_eq!((f.as_str(), *l, *c, r.as_str()), w);
        }
    }

    #[test]
    fn reexported_alias_names_the_type_across_modules() {
        let lib = "mod repo;\npub use crate::repo::Repo as Store;\n";
        let user = "use crate::Store;\nfn go(s: Store) {\n s.save();\n}\n";
        let got = run(
            &[("repo.rs", REPO), ("lib.rs", lib), ("user.rs", user)],
            "Repo",
            "save",
            Some(("repo.rs", &[])),
        );
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!((got[0].1, got[0].2), (3, Confidence::Exact));
        assert_eq!(got[0].3, "Repo (param)");
    }

    #[test]
    fn a_trait_object_reaches_the_implementor_by_hierarchy() {
        // `Mem: Store`: a `&dyn Store` may be a `Mem`, whose own `save` overrides the default.
        let src = "pub trait Store { fn save(&self) {} }\n\
                   pub struct Mem;\nimpl Store for Mem { fn save(&self) {} }\n\
                   fn go(s: &dyn Store) {\n s.save();\n}\n";
        let got = run(&[("m.rs", src)], "Mem", "save", Some(("m.rs", &[])));
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].2, Confidence::Hierarchy);
        assert!(got[0].3.contains("via hierarchy (param)"), "{got:?}");
    }

    #[test]
    fn untyped_receiver_is_listed_only_when_no_other_type_defines_the_name() {
        // A receiver the extractor did not parse: no type, and nothing says it is external.
        let call = "fn go(r: &R) {\n let x = 1;\n (*r).save();\n}\n";
        let got = run(
            &[("repo.rs", REPO), ("c.rs", call)],
            "Repo",
            "save",
            Some(("repo.rs", &[])),
        );
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(
            (got[0].2, got[0].3.as_str()),
            (Confidence::Unresolved, super::super::UNKNOWN_RECEIVER)
        );
        let other = "pub struct Other;\nimpl Other { pub fn save(&self) {} }\n";
        let got = run(
            &[("repo.rs", REPO), ("c.rs", call), ("other.rs", other)],
            "Repo",
            "save",
            Some(("repo.rs", &[])),
        );
        assert!(got.is_empty(), "{got:?}");
    }

    #[test]
    fn a_local_shadows_the_parameter() {
        let other = "pub struct Other;\nimpl Other { pub fn save(&self) {} }\n";
        let call = "use crate::repo::Repo;\nuse crate::other::Other;\n\
                    fn go(r: Repo) {\n r.save();\n let r = Other;\n r.save();\n}\n";
        let got = run(
            &[("repo.rs", REPO), ("other.rs", other), ("c.rs", call)],
            "Repo",
            "save",
            Some(("repo.rs", &[])),
        );
        let lines: Vec<usize> = got.iter().map(|g| g.1).collect();
        assert_eq!(lines, [4], "{got:?}");
    }

    #[test]
    fn same_named_types_in_two_modules_are_two_types() {
        let client = "pub struct Client;\nimpl Client { pub fn send(&self) {} }\n";
        let call = "use crate::billing::Client;\nfn go(c: Client) {\n c.send();\n}\n";
        let files = [
            ("billing/mod.rs", client),
            ("shipping/mod.rs", client),
            ("main.rs", call),
        ];
        let got = run(&files, "Client", "send", Some(("billing/mod.rs", &[])));
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].2, Confidence::Exact);
        assert_eq!(got[0].3, "billing.mod.Client (param)");
        assert!(run(&files, "Client", "send", Some(("shipping/mod.rs", &[]))).is_empty());
    }

    #[test]
    fn a_library_type_is_not_the_repository_type() {
        let call = "use log_crate::Repo;\nfn go(r: Repo) {\n r.save();\n}\n";
        let files = [("repo.rs", REPO), ("c.rs", call)];
        assert!(run(&files, "Repo", "save", Some(("repo.rs", &["Repo"]))).is_empty());
        assert_eq!(run(&files, "Repo", "save", Some(("repo.rs", &[]))).len(), 1);
    }

    #[test]
    fn add_mode_caps_nothing_itself_and_gives_no_reason() {
        let call = "use crate::repo::Repo;\nfn go(r: Repo) {\n r.save();\n}\n";
        let got = run(&[("repo.rs", REPO), ("c.rs", call)], "Repo", "save", None);
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(
            (got[0].2, got[0].3.as_str()),
            (Confidence::Exact, "receiver rules")
        );
    }

    #[test]
    fn a_closure_parameter_takes_the_callback_type_of_the_callee() {
        let src = "pub struct Order;\nimpl Order { pub fn ship(&self) {} }\n\
                   pub struct Svc;\nimpl Svc { fn each<F: Fn(&Order)>(&self, f: F) {} }\n\
                   fn each<F: Fn(&Order)>(xs: &[Order], f: F) {}\n\
                   fn go(v: Vec<Order>, s: Svc) {\n each(&v, |o| o.ship());\n s.each(|p| p.ship());\n}\n";
        let got = run(&[("o.rs", src)], "Order", "ship", Some(("o.rs", &[])));
        let lines: Vec<(usize, Confidence)> = got.iter().map(|g| (g.1, g.2)).collect();
        assert_eq!(
            lines,
            [(7, Confidence::Exact), (8, Confidence::Exact)],
            "{got:?}"
        );
    }

    #[test]
    fn an_import_in_another_file_does_not_make_a_name_external() {
        // `amount` bound by a pattern the facts do not record: of unknown type, listed weakly;
        // another file's `use m::amount` does not name it.
        let money = "pub struct Amount;\nimpl Amount { pub fn cents(&self) -> i64 { 0 } }\n";
        let call = "fn go(t: u8) {\n match t {\n  Some(amount) => { amount.cents(); }\n }\n}\n";
        let other = "use crate::macros::amount;\nfn x() {}\n";
        let files = [("money.rs", money), ("c.rs", call), ("o.rs", other)];
        let got = run(&files, "Amount", "cents", Some(("money.rs", &[])));
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].2, Confidence::Unresolved);
        // A value of an unknown function's: unknown too.
        let call = "fn go(s: &str) {\n let l = serde_json::from_str(s).unwrap();\n l.cents();\n}\n";
        let got = run(
            &[("money.rs", money), ("c.rs", call)],
            "Amount",
            "cents",
            Some(("money.rs", &[])),
        );
        assert_eq!(
            (got.len(), got.first().map(|g| g.2)),
            (1, Some(Confidence::Unresolved))
        );
    }

    #[test]
    fn a_rename_is_exact_through_a_child_module_and_probable_where_unfollowed() {
        // `inner/mod.rs` re-exports `deep::Engine`: `deep` is its own child module.
        let main = "mod inner;\nuse inner::Motor;\nfn go(a: Motor) {\n a.start();\n}\n";
        let deep = "pub struct Engine;\nimpl Engine { pub fn start(&self) {} }\n";
        for (inner, want) in [
            (
                "pub mod deep;\npub use deep::Engine as Motor;\n",
                Confidence::Exact,
            ),
            // A path into no loaded file: the rename is not followed to its declaration.
            ("pub use gone::Engine as Motor;\n", Confidence::Probable),
        ] {
            let files = [
                ("main.rs", main),
                ("inner/mod.rs", inner),
                ("inner/deep.rs", deep),
            ];
            let got = run(&files, "Engine", "start", Some(("inner/deep.rs", &[])));
            assert_eq!(got.len(), 1, "{got:?}");
            assert_eq!(got[0].2, want, "{inner}: {got:?}");
        }
    }

    #[test]
    fn a_bare_name_lists_every_call_and_a_method_on_another_type_weakly() {
        let src = "use std::fs::File;\nmod util { pub fn save(n: i32) {} }\n\
                   pub struct Repo;\nimpl Repo { pub fn save(&self, n: i32) {} }\n\
                   fn go(r: Repo, f: File, s: String) {\n r.save(1);\n util::save(2);\n \
                   f.save(3);\n s.save(4);\n Repo::save(&r, 5);\n}\n";
        let owners = ["Repo".to_string()];
        let (got, _) = run_q(
            &[("m.rs", src)],
            "",
            "save",
            Some(("m.rs", &[])),
            Some((&owners, true)),
            None,
        );
        let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.1, g.2)).collect();
        // `s.save(4)` on a built-in `String` is no call of the repository's.
        let want = [
            (6, Confidence::Exact),
            (7, Confidence::Exact),
            (8, Confidence::Probable),
            (10, Confidence::Exact),
        ];
        assert_eq!(rows, want, "{got:?}");
        let (got, _) = run_q(
            &[("m.rs", src)],
            "",
            "save",
            Some(("m.rs", &[])),
            Some((&owners, false)),
            None,
        );
        assert_eq!(
            got.iter().find(|g| g.1 == 8).map(|g| g.2),
            Some(Confidence::Exact)
        );
    }

    #[test]
    fn a_named_file_keeps_the_calls_of_files_calling_their_own_function() {
        let main = "fn helper() {}\nfn main() {\n helper();\n}\n";
        let g = "pub fn helper() {}\n";
        let n = "use crate::g::helper;\nfn nb() {\n helper();\n}\n";
        let files = [("main.rs", main), ("g.rs", g), ("n.rs", n)];
        let (got, _) = run_q(
            &files,
            "",
            "helper",
            Some(("g.rs", &[])),
            Some((&[], true)),
            Some("g.rs"),
        );
        let rows: Vec<&str> = got.iter().map(|g| g.0.as_str()).collect();
        assert_eq!(rows, ["n.rs"], "{got:?}");
    }

    #[test]
    fn a_bare_name_skips_the_calls_of_built_in_types() {
        let src = "pub struct Repo;\nimpl Repo { pub fn new() -> Repo { Repo } }\n\
                   fn go(w: &mut Vec<u8>) {\n let s = String::new();\n Repo::new();\n w.new();\n}\n";
        let owners = ["Repo".to_string()];
        let (got, _) = run_q(
            &[("m.rs", src)],
            "",
            "new",
            Some(("m.rs", &[])),
            Some((&owners, false)),
            None,
        );
        let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.1, g.2)).collect();
        assert_eq!(rows, [(5, Confidence::Exact)], "{got:?}");
    }

    #[test]
    fn an_outside_owner_lists_the_values_from_outside() {
        // `Path.join` (no repository `Path`): a value of another outside type's call may be one.
        let call = "use std::path::Path;\nfn go(start: &Path) {\n let cur = start.to_path_buf();\n \
                    cur.join(\"a\");\n}\n";
        let (got, unresolved) = run_q(
            &[("c.rs", call)],
            "Path",
            "join",
            Some(("none.rs", &[])),
            None,
            None,
        );
        let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.1, g.2)).collect();
        assert_eq!(
            (rows, unresolved),
            (vec![(4, Confidence::Unresolved)], 0),
            "{got:?}"
        );
    }

    #[test]
    fn a_local_bound_to_a_name_takes_its_label() {
        let call = "use crate::repo::Repo;\nfn go(o: Option<Repo>) {\n let r = Repo;\n r.save();\n \
                    if let Some(x) = o {\n  x.save();\n }\n}\n";
        let got = run(
            &[("repo.rs", REPO), ("c.rs", call)],
            "Repo",
            "save",
            Some(("repo.rs", &[])),
        );
        let rows: Vec<(usize, &str)> = got.iter().map(|g| (g.1, g.3.as_str())).collect();
        assert_eq!(rows, [(4, "Repo (static)"), (6, "Repo (param)")], "{got:?}");
    }

    #[test]
    fn modules_globbing_each_other_mean_the_same_declaration() {
        let m1 =
            "pub use crate::m2::*;\npub use crate::a::*;\npub fn f(r: Repo) {\n r.save();\n}\n";
        let m2 = "pub use crate::m1::*;\npub fn g(r: Repo) {\n r.save();\n}\n";
        let files = [("a.rs", REPO), ("b.rs", REPO), ("m1.rs", m1), ("m2.rs", m2)];
        let got = run(&files, "Repo", "save", Some(("a.rs", &[])));
        let rows: Vec<(&str, usize, Confidence)> =
            got.iter().map(|g| (g.0.as_str(), g.1, g.2)).collect();
        assert_eq!(
            rows,
            [
                ("m1.rs", 4, Confidence::Exact),
                ("m2.rs", 3, Confidence::Exact)
            ],
            "{got:?}"
        );
    }

    #[test]
    fn an_untyped_call_left_out_is_counted() {
        let call = "fn go(r: &R) {\n (*r).save();\n}\n";
        let other = "pub struct Other;\nimpl Other { pub fn save(&self) {} }\n";
        let files = [("repo.rs", REPO), ("c.rs", call), ("other.rs", other)];
        let (got, unresolved) = run_q(&files, "Repo", "save", Some(("repo.rs", &[])), None, None);
        assert_eq!((got.len(), unresolved), (0, 1), "{got:?}");
    }

    /// C++ rows as `(file, line, label, reason)` in the rules-only mode, the owner's
    /// definition the first symbol of the name in `def_file`.
    fn cxx(
        files: &[(&str, &str)],
        owner: &str,
        name: &str,
        def_file: &str,
    ) -> Vec<(usize, Confidence, String)> {
        let got = run(files, owner, name, Some((def_file, &[])));
        got.into_iter().map(|g| (g.1, g.2, g.3)).collect()
    }

    const CLIENTS: &str = "namespace billing {\nclass Client {\npublic:\n    void send(int n) {}\n};\n}\n\
                           namespace shipping {\nclass Client {\npublic:\n    void send(int n) {}\n};\n}\n";

    #[test]
    fn cxx_namespace_twins_are_told_apart() {
        let app = "#include \"clients.h\"\nusing billing::Client;\nvoid run(Client& c, shipping::Client& s) {\n    \
                   c.send(1);\n    s.send(2);\n}\nnamespace shipping {\nvoid go(Client& x) {\n    x.send(3);\n}\n}\n";
        let got = cxx(
            &[("clients.h", CLIENTS), ("app.cpp", app)],
            "Client",
            "send",
            "clients.h",
        );
        assert_eq!(
            got,
            [(4, Confidence::Exact, "billing.Client (param)".to_string())]
        );
    }

    #[test]
    fn cxx_header_declares_what_the_source_defines() {
        let h = "class Repo {\npublic:\n    void save(int n);\n    void run();\n};\n";
        let src = "#include \"repo.h\"\nvoid Repo::save(int n) {}\nvoid Repo::run() {\n    save(1);\n    \
                   this->save(2);\n}\nvoid go(Repo* r) {\n    r->save(3);\n}\n";
        let got = cxx(
            &[("repo.h", h), ("repo.cpp", src)],
            "Repo",
            "save",
            "repo.cpp",
        );
        let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.0, g.1)).collect();
        assert_eq!(
            rows,
            [
                (4, Confidence::Exact),
                (5, Confidence::Exact),
                (8, Confidence::Exact)
            ],
            "{got:?}"
        );
    }

    #[test]
    fn cxx_a_middle_override_is_the_owners_only_through_the_hierarchy() {
        let h = "class Base {\npublic:\n    virtual void save(int n) {}\n};\nclass Mid : public Base {\npublic:\n    \
                 void save(int n) override {}\n};\nclass Leaf : public Mid {};\nclass Other : public Base {};\n\
                 void go(Leaf l, Other o, Mid m) {\n    l.save(1);\n    o.save(2);\n    m.save(3);\n}\n";
        let got = cxx(&[("a.cpp", h)], "Base", "save", "a.cpp");
        let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.0, g.1)).collect();
        let (e, h) = (Confidence::Exact, Confidence::Hierarchy);
        assert_eq!(rows, [(12, h), (13, e), (14, h)], "{got:?}");
    }

    #[test]
    fn cxx_a_bare_call_in_a_class_without_the_method_is_the_free_function() {
        let src = "void save(int n) {}\nclass W {\npublic:\n    void f() {\n        save(1);\n    }\n};\n";
        let owners: Vec<String> = Vec::new();
        let (got, _) = run_q(
            &[("m.cpp", src)],
            "",
            "save",
            Some(("m.cpp", &[])),
            Some((&owners, true)),
            None,
        );
        let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.1, g.2)).collect();
        assert_eq!(rows, [(5, Confidence::Exact)], "{got:?}");
    }

    #[test]
    fn cxx_a_bare_call_in_a_method_is_typed_as_this_one() {
        let src = "class Decl;\nclass Node {\npublic:\n    Node* First() { return 0; }\n    Decl* ToDecl() { return 0; }\n    \
                   void f() {\n        First()->ToDecl();\n    }\n};\nclass Other {\npublic:\n    Decl* ToDecl() { return 0; }\n};\n";
        let got = cxx(&[("n.cpp", src)], "Node", "ToDecl", "n.cpp");
        assert_eq!(
            got,
            [(
                7,
                Confidence::Exact,
                "Node (inferred via First())".to_string()
            )]
        );
    }

    #[test]
    fn cxx_an_alias_in_a_header_and_make_unique_name_the_type() {
        let h = "#include <memory>\nclass Repo {\npublic:\n    void save(int n) {}\n};\ntypedef Repo RepoT;\nusing RepoA = Repo;\n";
        let src = "#include \"repo.h\"\nint main() {\n    RepoT t;\n    t.save(1);\n    RepoA a;\n    a.save(2);\n    \
                   auto u = std::make_unique<Repo>();\n    u->save(3);\n    return 0;\n}\n";
        let other = "class Other {\npublic:\n    void save(int n) {}\n};\n";
        let got = cxx(
            &[("repo.h", h), ("main.cpp", src), ("other.h", other)],
            "Repo",
            "save",
            "repo.h",
        );
        let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.0, g.1)).collect();
        assert_eq!(
            rows,
            [
                (4, Confidence::Exact),
                (6, Confidence::Exact),
                (8, Confidence::Exact)
            ],
            "{got:?}"
        );
    }

    #[test]
    fn cxx_a_local_named_parent_is_a_value() {
        let src = "class Node {\npublic:\n    Node* Last() { return 0; }\n};\nclass Other {\npublic:\n    Node* Last() { return 0; }\n};\n\
                   int main() {\n    {\n        Node* parent = 0;\n        parent->Last();\n    }\n    return 0;\n}\n";
        let got = cxx(&[("m.cpp", src)], "Node", "Last", "m.cpp");
        assert_eq!(got, [(12, Confidence::Exact, "Node (local)".to_string())]);
    }

    /// `(line, label)` of [`cxx`]'s rows.
    fn cxx_rows(files: &[(&str, &str)], owner: &str, def_file: &str) -> Vec<(usize, Confidence)> {
        let got = cxx(files, owner, "save", def_file);
        got.iter().map(|g| (g.0, g.1)).collect()
    }

    #[test]
    fn cxx_a_qualified_or_unparsed_call_in_a_method_is_no_this_call() {
        let src = [
            "namespace util { void save(int n) {} }",
            "void save(int n) {}",
            "class Client { public: static Client* make() { return 0; } void save(int n) {} };",
            "class Repo {",
            "public:",
            "    void save(int n) {}",
            "    void run() {",
            "        util::save(1);",
            "        ::save(2);",
            "        Client::make()->save(3);",
            "        save(4);",
            "    }",
            "};",
        ]
        .join("\n");
        let rows = cxx_rows(&[("r.cpp", &src)], "Repo", "r.cpp");
        assert_eq!(rows, [(11, Confidence::Exact)]);
    }

    #[test]
    fn cxx_base_and_self_are_values() {
        let src = [
            "class Repo { public: void save(int n) {} };",
            "class Root { public: void save(int n) {} };",
            "class Kid : public Root {",
            "public:",
            "    void work(Repo* base, Repo* self) {",
            "        base->save(1);",
            "        self->save(2);",
            "    }",
            "};",
        ]
        .join("\n");
        let got = cxx(&[("k.cpp", &src)], "Repo", "save", "k.cpp");
        let param = |l| (l, Confidence::Exact, "Repo (param)".to_string());
        assert_eq!(got, [param(6), param(7)]);
    }

    #[test]
    fn cxx_an_alias_is_meant_where_it_is_visible() {
        let repo = "class Repo { public: void save(int n) {} };\nnamespace detail {\nusing Base = Repo;\n}\n";
        let base = "class Base { public: void save(int n) {} };\n";
        let main = "#include \"base.hpp\"\nvoid go(Base& b) {\n    b.save(1);\n}\n";
        let uses = [
            "#include \"repo.hpp\"",
            "namespace detail {",
            "void f(Base& b) {",
            "    b.save(2);",
            "}",
            "}",
            "void g(detail::Base& d) {",
            "    d.save(3);",
            "}",
        ]
        .join("\n");
        let files = [
            ("repo.hpp", repo),
            ("base.hpp", base),
            ("main.cpp", main),
            ("use.cpp", &uses),
        ];
        let rows = |owner: &str, def: &str| -> Vec<(String, usize, Confidence)> {
            let got = run(&files, owner, "save", Some((def, &[])));
            let file = |p: &str| p.rsplit('/').next().unwrap_or("").to_string();
            got.into_iter().map(|g| (file(&g.0), g.1, g.2)).collect()
        };
        let e = Confidence::Exact;
        assert_eq!(
            rows("Repo", "repo.hpp"),
            [("use.cpp".to_string(), 4, e), ("use.cpp".to_string(), 8, e)]
        );
        assert_eq!(rows("Base", "base.hpp"), [("main.cpp".to_string(), 3, e)]);
    }

    const STATIC_TWINS: &str = "namespace billing {\nclass Client {\npublic:\n    static void save(int n) {}\n};\n}\n\
                                namespace shipping {\nclass Client {\npublic:\n    static void save(int n) {}\n};\n}\n";

    #[test]
    fn cxx_a_static_receiver_in_a_free_function_is_its_namespace_s_twin() {
        let app = "namespace shipping {\nvoid a() {\n    Client::save(1);\n}\n}\nnamespace billing {\nvoid z() {\n    Client::save(2);\n}\n}\n";
        let got = cxx(
            &[("clients.hpp", STATIC_TWINS), ("app.cpp", app)],
            "Client",
            "save",
            "clients.hpp",
        );
        assert_eq!(
            got,
            [(8, Confidence::Exact, "billing.Client (static)".to_string())]
        );
    }

    #[test]
    fn cxx_a_closed_namespace_block_no_longer_encloses() {
        let app = "namespace billing {\nvoid helper() {}\n}\nclass App {\n    void run() {\n        Client::save(1);\n    }\n};\n";
        let got = cxx(
            &[("clients.hpp", STATIC_TWINS), ("app.cpp", app)],
            "Client",
            "save",
            "clients.hpp",
        );
        // Outside both namespaces: either twin, only probably.
        let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.0, g.1)).collect();
        assert_eq!(rows, [(6, Confidence::Probable)], "{got:?}");
    }

    #[test]
    fn cxx_a_using_namespace_in_a_function_body_stays_there() {
        let app = "using namespace shipping;\nvoid run() {\n    Client::save(1);\n}\nvoid inner() {\n    using namespace billing;\n}\n\
                   void later() {\n    using namespace billing;\n    Client::save(2);\n}\n";
        let got = cxx(
            &[("clients.hpp", STATIC_TWINS), ("app.cpp", app)],
            "Client",
            "save",
            "clients.hpp",
        );
        let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.0, g.1)).collect();
        // `later` opens both: either twin, only probably.
        assert_eq!(rows, [(10, Confidence::Probable)], "{got:?}");
    }

    #[test]
    fn cxx_an_override_below_a_non_overriding_class_is_reached_through_it() {
        let src = [
            "class Base {",
            "public:",
            "    virtual void save(int n) {}",
            "};",
            "class Other : public Base {};",
            "class Sub : public Other {",
            "public:",
            "    void save(int n) override {}",
            "};",
            "class Multi : public Other {};",
            "class Plain { public: void save(int n) {} };",
            "class Kid : public Plain {};",
            "class Hider : public Plain { public: void save(int n) {} };",
            "void go(Other* o, Multi m, Kid k) {",
            "    o->save(1);",
            "    m.save(2);",
            "    k.save(3);",
            "}",
        ]
        .join("\n");
        let (e, h) = (Confidence::Exact, Confidence::Hierarchy);
        let files = [("a.cpp", src.as_str())];
        // `Multi` has no override below it; `Plain::save` is not virtual, so `Hider` hides it.
        assert_eq!(cxx_rows(&files, "Base", "a.cpp"), [(15, h), (16, e)]);
        assert_eq!(cxx_rows(&files, "Sub", "a.cpp"), [(15, h)]);
        assert_eq!(cxx_rows(&files, "Plain", "a.cpp"), [(17, e)]);
    }

    #[test]
    fn cxx_a_class_named_like_a_rust_wrapper_has_its_own_methods() {
        let h = "class Other { public: void save(int n) {} };\n\
                 template <class T> class Box {\npublic:\n    T get() { return T(); }\n    void save(int n) {}\n};\n";
        let src = "#include \"r.hpp\"\nint main() {\n    Box<Other> b;\n    b.get().save(1);\n    b.save(2);\n    return 0;\n}\n";
        let files = [("r.hpp", h), ("main.cpp", src)];
        assert_eq!(cxx_rows(&files, "Other", "r.hpp"), [(4, Confidence::Exact)]);
        assert_eq!(cxx_rows(&files, "Box", "r.hpp"), [(5, Confidence::Exact)]);
    }

    #[test]
    fn cxx_a_crtp_call_is_its_deriving_class_s() {
        let crtp = "template <class D> class Crtp {\npublic:\n    void run() { static_cast<D*>(this)->save(1); }\n};\n";
        let h = format!(
            "{crtp}class Impl : public Crtp<Impl> {{\npublic:\n    void save(int n) {{}}\n}};\n\
             class Repo {{ public: void save(int n) {{}} }};\n"
        );
        let files = [("c.hpp", h.as_str())];
        assert_eq!(cxx_rows(&files, "Impl", "c.hpp"), [(3, Confidence::Exact)]);
        assert_eq!(cxx_rows(&files, "Repo", "c.hpp"), []);
        // No class known to derive from it: any class's, only probably.
        let open = format!(
            "{crtp}class Repo {{ public: void save(int n) {{}} }};\nclass Other {{ public: void save(int n) {{}} }};\n"
        );
        let files = [("c.hpp", open.as_str())];
        assert_eq!(
            cxx_rows(&files, "Repo", "c.hpp"),
            [(3, Confidence::Probable)]
        );
    }

    #[test]
    fn cxx_a_call_on_a_cast_is_the_cast_class_s() {
        let src = [
            "class Node {",
            "public:",
            "    const Node* save(int n) const { return 0; }",
            "    Node* save(int n) {",
            "        return const_cast<Node*>(const_cast<const Node*>(this)->save(n));",
            "    }",
            "};",
            "class Handle { public: Node* save(int n) { return 0; } };",
        ]
        .join("\n");
        let files = [("n.hpp", src.as_str())];
        assert_eq!(cxx_rows(&files, "Node", "n.hpp"), [(5, Confidence::Exact)]);
        assert_eq!(cxx_rows(&files, "Handle", "n.hpp"), []);
    }

    #[test]
    fn cxx_a_middle_class_bringing_the_base_s_method_in_keeps_its_callers() {
        let src = [
            "class Base {",
            "public:",
            "    void save(int n) {}",
            "};",
            "class Mid : public Base {",
            "public:",
            "    using Base::save;",
            "    void save(const char* s) {}",
            "};",
            "class Leaf : public Mid {};",
            "void go(Leaf l, Mid m) {",
            "    l.save(1);",
            "    m.save(2);",
            "}",
        ]
        .join("\n");
        let h = Confidence::Hierarchy;
        assert_eq!(
            cxx_rows(&[("a.cpp", &src)], "Base", "a.cpp"),
            [(12, h), (13, h)]
        );
    }

    #[test]
    fn cxx_scopes_track_braces_past_comments_and_strings() {
        let src = "namespace a {\n// }\nconst char* s = \"}\";\nchar c = '}';\nnamespace {\nint x;\n}\n\
                   namespace b::c {\nusing namespace d;\n}\n}\nint tail;\n";
        let sc = cxx_scopes(src);
        let at = |w: &str| src.find(w).unwrap_or(0);
        assert_eq!(ns_in(Some(&sc), at("int x")), "a");
        assert_eq!(ns_in(Some(&sc), at("using namespace d")), "a.b.c");
        assert_eq!(ns_in(Some(&sc), at("int tail")), GLOBAL);
        let us: Vec<(&str, bool)> = (sc.usings.iter())
            .map(|(_, w, e)| (w.as_str(), *e < at("int tail")))
            .collect();
        assert_eq!(us, [("d", true)]);
    }

    #[test]
    fn cxx_scopes_count_one_preprocessor_branch_and_prefixed_char_literals() {
        let src = "namespace a {\n#if X\nvoid f() {\n#elif Y\n#ifdef Z\n{\n#endif\nvoid f(int) {\n\
                   #else\nvoid f(long) {\n#endif\n}\nchar c = L'}'; char d = u8'{';\nint n = 1'000;\n\
                   namespace b { int x; }\n}\nint tail;\n";
        let sc = cxx_scopes(src);
        let at = |w: &str| src.find(w).unwrap_or(0);
        assert_eq!(ns_in(Some(&sc), at("int n")), "a");
        assert_eq!(ns_in(Some(&sc), at("int x")), "a.b");
        assert_eq!(ns_in(Some(&sc), at("int tail")), GLOBAL);
    }

    #[test]
    fn cxx_alias_sites_skip_assignments_comparisons_and_variables() {
        let src = "int Store;\nStore = 1;\nif (Store == 2) {}\nusing Store = Repo;\n\
                   typedef struct { int Store; } Store;\nclass X { public: typedef Repo Store; };\n";
        let f = crate::lang::parse_file(Path::new("t.cpp"), src.as_bytes());
        let got: Vec<(usize, Option<(usize, usize)>)> = (f.iter())
            .flat_map(|f| &f.generics.aliases)
            .filter(|a| a.0 == "Store")
            .map(|a| (a.2, a.3))
            .collect();
        let body = src.find("{ public").unwrap_or(0);
        let want = [
            (src.find("using Store = Repo").unwrap_or(0), None),
            (
                src.find("typedef Repo Store").unwrap_or(0),
                Some((body, src.len() - 2)),
            ),
        ];
        assert_eq!(got, want);
    }

    /// Go rows (file, line, label, reason) for `owner.name` (`owner` empty: a function) defined
    /// in `def`; module `m` at `/x`, so `"m/billing"` is the directory `/x/billing`.
    fn go_rows(
        files: &[(&str, &str)],
        owner: &str,
        name: &str,
        def: &str,
    ) -> Vec<(String, usize, Confidence, String)> {
        let path = |p: &str| PathBuf::from(format!("/x/{p}"));
        let facts: Vec<FileFacts> = (files.iter())
            .filter_map(|(p, src)| crate::lang::parse_file(&path(p), src.as_bytes()))
            .collect();
        let pairs: Vec<(&FileFacts, &str)> =
            facts.iter().zip(files).map(|(f, (_, s))| (f, *s)).collect();
        let ctx: Vec<FileCtx> = (facts.iter())
            .map(|f| FileCtx {
                key: (f.path.parent().and_then(Path::file_name))
                    .map_or(String::new(), |n| n.to_string_lossy().into_owned()),
                external: HashSet::new(),
                crates: Vec::new(),
                pkgs: (f.imports.iter())
                    .map(|i| {
                        let d = i.module_path.strip_prefix("m/").map(path);
                        (i.local_name.clone(), d)
                    })
                    .collect(),
                lib: String::new(),
                dart: Vec::new(),
            })
            .collect();
        let at = (facts.iter().find(|f| f.path == path(def)))
            .and_then(|f| f.symbols.iter().find(|s| s.name == name))
            .map_or(0, |s| s.span.start_byte);
        let def_files = vec![(path(def), at)];
        let o = Only {
            ctx: &ctx,
            def_files: &def_files,
            bare: None,
            home: owner.is_empty().then(|| def_files[0].0.as_path()),
            langs: &[LangId::Go],
            headers: false,
            meant: None,
        };
        let (_, flags) = family(LangId::Go);
        let (hits, ..) = callers(&pairs, owner, name, flags, &HashSet::new(), Some(&o));
        let mut out: Vec<_> = (hits.into_iter())
            .filter_map(|(fi, ci, l, r)| {
                let line = facts.get(fi)?.calls.get(ci)?.line;
                Some((files.get(fi)?.0.to_string(), line, l, r))
            })
            .collect();
        out.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
        out
    }

    fn lines(rows: &[(String, usize, Confidence, String)]) -> Vec<(usize, Confidence)> {
        rows.iter().map(|r| (r.1, r.2)).collect()
    }

    const BILLING: &str = "package billing\n\ntype Client struct{}\n\nfunc (c *Client) Send() {}\n";

    #[test]
    fn go_twins_are_told_apart_by_package_and_renamed_import() {
        let app = "package app\n\nimport (\n\tb \"m/billing\"\n\t\"m/shipping\"\n)\n\n\
                   func run(x *b.Client, y shipping.Client) {\n\tx.Send()\n\ty.Send()\n\
                   \tz := &b.Client{}\n\tz.Send()\n}\n";
        let files = [
            ("billing/c.go", BILLING),
            ("shipping/c.go", &BILLING.replace("billing", "shipping")),
            ("app/app.go", app),
        ];
        let got = go_rows(&files, "Client", "Send", "billing/c.go");
        assert_eq!(
            lines(&got),
            [(9, Confidence::Exact), (12, Confidence::Exact)]
        );
        assert!(got[0].3.starts_with("billing.Client"), "{got:?}");
    }

    #[test]
    fn go_a_promoted_method_is_exact_unless_shadowed() {
        let src = "package a\n\ntype Base struct{}\n\nfunc (b *Base) Save() {}\n\n\
                   type Mid struct{ *Base }\n\ntype Top struct{ Mid }\n\n\
                   type Own struct{ Base }\n\nfunc (o Own) Save() {}\n\n\
                   func run(t Top, o Own) {\n\tt.Save()\n\to.Save()\n\to.Base.Save()\n}\n";
        let got = go_rows(&[("a/a.go", src)], "Base", "Save", "a/a.go");
        assert_eq!(
            lines(&got),
            [(16, Confidence::Exact), (18, Confidence::Exact)]
        );
    }

    #[test]
    fn go_interfaces_are_satisfied_by_method_sets() {
        let src = "package a\n\ntype Saver interface{ Save() }\n\n\
                   type Repo struct{}\n\nfunc (r *Repo) Save() {}\n\n\
                   type Other struct{}\n\nfunc (o *Other) Load() {}\n\n\
                   func run(s Saver, r *Repo) {\n\ts.Save()\n\tr.Save()\n}\n";
        let files = [("a/a.go", src)];
        // A call through the interface may reach the struct's method; the struct's own call
        // runs its own method, never the interface's (it compiles without `Saver.Save`).
        let repo = go_rows(&files, "Repo", "Save", "a/a.go");
        assert_eq!(
            lines(&repo),
            [(14, Confidence::Hierarchy), (15, Confidence::Exact)]
        );
        let saver = go_rows(&files, "Saver", "Save", "a/a.go");
        assert_eq!(lines(&saver), [(14, Confidence::Exact)]);
    }

    #[test]
    fn go_an_embedded_outside_interface_of_the_owner_s_name_is_only_probable() {
        let rd = "package rd\n\ntype Reader interface{ Read() string }\n";
        let app = "package app\n\nimport \"io\"\n\ntype Buf struct{ io.Reader }\n\n\
                   func f(b Buf, p []byte) {\n\tb.Read(p)\n}\n";
        let got = go_rows(
            &[("rd/rd.go", rd), ("app/app.go", app)],
            "Reader",
            "Read",
            "rd/rd.go",
        );
        assert_eq!(lines(&got), [(8, Confidence::Probable)]);
    }

    #[test]
    fn go_package_values_functions_and_multiple_results_type_receivers() {
        let model = "package model\n\ntype Category int\n\nconst (\n\tTools Category = iota\n\tFood\n)\n\n\
                     func (c Category) Label() string { return \"\" }\n\n\
                     func Parse(s string) (Category, error) { return Tools, nil }\n";
        let app = "package app\n\nimport (\n\t\"errors\"\n\t\"m/model\"\n)\n\n\
                   func run() {\n\tmodel.Tools.Label()\n\tmodel.Food.Label()\n\
                   \tc, err := model.Parse(\"x\")\n\t_ = err\n\tc.Label()\n\
                   \terrors.New(\"x\").Label()\n}\n";
        let files = [("model/m.go", model), ("app/app.go", app)];
        let got = go_rows(&files, "Category", "Label", "model/m.go");
        let e = Confidence::Exact;
        assert_eq!(lines(&got), [(9, e), (10, e), (13, e)]);
        // `model.Parse` is the package's function; `errors.New` an outside one.
        let parse = go_rows(&files, "", "Parse", "model/m.go");
        assert_eq!(lines(&parse), [(11, e)]);
    }

    #[test]
    fn go_generic_receivers_and_field_chains_are_typed() {
        let src = "package a\n\ntype Box[T any] struct{ v T }\n\nfunc (b *Box[T]) Get() T { return b.v }\n\n\
                   func NewBox[T any](v T) *Box[T] { return &Box[T]{v: v} }\n\n\
                   type Inner struct{ box *Box[int] }\n\ntype Outer struct{ in Inner }\n\n\
                   func run(o Outer) {\n\to.in.box.Get()\n\tb := NewBox(1)\n\tb.Get()\n}\n";
        let got = go_rows(&[("a/a.go", src)], "Box", "Get", "a/a.go");
        let e = Confidence::Exact;
        assert_eq!(lines(&got), [(14, e), (16, e)]);
    }

    #[test]
    fn go_embedded_names_keep_their_package() {
        assert_eq!(
            go_embedded("struct{ io.Reader }", "Reader"),
            Some("io.Reader")
        );
        assert_eq!(
            go_embedded("struct {\n\t*bar.Base\n\tx int\n}", "Base"),
            Some("bar.Base")
        );
        assert_eq!(
            go_embedded("interface {\n\tresource.Titled\n}", "Titled"),
            Some("resource.Titled")
        );
        // A named field's type and a longer name are no embedding of `Reader`.
        assert_eq!(go_embedded("struct{ r io.Reader }", "Reader"), None);
        assert_eq!(go_embedded("struct{ io.ReaderAt }", "Reader"), None);
        assert_eq!(go_embedded("struct{ Reader }", "Reader"), None);
    }

    #[test]
    fn go_a_function_field_of_a_wrapper_named_type_is_called() {
        // `Task` is a C# wrapper's name; Go's is a plain struct with a function-typed field.
        let src = "package a\n\ntype Task struct {\n\tRun func(n int) error\n}\n\n\
                   func tick(ts []*Task) {\n\tfor _, t := range ts {\n\t\tt.Run(1)\n\t}\n}\n";
        let got = go_rows(&[("a/a.go", src)], "Task", "Run", "a/a.go");
        assert_eq!(lines(&got), [(9, Confidence::Exact)]);
    }

    /// Dart rows (file, line, label, reason) for `owner.name` defined in `def`; files at
    /// `/x/lib/`, package `app`; libraries resolved as the session does (parts, exports and
    /// combinators), a URI no file answers undecided.
    fn dart_rows(
        files: &[(&str, &str)],
        owner: &str,
        name: &str,
        def: &str,
    ) -> Vec<(String, usize, Confidence, String)> {
        let path = |p: &str| PathBuf::from(format!("/x/lib/{p}"));
        let facts: Vec<FileFacts> = (files.iter())
            .filter_map(|(p, src)| crate::lang::parse_file(&path(p), src.as_bytes()))
            .collect();
        let pairs: Vec<(&FileFacts, &str)> =
            facts.iter().zip(files).map(|(f, (_, s))| (f, *s)).collect();
        let resolve = |from: &Path, uri: &str| -> Option<PathBuf> {
            let p = match uri.strip_prefix("package:app/") {
                Some(r) => path(r),
                None if uri.contains(':') => return None,
                None => from.parent()?.join(uri),
            };
            Some(match facts.iter().any(|f| f.path == p) {
                true => p,
                false => PathBuf::new(),
            })
        };
        let imports = |p: &Path| -> Vec<crate::ir::Import> {
            (facts.iter().find(|f| f.path == p)).map_or_else(Vec::new, |f| f.imports.clone())
        };
        let ctx: Vec<FileCtx> = (facts.iter())
            .map(|f| {
                let lib = (f.imports.iter().find(|i| i.local_name == "*partof"))
                    .and_then(|i| resolve(&f.path, &i.module_path))
                    .filter(|l| !l.as_os_str().is_empty())
                    .unwrap_or_else(|| f.path.clone());
                let mut dart = vec![DartLib {
                    prefix: String::new(),
                    file: Some(lib.clone()),
                    show: None,
                    hide: Vec::new(),
                }];
                for i in imports(&lib) {
                    if i.local_name.starts_with('*') && i.local_name != "*" {
                        continue;
                    }
                    let prefix = if i.local_name == "*" {
                        String::new()
                    } else {
                        i.local_name
                    };
                    let (show, hide) = dart_combinator(&i.original_name);
                    let mut stack = vec![(resolve(&lib, &i.module_path), show, hide)];
                    while let Some((file, show, hide)) = stack.pop() {
                        for e in file.iter().flat_map(|f| imports(f)) {
                            if e.local_name != "*export" {
                                continue;
                            }
                            let (s2, h2) = dart_combinator(&e.original_name);
                            let s = match (&show, s2) {
                                (Some(a), Some(b)) => {
                                    Some(b.into_iter().filter(|n| a.contains(n)).collect())
                                }
                                (a, b) => a.clone().or(b),
                            };
                            let h = hide.iter().cloned().chain(h2).collect();
                            let from = file.clone().unwrap_or_default();
                            stack.push((resolve(&from, &e.module_path), s, h));
                        }
                        dart.push(DartLib {
                            prefix: prefix.clone(),
                            file,
                            show,
                            hide,
                        });
                    }
                }
                let pkgs = (dart.iter().filter(|l| !l.prefix.is_empty()))
                    .map(|l| (l.prefix.clone(), l.file.clone()))
                    .collect();
                FileCtx {
                    key: f
                        .path
                        .file_stem()
                        .map_or(String::new(), |s| s.to_string_lossy().into_owned()),
                    external: HashSet::new(),
                    crates: Vec::new(),
                    pkgs,
                    lib: lib.to_string_lossy().into_owned(),
                    dart,
                }
            })
            .collect();
        let at = (facts.iter().find(|f| f.path == path(def)))
            .and_then(|f| f.symbols.iter().find(|s| s.name == name))
            .map_or(0, |s| s.span.start_byte);
        let def_files = vec![(path(def), at)];
        let o = Only {
            ctx: &ctx,
            def_files: &def_files,
            bare: None,
            home: owner.is_empty().then(|| def_files[0].0.as_path()),
            langs: &[LangId::Dart],
            headers: false,
            meant: None,
        };
        let (_, flags) = family(LangId::Dart);
        let (hits, ..) = callers(&pairs, owner, name, flags, &HashSet::new(), Some(&o));
        let mut out: Vec<_> = (hits.into_iter())
            .filter_map(|(fi, ci, l, r)| {
                let line = facts.get(fi)?.calls.get(ci)?.line;
                Some((files.get(fi)?.0.to_string(), line, l, r))
            })
            .collect();
        out.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
        out
    }

    fn file_lines(rows: &[(String, usize, Confidence, String)]) -> Vec<(&str, usize, Confidence)> {
        rows.iter().map(|r| (r.0.as_str(), r.1, r.2)).collect()
    }

    const DART_A: &str = "class Repo {\n  void save() {}\n}\n";

    #[test]
    fn dart_twins_follow_imports_prefixes_exports_and_parts() {
        let main = "import 'b.dart';\nimport 'a.dart' as pa;\nvoid run() {\n  Repo().save();\n  \
                    pa.Repo().save();\n  final r = pa.Repo();\n  r.save();\n}\n";
        // `hub.dart` hides a's `Repo`: b's is seen through it.
        let hub = "export 'a.dart' hide Repo;\nexport 'b.dart';\n";
        let via = "import 'package:app/hub.dart';\nvoid go(Repo r) {\n  r.save();\n}\n";
        let lib = "import 'a.dart';\npart 'p.dart';\n";
        let part = "part of 'lib.dart';\nvoid inPart() {\n  Repo().save();\n}\n";
        let files = [
            ("a.dart", DART_A),
            ("b.dart", DART_A),
            ("main.dart", main),
            ("hub.dart", hub),
            ("via.dart", via),
            ("lib.dart", lib),
            ("p.dart", part),
        ];
        let got = dart_rows(&files, "Repo", "save", "a.dart");
        let want = [
            ("main.dart", 5, Confidence::Exact),
            ("main.dart", 7, Confidence::Exact),
            ("p.dart", 3, Confidence::Exact),
        ];
        assert_eq!(file_lines(&got), want, "{got:?}");
        let got = dart_rows(&files, "Repo", "save", "b.dart");
        let want = [
            ("main.dart", 4, Confidence::Exact),
            ("via.dart", 3, Confidence::Exact),
        ];
        assert_eq!(file_lines(&got), want, "{got:?}");
    }

    #[test]
    fn dart_mixins_and_middle_overrides_decide_hierarchy() {
        let src = "mixin M {\n  void ship() {}\n}\nclass Base {\n  void ship() {}\n}\n\
                   class Order extends Base with M {}\nclass Mid extends Base {\n  void ship() {}\n}\n\
                   class Leaf extends Mid {}\nclass Plain extends Base {}\n\
                   void run(Order o, Leaf l, Plain p) {\n  o.ship();\n  l.ship();\n  p.ship();\n}\n";
        let files = [("app.dart", src)];
        let got = dart_rows(&files, "M", "ship", "app.dart");
        assert_eq!(lines(&got), [(14, Confidence::Exact)], "{got:?}");
        let at = |o: &str| lines(&dart_rows(&files, o, "ship", "app.dart"));
        // Base's `ship` runs on a Plain only; M's runs on an Order, Mid's on a Leaf.
        let want = [
            (14, Confidence::Hierarchy),
            (15, Confidence::Hierarchy),
            (16, Confidence::Exact),
        ];
        assert_eq!(at("Base"), want);
        assert_eq!(at("Mid"), [(15, Confidence::Exact)]);
    }

    #[test]
    fn dart_receivers_are_typed_from_syntax() {
        let src = "class Order {\n  Order();\n  Order.named();\n  factory Order.make() => Order();\n  \
                   static Order of() => Order();\n  void ship() {}\n  void pack() {}\n}\n\
                   class Other {\n  void ship() {}\n}\nclass Repo {\n  Order get current => Order();\n  \
                   late Order last;\n  Future<Order> load() async => Order();\n}\n\
                   final top = Order();\n\
                   void run(Repo r, List<Order> xs, Map<String, Order> m, Other x) async {\n  \
                   final a = Order.named();\n  a.ship();\n  var b = Order.make();\n  b.ship();\n  \
                   Order.of().ship();\n  r.current.ship();\n  r.last.ship();\n  \
                   (await r.load()).ship();\n  for (final o in xs) {\n    o.ship();\n  }\n  \
                   m['k']!.ship();\n  top.ship();\n  Order()\n    ..pack()\n    ..ship();\n  \
                   const c = Order();\n  r.current?.ship();\n  x.ship();\n  xs.forEach((o) => o.ship());\n}\n";
        let got = dart_rows(&[("app.dart", src)], "Order", "ship", "app.dart");
        let want: Vec<(usize, Confidence)> = [20, 22, 23, 24, 25, 26, 28, 30, 31, 34, 36, 38]
            .into_iter()
            .map(|l| (l, Confidence::Exact))
            .collect();
        assert_eq!(lines(&got), want, "{got:?}");
    }

    #[test]
    fn dart_bare_calls_mean_the_lexical_function_and_arity_filters_nothing() {
        let src = "void log() {}\nclass Base {\n  void log() {}\n  void save() {}\n}\n\
                   class Sub extends Base {\n  void go() {\n    log();\n    save(1, 2);\n  }\n}\n";
        let files = [("app.dart", src)];
        assert_eq!(lines(&dart_rows(&files, "Base", "log", "app.dart")), []);
        assert_eq!(
            lines(&dart_rows(&files, "", "log", "app.dart")),
            [(8, Confidence::Exact)]
        );
        assert_eq!(
            lines(&dart_rows(&files, "Base", "save", "app.dart")),
            [(9, Confidence::Exact)]
        );
    }

    #[test]
    fn dart_functions_follow_prefixes_and_their_library() {
        let util = "void helper() {}\nclass Store {\n  void save() {}\n}\n";
        let other = "void helper() {}\n";
        let main = "import 'util.dart' as u;\nimport 'other.dart';\nvoid run() {\n  u.helper();\n  \
                    helper();\n  u.Store().save();\n}\n";
        let files = [
            ("util.dart", util),
            ("other.dart", other),
            ("main.dart", main),
        ];
        let got = dart_rows(&files, "", "helper", "util.dart");
        assert_eq!(
            file_lines(&got),
            [("main.dart", 4, Confidence::Exact)],
            "{got:?}"
        );
        let got = dart_rows(&files, "", "helper", "other.dart");
        assert_eq!(
            file_lines(&got),
            [("main.dart", 5, Confidence::Exact)],
            "{got:?}"
        );
        let got = dart_rows(&files, "Store", "save", "util.dart");
        assert_eq!(
            file_lines(&got),
            [("main.dart", 6, Confidence::Exact)],
            "{got:?}"
        );
    }

    #[test]
    fn dart_unknown_receivers_and_extensions() {
        let src = "class Order {\n  void ship() {}\n}\nextension Fmt on Order {\n  void label() {}\n}\n\
                   void run(o, Order p) {\n  o.ship();\n  p.label();\n  'x'.label();\n}\n";
        let files = [("app.dart", src)];
        let got = dart_rows(&files, "Order", "ship", "app.dart");
        assert_eq!(lines(&got), [(8, Confidence::Unresolved)], "{got:?}");
        let got = dart_rows(&files, "Fmt", "label", "app.dart");
        assert_eq!(lines(&got), [(9, Confidence::Exact)], "{got:?}");
        // Another type defining the name keeps an unknown receiver out.
        let two = format!("{src}class Other {{\n  void ship() {{}}\n}}\n");
        assert_eq!(
            lines(&dart_rows(
                &[("app.dart", &two)],
                "Order",
                "ship",
                "app.dart"
            )),
            []
        );
    }

    #[test]
    fn dart_super_calls_bind_statically_and_closures_take_written_function_types() {
        let src = "class Base {\n  void save() {}\n}\nclass Mid extends Base {\n  void save() {\n    \
                   super.save();\n  }\n}\nclass Leaf extends Mid {\n  void save() {\n    super.save();\n  \
                   }\n}\nclass Other extends Base {\n  void go() {\n    super.save();\n  }\n}\n\
                   void each(void Function(Mid m) f) {}\nvoid run() {\n  each((m) => m.save());\n}\n";
        let files = [("app.dart", src)];
        let at = |o: &str| lines(&dart_rows(&files, o, "save", "app.dart"));
        // `super.save()` in Leaf runs Mid's, in Mid and Other Base's. `m` is a Mid: for Base a
        // subtype overriding it, for Leaf a supertype it may be; for Mid exact (as in C++, a
        // receiver of the owner's own type).
        let want = [
            (6, Confidence::Exact),
            (11, Confidence::Hierarchy),
            (16, Confidence::Exact),
            (21, Confidence::Hierarchy),
        ];
        assert_eq!(at("Base"), want);
        assert_eq!(
            at("Mid"),
            [(11, Confidence::Exact), (21, Confidence::Exact)]
        );
        assert_eq!(at("Leaf"), [(21, Confidence::Hierarchy)]);
    }
}
