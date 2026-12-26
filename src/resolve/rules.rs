//! Receiver-typing rules as Datalog, evaluated with `datafrog`: they decide every caller of the
//! languages [`LangId::typed_by_rules`] names; `calls.rs` matches the calls of the others by hand.
//! C# (`terms.rs`) and TypeScript/JavaScript (`ts.rs`) evaluate theirs expression by expression.
//!
//! The facts are the extractors' `FileFacts`, flattened into relations over ids: strings are
//! interned per run, receiver and type-source trees become expression nodes (`E*` relations).
//! The string functions the rules call (`head`, `targ`, `elem`, `is_type_name`) are relations
//! precomputed over every interned string. Each rule's Datalog text stands above the code that
//! implements it; `datafrog` has no rule syntax, so a rule is a join, an antijoin or a filter.
//! Negation is stratified by hand: a negated relation is complete before any rule reads it.
//!
//! Types are raw type texts, compared by their last path segment (`head`) like the resolver.

mod cxx;
mod dart;
mod facts;
mod go;
mod homes;
mod rust;
mod solve;
mod terms;
pub(super) mod ts;
mod types;

#[cfg(test)]
mod tests;

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

use self::cxx::{
    crtp_call, cxx_cast, dot_call, foreign_ns, method_call, path_call, qualified_call, scope_of,
};
use self::facts::{Builder, Consts, Funcs, Id, Input, Strings, lambda_types};
use self::go::{go_literal, go_method_sig, go_sigs_compatible};
use self::rust::{FnRef, fn_ref, is_free_fn, mod_at, mod_imports};
use self::solve::solve;
use self::types::{CXX_ELEM_METHODS, ELEM_METHODS, JAVA_LANG, PASSTHROUGH, RUST_COLL_OWN};
use crate::ir::{
    ArgExpr, COLLECT_ELEMS, CallSite, FileFacts, INDEX_POINTER, LangId, ReceiverExpr, RustImplied,
    SymbolDef, SymbolKind, TypeDef, TypeKind,
};
use crate::lang::csharp::STATIC_USING;
use crate::resolve::names::code_lang;
use crate::resolve::tables;
use crate::resolve::twins::match_ns;
use crate::resolve::{Confidence, in_module, module_dir_name};

pub(super) use self::dart::dart_combinator;
pub(super) use self::facts::{type_source, written_super};
pub(super) use self::go::go_pkg;
pub(super) use self::homes::{ANY, DartLib, FileCtx, Homes, LIB, PARAM};
pub(super) use self::rust::{alias_home, calls_std, module_homes, names_variant};

/// Whether a collection, optional, string or the like of a language's library has a member of
/// this name, by the lists kept for the element types; a list kept for one language stands for
/// those without their own.
pub(super) fn library_member(name: &str) -> bool {
    [
        tables::COLLECTION_OWN_METHODS,
        tables::ELEMENT_PRESERVING_METHODS,
        tables::CS_OBJECT_METHODS,
        tables::CS_ELEMENT,
        tables::CS_DICT_VALUE,
        tables::CS_SEQUENCE,
        tables::CS_STRING_STRING,
        crate::lang::ELEMENT_LAMBDA_METHODS,
        crate::lang::COMPARATOR_METHODS,
        crate::impact::GENERIC_BARE_NAMES,
        tables::TRIVIAL_CALLEE_NAMES,
        ELEM_METHODS,
        PASSTHROUGH,
        RUST_COLL_OWN,
    ]
    .iter()
    .copied()
    .chain(tables::CS_FRAMEWORK_TYPES.iter().map(|t| t.3))
    .any(|l| l.iter().any(|m| m.eq_ignore_ascii_case(name)))
        || ts::array_own(name)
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
        nominal: matches!(l, Java | CSharp),
        java: l == Java,
    };
    match l {
        TypeScript | JavaScript => (&[TypeScript, JavaScript], f(false, false, false)),
        C | Cpp => (&[C, Cpp], f(this, false, false)),
        // Kotlin and Scala declarations type Java calls; their own calls are not judged here.
        Java => (&[Java, Kotlin, Scala], f(this, false, false)),
        // VB.NET declarations too, as Kotlin's for Java.
        CSharp => (&[CSharp, VisualBasic], f(this, false, ext)),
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
    /// Java and C# in the rules-only mode: a class has one superclass and written generics, a
    /// call binds to the first declaration up from the static type, a bare one to the innermost
    /// enclosing type that has it, and the session decides the homes of types ([`Only::pin`]).
    nominal: bool,
    /// Java in the rules-only mode: its library (`java.lang`, Lombok, generic repositories).
    java: bool,
}

/// Whether the call `c` of `name` is written with no receiver: the source at it reads the name.
fn bare_written(src: &str, c: &CallSite, name: &str) -> bool {
    src.get(c.byte_offset..)
        .is_some_and(|r| r.starts_with(name))
}

/// Whether the rules' type functions see through a type of this name (`Box<T>` reads as `T`).
pub(super) fn is_wrapper(name: &str) -> bool {
    types::WRAPPERS.contains(&name) || types::CXX_WRAPPERS.contains(&name)
}

/// Whether the rules decide the call sites of `f`: a file of `langs`, or with `headers` a C
/// header (`.h`, parsed as C++).
pub(super) fn decided(langs: &[LangId], headers: bool, f: &FileFacts) -> bool {
    let h = || (f.path.extension()).is_some_and(|x| x.eq_ignore_ascii_case("h"));
    langs.contains(&code_lang(f.lang)) || headers && f.lang == LangId::C && h()
}

/// A call the rules found: file index, call index, label, reason.
type Hit = (usize, usize, Confidence, String);
/// What [`callers`] returns.
pub(super) struct Callers {
    pub(super) hits: Vec<Hit>,
    /// The type and function names whose declarations the rules looked up.
    pub(super) wants: Vec<String>,
    /// The receiver types looked up as aliases only.
    pub(super) aliases: Vec<String>,
    /// The calls of the name left out with a receiver of unknown type: file and call index.
    pub(super) unresolved: Vec<(usize, usize)>,
    /// C#: the types of the arguments of each hit, by file and call index.
    pub(super) arg_types: HashMap<(usize, usize), Vec<Option<String>>>,
}

/// What [`solve`] finds; `arg_types` by call.
struct Solved {
    hits: Vec<Ruled>,
    by: HashMap<Id, By>,
    arg_types: HashMap<Id, Vec<Option<String>>>,
    wants: Vec<Id>,
    aliases: Vec<Id>,
    unresolved: Vec<Id>,
}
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
    /// Rust: the only files whose calls are judged, while declarations of a common name's
    /// receivers load (`MAX_SIDE_CALLS`).
    pub(super) judged: Option<&'a HashSet<PathBuf>>,
    /// The twin the query names (`billing.Client.send`): its home, a C++ namespace.
    pub(super) meant: Option<&'a str>,
    /// The declarations of the owner's twin the query names, when it names one.
    pub(super) named: Option<&'a [(PathBuf, usize)]>,
    /// Java, C#: what the type name written in file `fi` at a byte means, pinned to its home
    /// (`QuerySession::rule_pin`); `None` when it stays as written.
    pub(super) pin: Option<PinFn<'a>>,
    /// Java, C#: whether the call takes the method (`QuerySession::rule_fit`, `java_unfit`);
    /// `None` when open.
    pub(super) fits: Option<FitFn<'a>>,
    /// The owners of the query's definitions: Java lists a queried field's Lombok builder
    /// setter (`PostBuilder.content` for `Post.content`), so that type is a queried owner too.
    pub(super) owners: &'a [String],
    /// The query names its parameter types (`T.m(int)`): the overload choice over the rules'
    /// rows tells same-arity overloads apart.
    pub(super) signed: bool,
    /// Whether a call that passes another number of arguments still counts as maybe the
    /// queried method's: `impact` asks for the callers a new signature breaks.
    pub(super) any_count: bool,
    /// C#: the queried `Ex.X` is also the explicit `void IEx.X()` of `Ex` beside a public `X`.
    pub(super) explicit_too: bool,
    /// No query for callers: the type of each site's receiver, as a member of the site's name
    /// is looked up on it; with an empty name, of the receiver as a value (`List<Order>`). Each
    /// answer's call index is the ask's, its reason `T@home (how)`.
    pub(super) asks: Option<&'a [Ask]>,
}

/// An expression whose type is asked for: its file and a site with it as the receiver.
pub(super) type Ask = (PathBuf, CallSite);

/// `(file index, type name as written, byte offset)` to the pinned name.
pub(super) type PinFn<'a> = &'a dyn Fn(usize, &str, usize) -> Option<String>;

/// `(file, call, file, symbol)`, indices, and the types of the call's arguments, by simple name, to
/// whether they fit the method and it
/// is accessible there.
pub(super) type FitFn<'a> =
    &'a dyn Fn(usize, usize, usize, usize, &[Option<String>]) -> Option<bool>;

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
    /// C#: the `out var` of a call.
    Out(Id),
    Read(Id),
    /// A local read for its value's: a call's result, a field, a construction (`how_ty`).
    Bound(Id),
    Element,
    Ty(Id),
    /// Dart: an extension's member on a receiver of unknown type.
    ExtOn,
    /// Java: a conditional expression's operands.
    Either,
    Other,
}

/// C#: what a call is bound by, other than its receiver's own methods.
#[derive(Clone, Copy)]
enum By {
    Extension,
    /// A conversion to this type.
    Conversion(Id),
    /// A `dynamic` receiver: at run time.
    Dynamic,
}

/// A bare call of an `as` alias of `name`, written in a file that imports it.
pub(super) fn aliased_call(f: &FileFacts, c: &CallSite, name: &str) -> bool {
    if f.lang != LangId::Rust {
        return code_lang(f.lang).is_ts_js() && ts::may_alias(f, c, name);
    }
    c.receiver.is_none()
        && f.imports.iter().any(|i| {
            i.local_name == c.callee_name
                && i.original_name == name
                && i.local_name != i.original_name
        })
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
    only: Option<&Only<'a>>,
) -> Callers {
    let cxx = flags.cxx && only.is_some();
    let go = flags.go && only.is_some();
    let dart = flags.dart && only.is_some();
    let rust = flags.trait_supers && only.is_some();
    let nominal = flags.nominal && only.is_some();
    let java = flags.java && only.is_some();
    let homes = only.map(|o| {
        let mut h = Homes::new(files, o.ctx, cxx, go, dart);
        h.session = o.pin.filter(|_| nominal);
        h
    });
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
        nominal,
        sams: match nominal {
            true => lambda_types(files),
            false => HashMap::new(),
        },
        type_params: (files.iter().filter(|_| nominal))
            .flat_map(|(f, _)| &f.generics.params)
            .map(|(t, ps)| (t.as_str(), ps.as_slice()))
            .collect(),
        sym_base: 0,
        arg_depth: 0,
        sites: (0, HashMap::new()),
        chain_memo: HashMap::new(),
        links: HashMap::new(),
        site_memo: HashMap::new(),
        last_site: 0,
        trait_supers: flags.trait_supers,
        rust_star: HashMap::new(),
        cxx_ptrs: HashMap::new(),
        cxx_ptr_fields: (files.iter().flat_map(|(f, _)| &f.generics.cxx_ptrs))
            .filter(|p| p.0.is_none())
            .map(|p| p.1.as_str())
            .collect(),
        deref_q: rust && matches!(name, "deref" | "deref_mut"),
        tparams: Vec::new(),
    };
    let owner_trait = rust
        && files
            .iter()
            .any(|(f, _)| (f.types.iter()).any(|t| t.name == owner && t.kind == TypeKind::Trait));
    let mut sites = Vec::new();
    let mut path_calls = HashSet::new();
    let mut qual_calls = HashSet::new();
    let mut dot_calls = HashSet::new();
    let mut lex = Vec::new();
    let mut sym_base: Id = 0;
    let mut bases: Vec<Id> = Vec::with_capacity(files.len());
    let asks = only.and_then(|o| o.asks);
    let mut asked: HashMap<&Path, Vec<(usize, &CallSite)>> = HashMap::new();
    for (i, (path, c)) in asks.unwrap_or_default().iter().enumerate() {
        asked.entry(path).or_default().push((i, c));
    }
    // A top-level variable of the name: a bare call may mean it, so a shadowing one does not.
    let variable = files.iter().any(|(f, _)| {
        (f.symbols.iter())
            .any(|s| s.name == name && s.owner_type.is_none() && s.kind == SymbolKind::Variable)
            || f.top_locals.iter().any(|l| l.name == name)
    });
    // Rust: the other names files give the queried function.
    let free_fn = rust && owner.is_empty();
    let aliases: HashSet<&str> = (files.iter().filter(|_| free_fn))
        .flat_map(|(f, _)| &f.imports)
        .filter(|i| i.original_name == name && i.local_name != name && i.local_name != "_")
        .map(|i| i.local_name.as_str())
        .collect();
    let mut shadowed: HashSet<Id> = HashSet::new();
    let foreign = match cxx && name == owner && !name.is_empty() {
        true => foreign_ns(files, owner),
        false => HashSet::new(),
    };
    for (fi, (f, src)) in files.iter().enumerate() {
        let decided = only.is_none_or(|o| decided(o.langs, o.headers, f));
        // Rust: a bare `g()` where the file imports `use p::m as g` (also a `pub use` that a glob
        // re-exports) calls `m`.
        // Site(c) <- Flag(4), CallBare(c), CallName(c, g), CallFile(c, fi), Import(fi, g, m), Query(_, m).
        // An alias made in another file (`pub use inner::m as g`) counts where `fn_ref` leads
        // from the call to it.
        // shortcut: a file that never writes `m` is no candidate; upgrade with a candidate scan
        // of the alias.
        let site = |c: &&CallSite| {
            decided
                && (c.callee_name == name
                    || rust && aliased_call(f, c, name)
                    || c.receiver.is_none() && aliases.contains(c.callee_name.as_str()))
        };
        // Go: a method value (`f := t.M`, `r.Get(p, h.List)`) is judged as a call of it; its
        // index follows the calls'.
        // Rust: an implied call (`for` loop) is a method ref the source does not write.
        // A function used as a value (`.map(parse)`) is one with no receiver.
        let judged = |r: &&CallSite| go || rust && r.receiver.is_none() == owner.is_empty();
        let implied: HashMap<usize, &RustImplied> = (f.generics.rust_implied.iter())
            .filter(|r| r.callee == name)
            .map(|r| (r.at, r))
            .collect();
        let mut hot = vec![false; f.symbols.len()];
        let listed: Vec<(usize, &CallSite)> = match asks {
            Some(_) => asked.remove(f.path.as_path()).unwrap_or_default(),
            None if only
                .and_then(|o| o.judged)
                .is_some_and(|j| !j.contains(&f.path)) =>
            {
                Vec::new()
            }
            None => (f.calls.iter().chain(&f.method_refs).enumerate())
                .filter(|(i, c)| (*i < f.calls.len() || judged(c)) && site(c))
                .collect(),
        };
        for (_, c) in &listed {
            if let Some(h) = c.enclosing_symbol.and_then(|i| hot.get_mut(i)) {
                *h = true;
            }
        }
        // A parameter or local variable `n` in scope at the call.
        let is_local = |c: &CallSite, n: &str| {
            (c.enclosing_symbol.and_then(|i| f.symbols.get(i))).is_some_and(|s| {
                let at = c.byte_offset;
                s.params.iter().any(|p| p.name == n)
                    || (s.locals.iter()).any(|l| {
                        l.name == n
                            && l.decl_byte < at
                            && l.scope_span.start_byte <= at
                            && at <= l.scope_span.end_byte
                    })
            })
        };
        b.fi = fi;
        bases.push(sym_base);
        b.load_file(f, src, sym_base, &hot, fi as Id);
        for (ci, c) in listed {
            let id = sites.len() as Id;
            // CallName(c, m) <- Ask(c), (m the member read on the receiver).
            let name = match asks {
                Some(_) => {
                    let m = b.s.id(&c.callee_name);
                    b.i.call_name.insert(id, m);
                    c.callee_name.as_str()
                }
                None => name,
            };
            let imp = (ci >= f.calls.len() && rust)
                .then(|| implied.get(&c.byte_offset))
                .flatten();
            if let Some(r) = imp {
                // Implied(c, g) <- Flag(4), (an implied site of trait g); Weak(c) <- (a guess).
                b.i.implied.insert(id, b.s.id(&r.via));
                if r.weak {
                    b.i.weak.insert(id);
                }
                if matches!(r.callee.as_str(), "deref" | "deref_mut") {
                    b.i.deref_site.insert(id);
                    let mutable = r.callee == "deref_mut";
                    match r.member.is_empty() {
                        true => {
                            b.i.deref_star.insert(id);
                        }
                        false => {
                            let mem = b.s.id(&r.member);
                            match r.arg {
                                Some(_) if is_local(c, &r.member) => {}
                                Some(i) => b.i.coerce.push((id, mem, i)),
                                None => b.i.deref_use.push((id, mem, r.call, mutable)),
                            }
                        }
                    }
                }
            } else if ci >= f.calls.len() && asks.is_none() {
                b.i.ref_site.insert(id);
            }
            let top = sym_base + f.symbols.len() as Id;
            let s = c.enclosing_symbol.map_or(top, |i| sym_base + i as Id);
            b.i.call_file.push((id, fi as Id));
            if nominal {
                b.i.call_argc.insert(id, c.args.len());
            }
            b.at = c.byte_offset;
            if let Some(t) = &c.enclosing_type {
                let t = b.t(t);
                b.i.call_in.push((id, t));
            }
            // CallExpr(c, x) <- Flag(csharp), Call(c, m).
            if b.is_cs() {
                let at = c.byte_offset;
                let r = c.receiver.as_ref().map(|r| b.recv(r, s, at));
                let x = b.call_on(r, None, &c.callee_name, s, at, Some(c.args.len()));
                b.i.call_expr.push((id, x));
                let space = f.generics.cs_space(at).unwrap_or_default();
                b.i.call_space.insert(id, space);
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
                .filter(|_| lexical && asks.is_none());
            let own = |s: &SymbolDef| match ext {
                Some(e) => s.trait_name.as_deref() == Some(e),
                None => s.trait_name.is_none() && s.owner_type == c.enclosing_type,
            };
            let declared = f.symbols.iter().any(|s| s.name == name && own(s))
                || (f.types.iter().filter(|_| ext.is_none()))
                    .filter(|t| Some(&t.name) == c.enclosing_type.as_ref())
                    .any(|t| t.fields.iter().any(|fd| fd.name == name));
            // Dart, Go, Rust: a bare `m()` of a parameter, local variable or local function `m`
            // calls that value, no member nor top-level function.
            // LocalCall(c) <- (Flag(dart) or Flag(go) or Flag(4)), BareName(c), CallAt(c, s, at),
            //     (ParamName(s, m) or Local(s, m, d, hi, _), (d < at && at <= hi)).
            let bare = lexical
                || c.receiver.is_none()
                    && (src.get(c.byte_offset..)).is_some_and(|r| r.starts_with(name));
            // A bare name that no member and no function declares means that value: listed.
            let undeclared = !variable
                && (only.and_then(|o| o.bare))
                    .is_some_and(|(owners, free)| owners.is_empty() && !free);
            if (dart || go || rust) && bare && is_local(c, name) && !undeclared {
                shadowed.insert(id);
                sites.push((fi, ci));
                continue;
            }
            // Java, C#: `new T(..)`, `super(..)`, `this(..)`: a receiver-less call named like the
            // queried owner constructs the type the name means at the site.
            // CallRecv(c, e), ETy(e, t), New(c) <- Flag(nominal), Query(o, o), CallName(c, o), !Recv(c).
            // Any other `new T(..)` is no call of a member `T`.
            if nominal && c.receiver.is_none() && !owner.is_empty() {
                if name == owner {
                    let e = b.ty(&c.callee_name, s, c.byte_offset);
                    b.i.call_recv.push((id, e));
                    b.i.go_new.insert(id);
                }
                sites.push((fi, ci));
                continue;
            }
            // C++: `User(1)`, `new User(1)`, `User u(1)` construct the type the name means there.
            // `Ui::User` of a namespace that has no such type here is another type.
            // CallRecv(c, e), ETy(e, t), New(c) <- Flag(5), Query(o, o), CallName(c, o),
            //     (!Recv(c) or This(c)), !ForeignNs(scope(c)).
            if cxx && name == owner && matches!(c.receiver, None | Some(ReceiverExpr::This)) {
                if scope_of(src, c.byte_offset, name).is_none_or(|q| !foreign.contains(q)) {
                    let e = b.ty(&c.callee_name, s, c.byte_offset);
                    b.i.call_recv.push((id, e));
                    b.i.go_new.insert(id);
                }
                sites.push((fi, ci));
                continue;
            }
            // The source at the call reads the name as written (an alias for a Rust `use .. as`).
            match &c.receiver {
                Some(_) if let Some(e) = ext.filter(|_| declared) => {
                    let e = b.ty(e, s, c.byte_offset);
                    b.how_ty.insert(e, "this/self");
                    b.i.call_recv.push((id, e));
                }
                Some(r) => {
                    let e = b.recv(r, s, c.byte_offset);
                    b.i.call_recv.push((id, e));
                    // Java, C#: a call written bare (the facts give it `this`): the types around
                    // it and the types whose static members the file imports.
                    if nominal && matches!(r, ReceiverExpr::This) && bare_written(src, c, name) {
                        let at = c.byte_offset;
                        let mut around: Vec<&TypeDef> = (f.types.iter())
                            .filter(|t| t.span.start_byte <= at && at < t.span.end_byte)
                            .collect();
                        around.sort_unstable_by_key(|t| std::cmp::Reverse(t.span.start_byte));
                        let mut encl = Vec::new();
                        for t in around {
                            b.at = t.span.start_byte;
                            encl.push(b.t(&t.name));
                        }
                        b.at = at;
                        let stat = (f.imports.iter())
                            .filter_map(|i| {
                                let path = i.module_path.strip_prefix(STATIC_USING);
                                match path {
                                    Some(_) => Some(i.local_name.clone()),
                                    None if i.local_name == name => {
                                        let (ty, _) = i.module_path.rsplit_once('.')?;
                                        Some(ty.to_string())
                                    }
                                    None => None,
                                }
                            })
                            .map(|t| b.t_owned(t))
                            .collect();
                        b.i.lex_bare.push((id, encl, stat));
                    }
                    // Ufcs(e, a) <- Flag(4), CallRecv(c, e), FirstArg(c, a). `solve` tells a
                    // path `Label::name(o)` from a method call `s.name(o)` (both `Ident`).
                    if rust
                        && let (ReceiverExpr::Ident(_), Some(ArgExpr::Ident(a))) =
                            (r, c.args.first())
                    {
                        let a = b.name(a, s, c.byte_offset);
                        b.i.ufcs.push((e, a));
                    }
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
                None if method_call(src, c.byte_offset, c.callee_name.as_str(), cxx) => {
                    let e = b.node(s, c.byte_offset);
                    b.i.call_recv.push((id, e));
                    if cxx && crtp_call(src, c.byte_offset, name) {
                        b.i.crtp_call.push(id);
                    }
                }
                None => b.i.call_bare.push(id),
            }
            if imp.is_some() {
                sites.push((fi, ci));
                continue;
            }
            if path_call(src, c.byte_offset, c.callee_name.as_str()) {
                path_calls.insert(id);
            }
            // OpenArg(c) <- Flag(4), CallAt(c, s), Arg(c, 0, n), Param(s, n, p), TypeParam(s, p).
            // shortcut: a bounded `T` (its param type is rewritten to the bound), `&t` and
            // impl-level type params are not seen; upgrade when a set shows one.
            if rust
                && let Some(ArgExpr::Ident(n)) = c.args.first()
                && let Some(s) = c.enclosing_symbol.and_then(|i| f.symbols.get(i))
                && (s.params.iter().filter(|p| p.name == *n))
                    .filter_map(|p| p.type_ref.as_ref())
                    .any(|t| s.decl.type_params.iter().any(|(tp, _)| tp == t.raw.trim()))
            {
                b.i.open_arg.insert(id);
            }
            // Rust: a trait's method is called on a concrete type only where the trait is in scope:
            // imported (also `as _`) or declared in the call's module, or maybe by a glob import.
            // Unseen(c) <- Flag(4), Query(o, _), TraitDef(o), CallAt(c, fi, at), !ModImport(fi, at, o),
            //     !ModImport(fi, at, "*"), !ModDecl(fi, at, o).
            if owner_trait
                && c.receiver.is_some()
                && !mod_imports(f, c.byte_offset).any(|i| {
                    i.local_name == "*" || i.local_name == owner || i.original_name == owner
                })
                && !(f.types.iter()).any(|t| {
                    t.name == owner
                        && t.kind == TypeKind::Trait
                        && mod_at(f, t.span.start_byte) == mod_at(f, c.byte_offset)
                })
            {
                b.i.trait_unseen.insert(id);
            }
            if qualified_call(src, c.byte_offset, c.callee_name.as_str(), cxx) {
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
    // Java: the library's generic repositories (Spring Data, MyBatis-Plus), which no file
    // declares, and the JDK's maps: their type parameters and the methods the tables list.
    // TypeParam(l, i, p), Method(l, m, r, s) <- Flag(nominal), LibGeneric(l, ps, ms), (l written).
    if java {
        let all = || tables::LIBRARY_GENERICS.iter().chain(tables::JDK_GENERICS);
        let known: HashSet<&str> = all().flat_map(|(names, ..)| *names).copied().collect();
        // The name as written and, beside a repository type of that name, as pinned outside.
        let mut written: HashSet<(&str, bool)> = (b.s.strs.iter())
            .filter_map(|t| {
                let (name, home) = match types::base_name(t).split_once('@') {
                    Some((name, home)) => (name, Some(home)),
                    None => (types::base_name(t), None),
                };
                let l = known.get(name)?;
                home.is_none_or(|h| h == LIB)
                    .then_some((*l, home.is_some()))
            })
            .collect();
        if !written.is_empty() {
            // `entrySet()` gives it unwritten.
            written.insert(("Entry", true));
        }
        let repo = |l: &str| homes.as_ref().is_some_and(|h| h.repo.contains(l));
        for (names, params, methods) in all() {
            for (l, outside) in names.iter().flat_map(|&l| [(l, false), (l, true)]) {
                if !outside && repo(l) || !written.contains(&(l, outside)) {
                    continue;
                }
                let l = match outside {
                    true => b.s.cow(Cow::Owned(format!("{l}@{LIB}"))),
                    false => b.s.id(l),
                };
                for (i, p) in params.iter().enumerate() {
                    let p = b.s.id(p);
                    b.i.type_param.push((l, i, p));
                }
                for (m, r) in methods.iter() {
                    let (m, r) = (b.s.id(m), b.s.id(r));
                    b.i.method.push((l, m, r, sym_base));
                    b.i.sym_owner.push((sym_base, l));
                    sym_base += 1;
                }
            }
        }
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
            let pin_as = |fi, owner: &str| match () {
                _ if cxx => h.pin_cxx(fi, owner, *at),
                _ if go => h.pin_go(fi, owner),
                _ if dart => h.pin_dart(fi, owner),
                _ if nominal => h.pin_session(fi, owner, *at),
                _ => h.pin(fi, owner),
            };
            let pin = |fi| pin_as(fi, owner);
            // Query(w, m) <- Flag(nominal), Def(w, m), (w the queried field's Lombok builder).
            let builder = |w: &&String| {
                (w.strip_suffix("BuilderImpl")
                    .or_else(|| w.strip_suffix("Builder")))
                .is_some_and(|base| base == owner)
            };
            for w in only.owners.iter().filter(|w| java && builder(w)) {
                os.push(b.s.id(w));
                if let Some(pinned) = h.loaded(p).and_then(|fi| pin_as(fi, w)) {
                    os.push(b.s.cow(Cow::Owned(pinned)));
                }
            }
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
    let builtin = (crate::resolve::BUILTIN_RECEIVER_TYPES.iter())
        .chain(JAVA_LANG.iter().filter(|_| java))
        .filter(|t| homes.as_ref().is_none_or(|h| !h.repo.contains(*t)))
        .map(|t| b.s.id(t))
        .collect();
    // C#: the extension methods the query's definitions are.
    let defined = |sym: Id| {
        let fj = bases.partition_point(|&b| b <= sym).checked_sub(1)?;
        let f = files.get(fj)?.0;
        let at = f.symbols.get((sym - bases[fj]) as usize)?.span.start_byte;
        Some(
            only?
                .def_files
                .iter()
                .any(|(p, b)| *p == f.path && *b == at),
        )
    };
    let queried = (b.i.meths.iter())
        .filter(|x| x.ext && x.name == m && defined(x.sym) == Some(true))
        .map(|x| x.sym)
        .collect();
    let consts = Consts {
        o,
        os,
        any,
        undecided: Vec::new(),
        m,
        empty: b.s.id(""),
        // Java, C#: and the library methods the session's table says keep the element type.
        // Rust's `lock().unwrap()`; no Dart library gives the receiver back so.
        passthrough: (PASSTHROUGH.iter().chain(rust.then_some(&COLLECT_ELEMS)))
            .filter(|p| !flags.dart || !matches!(**p, "read" | "write" | "lock" | "unwrap"))
            .chain(
                tables::ELEMENT_PRESERVING_METHODS
                    .iter()
                    .filter(|_| nominal),
            )
            .map(|p| b.s.id(p))
            .collect(),
        own_coll: (tables::COLLECTION_OWN_METHODS.iter())
            .filter(|_| nominal)
            .map(|p| b.s.id(p))
            .collect(),
        types: asks.is_some(),
        signed: only.is_some_and(|o| o.signed),
        explicit_too: only.is_some_and(|o| o.explicit_too),
        lib_heads: HashSet::new(),
        elem_methods: (ELEM_METHODS.iter())
            .chain(CXX_ELEM_METHODS.iter().filter(|_| cxx))
            .map(|p| b.s.id(p))
            .collect(),
        iter_methods: (["begin", "cbegin", "constBegin", "constFind"].iter())
            .map(|p| b.s.id(p))
            .collect(),
        index_methods: (["operator[]", INDEX_POINTER, "value"]
            .iter()
            .filter(|_| cxx))
        .map(|p| b.s.id(p))
        .collect(),
        create: b.s.id("create"),
        second: b.s.id("second"),
        arrow: b.s.id("operator->"),
        index: b.s.id("operator[]"),
        index_pointer: b.s.id(INDEX_POINTER),
        collect_elems: b.s.id(COLLECT_ELEMS),
        coll_own: flags.trait_supers
            && (b.s.strs.get(m as usize)).is_some_and(|t| {
                [RUST_COLL_OWN, ELEM_METHODS, PASSTHROUGH]
                    .iter()
                    .any(|l| l.contains(&t.as_ref()))
            }),
        own_clone: flags.trait_supers && name == "clone",
        implicit_this: flags.implicit_this,
        structural: flags.structural,
        extensions: flags.extensions,
        trait_supers: flags.trait_supers,
        cxx,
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
        nominal,
        csharp: nominal && files.iter().any(|(f, _)| f.lang == LangId::CSharp),
        object_virtual: matches!(name, "ToString" | "GetHashCode" | "Equals"),
        queried,
        lex_open,
        elem_fields: ["first", "last", "single"].map(|x| b.s.id(x)).into(),
        pair_methods: ["forEach", "map"].map(|x| b.s.id(x)).into(),
    };
    let funcs = Funcs::new(&mut b.s, cxx, rust);
    let mut consts = consts;
    // Java, C#: the names pinned outside the repository (`Logger@_lib`), heads included.
    if nominal {
        let lib = format!("@{LIB}");
        consts.lib_heads = (b.s.strs.iter().enumerate())
            .filter(|(_, t)| t.ends_with(&lib))
            .map(|(i, _)| i as Id)
            .collect();
    }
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
    // Rust: a trait's supertype is a trait of the repository; a std `Debug` is not a `struct Debug`.
    // Nor does `impl std::error::Error for E` name a repo `struct Error`: an edge targets a trait.
    // Implements(t, s) <- Flag(4), TraitDef(t), TraitDef(s).
    // Implements(t, s) <- Flag(4), TypeDecl(s), !TraitDef(s).   (dropped)
    if rust {
        let traits: HashSet<Id> = b.i.trait_def.iter().copied().collect();
        let types: HashSet<Id> = b.i.type_decl.iter().copied().collect();
        b.i.implements.retain(|(t, s)| {
            (!traits.contains(t) || traits.contains(s))
                && (traits.contains(s) || !types.contains(s))
        });
    }
    // Fits(c, s) <- Flag(nominal), Call(c, m), Method(_, m, _, s), (`rule_fit`, `java_unfit`).
    let fits = |c: Id, s: Id, args: &[Option<String>]| -> Option<bool> {
        let judge = only.and_then(|o| o.fits)?;
        let &(fi, ci) = sites.get(c as usize)?;
        let fj = bases.partition_point(|&b| b <= s).checked_sub(1)?;
        judge(fi, ci, fj, (s - bases[fj]) as usize, args)
    };
    // Whether method `s` can take as many arguments as call `c` passes; what is not known, can.
    let counts = |c: Id, s: Id| -> bool {
        let sym = || {
            let &(fi, ci) = sites.get(c as usize)?;
            let (f, fj) = (
                files[fi].0,
                bases.partition_point(|&b| b <= s).checked_sub(1)?,
            );
            let (call, def) = (
                f.calls.get(ci)?,
                files[fj].0.symbols.get((s - bases[fj]) as usize)?,
            );
            // Go `f(g())` passes every result of `g`; Rust `T::m(x)` writes the receiver. C++
            // parameters are kept without defaults, `...` and packs.
            let open = cxx
                || go && matches!(call.args[..], [ArgExpr::Call { .. }])
                || rust && consts.path_calls.contains(&c);
            // C# `x.M()` of an extension method `M(this X x)`.
            let own = usize::from(b.i.ext_sym.contains(&s) && !dart);
            (!open && !only?.any_count).then(|| super::arity_fits(def, call.args.len() + own))
        };
        sym().unwrap_or(true)
    };
    let Solved {
        mut hits,
        by,
        mut arg_types,
        wants,
        aliases,
        unresolved,
    } = solve(&mut b.s, &b.i, &funcs, &consts, &fits, &counts);
    // Rust: a call of a free function is judged by where its path and the imports lead.
    // Hit(c, 0) <- Flag(4), Query("", m), FnRef(c, meant).
    // Drop Hit(c, _) <- Flag(4), Query("", m), FnRef(c, other).
    // Hit(c, 3) <- Flag(4), Query("", m), Hit(c, 0), FnRef(c, far).
    // Drop Hit(c, _) <- Flag(4), Query("", m), CallRecv(c, _), !Method(_, m, _, _).
    if let Some(h) = homes.as_ref().filter(|_| free_fn && asks.is_none()) {
        let defs: Vec<usize> = match home {
            Some(d) => vec![d],
            None => (only.map_or(&[][..], |o| o.def_files).iter())
                .filter_map(|(p, _)| h.loaded(p))
                .collect(),
        };
        let bare: HashSet<Id> = b.i.call_bare.iter().copied().collect();
        let methods = (files.iter().flat_map(|(f, _)| &f.symbols))
            .any(|s| s.name == name && s.owner_type.is_some());
        // Not for a `static` holding a function, nor a name nothing here declares.
        let declared = (defs.iter().filter_map(|&d| files.get(d)))
            .any(|(f, _)| f.symbols.iter().any(|s| is_free_fn(s, name)));
        let has = |(f, _): &&(&FileFacts, &str)| f.symbols.iter().any(|s| is_free_fn(s, name));
        let twins = files.iter().filter(has).nth(1).is_some();
        for (c, &(fi, ci)) in sites.iter().enumerate().filter(|_| declared) {
            let (c, Some((f, _))) = (c as Id, files.get(fi)) else {
                continue;
            };
            let of_ref = ci.checked_sub(f.calls.len());
            let call = (f.calls.get(ci)).or_else(|| f.method_refs.get(of_ref?));
            let Some(call) = call.filter(|_| !shadowed.contains(&c)) else {
                continue;
            };
            if !bare.contains(&c) && !consts.path_calls.contains(&c) {
                // `Instant::now()` is no call of a free `now`.
                if call.receiver.is_some() && !methods {
                    hits.retain(|x| x.0 != c);
                }
                continue;
            }
            let renamed = call.callee_name != name && !aliased_call(f, call, name);
            match fn_ref(h, fi, call, name, (&defs, twins)) {
                FnRef::Meant if !hits.iter().any(|x| x.0 == c) => {
                    hits.push((c, 0, consts.empty, How::Other));
                }
                FnRef::Meant => {}
                FnRef::Other => hits.retain(|x| x.0 != c),
                _ if renamed => hits.retain(|x| x.0 != c),
                // A name used as a value may be a constant's.
                FnRef::Open if of_ref.is_none() => {}
                FnRef::Far | FnRef::Open => {
                    let own = hits.iter_mut().filter(|x| x.0 == c && x.1 == 0);
                    own.for_each(|x| x.1 = 3);
                }
            }
        }
    }
    // Rust: `impl From<E> for io::Error`: a call through another crate's type may run it.
    // Hit(c, 3) <- Flag(4), Query(o, m), PathCall(c, p), Pin(p, o@_lib), ImplFor(q, m), Pin(q, o@_lib).
    if let (true, Some(h), Some(only)) = (rust && !owner.is_empty(), &homes, only) {
        let foreign = |fi: usize, path: &str| {
            path.contains("::") && h.pin_path(fi, path) == Some(format!("{owner}@{LIB}"))
        };
        let ours = only.def_files.iter().any(|(p, at)| {
            let head = h.loaded(p).and_then(|fi| {
                let before = files.get(fi)?.1.get(..*at)?;
                let (_, of) = before.get(before.rfind("impl")?..)?.split_once(" for ")?;
                Some((fi, of.split(['{', '<']).next()?.trim()))
            });
            head.is_some_and(|(fi, path)| foreign(fi, path))
        });
        for (c, &(fi, ci)) in sites.iter().enumerate().filter(|_| ours) {
            let call = files.get(fi).and_then(|(f, _)| f.calls.get(ci));
            let c = c as Id;
            if let Some(ReceiverExpr::Ident(path)) = call.and_then(|c| c.receiver.as_ref())
                && foreign(fi, path)
                && !hits.iter().any(|x| x.0 == c)
            {
                hits.push((c, 3, consts.empty, How::Other));
            }
        }
    }
    let arg_types = (hits.iter())
        .filter_map(|h| Some((*sites.get(h.0 as usize)?, arg_types.remove(&h.0)?)))
        .collect();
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
    // Go: a type with its package (`http.Request`), a library's as the site's file writes it, else
    // as every file does: one pin stands for the same name in two libraries.
    let packaged = |fi: usize, t: &str| {
        let h = homes.as_ref().filter(|_| go)?;
        let star = t.len() - t.trim_start_matches('*').len();
        let end = t.find(['[', '<']).unwrap_or(t.len());
        let (n, args) = (t.get(star..end)?, &t[end..]);
        if n.ends_with(LIB) || n.ends_with(ANY) {
            let pins = h.pinned.try_borrow().ok()?;
            // By the package's own name (`import flag "github.com/spf13/pflag"`), unless the
            // repository has a type of that name in such a package.
            let own = |i: usize, tok: &str| {
                let (q, n) = tok.rsplit_once('.')?;
                let im = h.imports_of(i, q).first()?;
                let pkg = crate::lang::go::assumed_name(&im.module_path);
                let taken = (files.iter().enumerate()).any(|(k, (_, src))| {
                    h.decl.contains(&(k, n))
                        && super::origin::go_package_clause(src).as_deref() == Some(pkg)
                });
                (!taken).then(|| format!("{pkg}.{n}"))
            };
            let of = |i: usize| -> BTreeSet<String> {
                (pins.get(&i).into_iter().flatten())
                    .filter(|(tok, out)| out.as_deref() == Some(n) && tok.contains('.'))
                    .map(|(tok, _)| own(i, tok).unwrap_or_else(|| tok.clone()))
                    .collect()
            };
            let mut toks = of(fi);
            if toks.is_empty() {
                toks = pins.keys().flat_map(|&i| of(i)).collect();
            }
            return (toks.len() == 1).then(|| toks.pop_first().map(|w| w + args))?;
        }
        let fk = match n.split_once('@') {
            Some((_, h)) => h.parse::<usize>().ok()?,
            None => (0..files.len()).find(|&i| h.decl.contains(&(i, n)))?,
        };
        let ((of, src), n) = (*files.get(fk)?, n.split('@').next()?);
        let pkg = super::origin::go_package_clause(src)?;
        (of.path.parent() != files.get(fi)?.0.path.parent()).then(|| format!("{pkg}.{n}{args}"))
    };
    // `Name@fk<..>` with the file's key for its number, as the session names homes.
    let keyed = |fi: usize, t: &str| {
        if let Some(t) = packaged(fi, t) {
            return Some(t);
        }
        let (n, rest) = t.split_once('@')?;
        let (h, args) = rest.split_at(rest.find(['<', '[']).unwrap_or(rest.len()));
        let c = only?.ctx.get(h.parse::<usize>().ok()?)?;
        Some(format!("{n}@{}{args}", c.key))
    };
    let keyed = |fi: usize, t: &str| keyed(fi, t).unwrap_or_else(|| t.to_string());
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
                // Java, C#: the package and the classes a nested type is in, of a name declared
                // twice.
                None if nominal && h != LIB && h != ANY => {
                    // The type arguments of the text follow the home (`T@pkg<User>`).
                    let pkg = |h: &'_ str| h.split(['<', '[']).next().unwrap_or(h).to_string();
                    let twin = strs.iter().any(|o| {
                        (o.split_once('@')).is_some_and(|(n2, h2)| {
                            n2 == n && pkg(h2) != pkg(h) && h2 != LIB && h2 != ANY
                        })
                    });
                    let of = pkg(h);
                    let of = of.strip_prefix("global.").unwrap_or(&of);
                    match twin {
                        true => format!("{of}.{n}"),
                        false => n.to_string(),
                    }
                }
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
        How::Out(m) => format!("out of {}()", text(m)),
        How::Element => "element".to_string(),
        How::Read(fl) => format!("inferred field .{}", text(fl)),
        How::Bound(v) => b.how_ty.get(&v).copied().unwrap_or("local").to_string(),
        How::Ty(e) => b.how_ty.get(&e).copied().unwrap_or("new").to_string(),
        How::ExtOn => "extension on it, receiver type unknown".to_string(),
        How::Either => "either operand".to_string(),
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
    let variables: Vec<&FileFacts> = (files.iter().map(|(f, _)| *f))
        .filter(|f| {
            go && (f.symbols.iter())
                .any(|s| s.name == name && s.owner_type.is_none() && s.kind == SymbolKind::Variable)
        })
        .collect();
    let out = (hits.into_iter())
        .filter_map(|(c, l, x, how)| {
            let &(fi, ci) = sites.get(c as usize)?;
            if asks.is_some() {
                // Go: `t interface { mock.TestingT; .. }` has no name to show.
                if go && text(x).contains('{') {
                    return None;
                }
                return Some((
                    fi,
                    ci,
                    label(l),
                    format!("{} ({})", keyed(fi, text(x)), how_text(how)),
                ));
            }
            let reason = match (only.is_some(), l) {
                _ if let Some(by) = by.get(&c) => match (by, l) {
                    (By::Extension, 0) => format!("extension on {} ({})", shown(x), how_text(how)),
                    (By::Extension, 2) => "unresolved receiver (extension)".to_string(),
                    (By::Extension, _) => format!("extension? {} ({})", shown(x), how_text(how)),
                    (By::Conversion(t), 2) => format!("conversion ? -> {}", shown(*t)),
                    (By::Conversion(t), _) => format!("conversion {} -> {}", shown(x), shown(*t)),
                    (By::Dynamic, _) => "dynamic receiver".to_string(),
                },
                (false, _) => "receiver rules".to_string(),
                (true, 2) if owner.is_empty() => "unresolved receiver".to_string(),
                (true, 2) => crate::resolve::UNKNOWN_RECEIVER.to_string(),
                // Go: `Site{}` constructs the type it names. Java: `new T(..)`.
                (true, _) if (x == consts.empty || nominal) && b.i.go_new.contains(&c) => {
                    "new".to_string()
                }
                (true, _) if x == consts.empty => "direct call".to_string(),
                // Java, as the matcher words a method reached through a type that inherits it.
                (true, 0) if nominal && !owner.is_empty() && !consts.os.contains(&x) => match how {
                    How::This => format!("{owner} (this/self)"),
                    _ => format!("inherited by {} ({})", shown(x), how_text(how)),
                },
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
            let import = match &r.receiver {
                Some(ReceiverExpr::Ident(p)) if matches!(how, How::Static) => {
                    f.imports.iter().find(|i| i.local_name == *p)
                }
                _ => None,
            };
            let pkg = import.map(|i| &i.local_name);
            // `x := Level` reads the package's variable, worded as the reads the search finds.
            if import.is_some() || r.receiver.is_none() {
                let dir = f.path.parent();
                let home = |v: &&&FileFacts| match import {
                    Some(i) => (v.path.parent()).is_some_and(|d| d.ends_with(&i.original_name)),
                    None => v.path.parent() == dir,
                };
                if let Some(v) = variables.iter().find(home) {
                    let from = match pkg {
                        Some(p) => format!("module {p}"),
                        None if v.path == f.path => "same file".to_string(),
                        None => "same package".to_string(),
                    };
                    return Some((fi, ci, label(l), format!("read ({from})")));
                }
            }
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
    Callers {
        hits: out,
        wants: names(wants),
        aliases: names(aliases),
        unresolved: (unresolved.iter())
            .filter_map(|&c| sites.get(c as usize).copied())
            .collect(),
        arg_types,
    }
}
