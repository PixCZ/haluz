//! Datalog input relations, string interner, fact `Builder`, `Consts`, and `Funcs`.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::Arc;

use datafrog::Relation;

use super::dart::{dart_heritage, dart_written};
use super::go::{
    GO_BASIC, go_call_args, go_core, go_embedded, go_method_sig, go_pkg, go_result,
    go_tparam_subst, go_tparams, go_under, raw_results,
};
use super::homes::{Homes, readded};
use super::types::{
    CXX_WRAPPERS, assoc_arg, base_name, elem, head, key, parts, self_proj, sole_targ, targ_raw,
    tuple_elem, wrapper_arg,
};
use crate::ir::{
    ArgExpr, CallSite, FileFacts, INDEX_POINTER, LangId, MOD_BLANKET, MOD_CFG, MOD_DEFAULT,
    MOD_EXPLICIT, MOD_NO_BODY, MOD_OVERRIDE, MOD_PRIVATE, MOD_PUBLIC, MOD_REF_RESULT, MOD_SELF,
    MOD_SELF_MUT, MOD_SELF_REF, MOD_STATIC, MOD_VIRTUAL, ParamDef, RETURN_LOCAL, ReceiverExpr,
    SymbolDef, SymbolKind, TypeDef, TypeKind, TypeSource, callback_param_type, normalize_type_name,
};
use crate::lang::RUST_PRIMITIVES;
use crate::resolve::args::{cs_keyword_type, cs_private};
use crate::resolve::infer::is_type_param;
use crate::resolve::removed_type;
use crate::text::is_ident;

/// Whether `name` is the extractor's for a Java anonymous class: `Outer$1`.
fn anonymous(name: &str) -> bool {
    (name.rsplit_once('$'))
        .is_some_and(|(_, n)| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// The text of type `t` of `src`; a Java anonymous class's from the type its `new` names on, as
/// its span holds only the body.
pub(in crate::resolve) fn type_source<'s>(src: &'s str, t: &TypeDef) -> &'s str {
    let (start_byte, end_byte) = (t.span.start_byte, t.span.end_byte);
    let base = || {
        let before = src.get(..start_byte)?.trim_end();
        let before = before.ends_with(')').then_some(before)?;
        let mut depth = 0usize;
        let open = before.bytes().rposition(|b| {
            match b {
                b')' => depth += 1,
                b'(' => depth = depth.saturating_sub(1),
                _ => {}
            }
            depth == 0
        })?;
        let new = before[..open].rfind("new ")? + "new ".len();
        (!before[new..open].contains(['(', ')', '{', '}', ';', '='])).then_some(new)
    };
    let from = match anonymous(&t.name) {
        true => base().unwrap_or(start_byte),
        false => start_byte,
    };
    src.get(from..end_byte).unwrap_or("")
}

/// Java, C#: supertype `sup` as the header of type `name`, whose text is `body`, writes it with a
/// qualifier (`Outer.Base`), if it does; type arguments and record components are no supertypes.
pub(in crate::resolve) fn written_super<'s>(
    body: &'s str,
    name: &str,
    sup: &str,
) -> Option<&'s str> {
    // The first `name` after a declaring keyword, in one pass: a class body can be long.
    let at = (body.match_indices(name))
        .find(|(i, _)| {
            let before = &body[..*i];
            (["class ", "interface ", "record ", "enum ", "struct "].iter())
                .any(|k| before.ends_with(k))
        })
        .map(|(i, _)| i + name.len())
        // The text of an anonymous class (`type_source`) starts at its supertype.
        .or_else(|| anonymous(name).then_some(0))?;
    let head = body.get(at..)?.split('{').next()?;
    let mut depth = 0i32;
    head.split_inclusive(['<', '>', '(', ')']).find_map(|seg| {
        let outside = depth == 0;
        depth += match seg.chars().last() {
            Some('<' | '(') => 1,
            Some('>' | ')') => -1,
            _ => 0,
        };
        outside.then(|| dart_written(seg, sup)).flatten()
    })
}

impl ArgV {
    /// `self`, the argument that starts at `at`: the ones after it start later.
    fn after(self, from: &mut usize, at: usize) -> Self {
        *from = (*from).max(at + 1);
        self
    }
}

/// A file's call sites by name, each with the links of its chain.
type SitesByName<'a> = HashMap<&'a str, Vec<(&'a CallSite, usize)>>;

/// The links of the chain that ends with the call `c`, itself included.
fn site_links(c: &CallSite) -> usize {
    let (mut n, mut cur) = (1, c.receiver.as_ref());
    while let Some(r) = cur {
        cur = match r {
            ReceiverExpr::CallChain { receiver, .. } | ReceiverExpr::Lookup { receiver, .. } => {
                n += 1;
                receiver.as_deref()
            }
            ReceiverExpr::Element(b) => {
                n += 1;
                Some(b.as_ref())
            }
            ReceiverExpr::Field(b, _) => Some(b.as_ref()),
            _ => None,
        };
    }
    n
}

pub(super) type Id = u32;
/// A relation keyed by a pair of interned strings, ready to join on it.
pub(super) type ByPair<V> = Relation<((Id, Id), V)>;

/// Strings of one run, and what the rules' string functions give for each. A type text pinned
/// to its home (see [`pins`]) is a new string; every other one borrows the facts.
#[derive(Default)]
pub(super) struct Strings<'a> {
    pub(super) ids: HashMap<Cow<'a, str>, Id>,
    pub(super) strs: Vec<Cow<'a, str>>,
}

impl<'a> Strings<'a> {
    pub(super) fn id(&mut self, s: &'a str) -> Id {
        self.cow(Cow::Borrowed(s))
    }

    pub(super) fn cow(&mut self, s: Cow<'a, str>) -> Id {
        if let Some(&i) = self.ids.get(s.as_ref()) {
            return i;
        }
        let i = self.strs.len() as Id;
        self.strs.push(s.clone());
        self.ids.insert(s, i);
        i
    }
}

/// C#: a method as written, its type names pinned.
pub(super) struct Meth {
    pub(super) sym: Id,
    /// The type that declares it (an extension method's static class).
    pub(super) owner: Id,
    pub(super) name: Id,
    /// Its first parameter is a `this` one.
    pub(super) ext: bool,
    /// The parameters' types (a constrained `T` stays `T`) and names.
    pub(super) params: Vec<Id>,
    pub(super) names: Vec<Id>,
    pub(super) variadic: bool,
    /// Its own type parameters.
    pub(super) tparams: Vec<Id>,
    /// The result type, and the same with a constrained `T` read as its constraint.
    pub(super) ret: Id,
    pub(super) bound: Id,
    /// The namespace an extension method is declared in.
    pub(super) space: String,
}

/// `FLAGS`, `MAX_LEN`: a name written as Rust's constants and statics are.
fn is_constant(n: &str) -> bool {
    n.starts_with(|c: char| c.is_uppercase()) && !n.contains(char::is_lowercase)
}

/// C#: an argument of a call.
#[derive(Clone, Copy)]
pub(super) enum ArgV {
    /// An expression with a type of its own.
    Value(Id),
    /// An anonymous function of `params` parameters and the expression it gives.
    Lambda {
        params: usize,
        body: Option<Id>,
    },
    /// `x.M`: a method group, or a member's value.
    Group(Id, Id),
    Unknown,
}

/// C#: a call as written: its type arguments, and its arguments with the parameter they name.
#[derive(Default)]
pub(super) struct Site {
    pub(super) targs: Vec<Id>,
    pub(super) args: Vec<(Option<Id>, ArgV)>,
}

/// The input relations: the facts of every loaded file of the query's language family.
#[derive(Default)]
pub(super) struct Input {
    /// `CallRecv(c, e)`: call `c` (named like the query) has receiver expression `e`.
    pub(super) call_recv: Vec<(Id, Id)>,
    /// `CallBare(c)`: call `c` has no receiver.
    pub(super) call_bare: Vec<Id>,
    /// `CallIn(c, t)`: call `c` is inside type `t`.
    pub(super) call_in: Vec<(Id, Id)>,
    /// C++ `CrtpCall(c)`: `static_cast<D*>(this)->m()`; `CrtpOf(b, d)`: `d` derives from
    /// `b<d>`.
    pub(super) crtp_call: Vec<Id>,
    pub(super) crtp_of: Vec<(Id, Id)>,
    /// `CallFile(c, fi)`, `TypeIn(fi, t)`: the file of a call, the types a file declares.
    pub(super) call_file: Vec<(Id, Id)>,
    pub(super) type_in: Vec<(Id, Id)>,
    /// `ESelf(e)`, `ESuper(e)`: `self`/`this`, `super`/`base`.
    pub(super) e_self: Vec<Id>,
    pub(super) e_super: Vec<Id>,
    /// `EName(e, n)`: a name; `EField(e, b, f)`: `b.f`; `ECall(e, b, m)`: `b.m()`;
    /// `ECallFree(e, m)`: `m()`; `ETy(e, t)`: a value of written type `t` (`new T`, a cast,
    /// a literal); `EElem(e, b)`: an element of `b`; `EAlt(e, b)`: one of several values; Go
    /// `EKey(e, b)`: the first variable of `range b`.
    pub(super) e_name: Vec<(Id, Id)>,
    /// Go: `EPin(e, p)`: the type a name `EName(e, n)` means if it is one, pinned to its
    /// home; `n` stays as written, the key its local, parameter or package is found by.
    pub(super) e_pin: HashMap<Id, Id>,
    /// `Ufcs(e, a)`: the receiver expression `e` of a Rust call `x.m(..)` or `P::m(x, ..)` and the
    /// name `a` of its first argument.
    pub(super) ufcs: Vec<(Id, Id)>,
    pub(super) e_field: Vec<(Id, Id, Id)>,
    pub(super) e_call: Vec<(Id, Id, Id)>,
    /// Go `ECallVal(e, v)`: `ECallFree(e, m)`'s name `m` as a value `v`.
    pub(super) e_call_val: Vec<(Id, Id)>,
    /// Go `ERef(c)`: site `c` is a method value, no call.
    pub(super) ref_site: HashSet<Id>,
    pub(super) e_call_free: Vec<(Id, Id)>,
    pub(super) e_ty: Vec<(Id, Id)>,
    pub(super) e_elem: Vec<(Id, Id)>,
    pub(super) e_alt: Vec<(Id, Id)>,
    pub(super) e_key: Vec<(Id, Id)>,
    /// `EAt(e, s, at)`: the symbol and byte offset an expression is in.
    pub(super) e_at: Vec<(Id, Id, usize)>,
    /// `Local(s, n, d, hi, v)`: a local `n` of symbol `s` declared at `d`, in scope until `hi`,
    /// bound to value `v` (a file's top-level scope is a symbol too, see `SymTop`).
    pub(super) local: Vec<(Id, Id, usize, usize, Id)>,
    /// `Param(s, n, t)`: a typed parameter; `ParamName(s, n)`: any parameter.
    pub(super) param: Vec<(Id, Id, Id)>,
    pub(super) param_name: Vec<(Id, Id)>,
    /// `ExtOf(cls, m, x, d)`: static class `cls` (in package or library `d`) declares extension
    /// method `m` of type `x`; Dart: `ExtSym(s)`, symbol `s` is an extension's member.
    pub(super) ext_of: Vec<(Id, Id, Id, Id)>,
    pub(super) ext_sym: HashSet<Id>,
    /// `SymOwner(s, o)`: symbol `s` is a member of `o`; `SymTop(s, t)`: `t` is its file's top
    /// level; `SymBound(s, p, b)`: type parameter `p` is bounded by `b` in `s`.
    pub(super) sym_owner: Vec<(Id, Id)>,
    pub(super) sym_top: Vec<(Id, Id)>,
    pub(super) sym_bound: Vec<(Id, Id, Id)>,
    /// Rust: `AssocTy(x, tr, n, t)`: `impl Tr for X { type N = T; }`.
    pub(super) assoc_ty: Vec<(Id, Id, Id, Id)>,
    /// Rust: `ItemTy(x, t, it)`: `x`'s `Iterator::Item` (`it`) or `IntoIterator::Item` (not `it`).
    pub(super) item_ty: Vec<(Id, Id, bool)>,
    /// Rust: `IndexTy(x, t)`: `impl Index<..> for X { type Output = T; }`.
    pub(super) index_ty: Vec<(Id, Id)>,
    /// Rust: `RustProj(m, i, n)`: fn `m` returns `P::n` of its type parameter `P`, which its
    /// parameter `i` binds.
    pub(super) rust_proj: Vec<(Id, usize, Id)>,
    /// Rust: `ETyArg(e, i, t)`: the call `e` is written with type argument `i`; `FnRetParam(m, i)`:
    /// fn `m` returns its type parameter `i`.
    pub(super) e_targ: Vec<(Id, usize, Id)>,
    pub(super) fn_ret_param: Vec<(Id, usize)>,
    /// Rust: `Implied(c, g)`: the site is a call the source does not write, through trait `g`
    /// (empty: any method); `Weak(c)`: a guess.
    pub(super) implied: HashMap<Id, Id>,
    pub(super) weak: HashSet<Id>,
    /// Rust: `DerefSite(c)`: the site is an implied `deref` / `deref_mut`.
    pub(super) deref_site: HashSet<Id>,
    /// Rust: `DerefUse(c, mem, call, mutable)`: the site reaches member `mem` (`call`: called)
    /// through a `deref_mut` (`mutable`) or `deref` site; `DerefStar(c)`: the site is a `*x`.
    pub(super) deref_use: Vec<(Id, Id, bool, bool)>,
    pub(super) deref_star: HashSet<Id>,
    /// Rust: `DerefTo(x, y)`: `impl Deref for X { type Target = Y; }`.
    pub(super) deref_to: Vec<(Id, Id)>,
    /// Rust: `Coerce(c, f, i)`: the site passes `&x` as argument `i` of free fn `f`;
    /// `FnParam(f, i, t)`: that function's parameter `i` has the type `t`.
    pub(super) coerce: Vec<(Id, Id, usize)>,
    pub(super) fn_param: Vec<(Id, usize, Id)>,
    /// `Method(o, m, r, s)`: `o` declares method `m` returning `r` (`""` when unwritten).
    pub(super) method: Vec<(Id, Id, Id, Id)>,
    /// Go `MethodSig(o, m, g)`: `o`'s method `m` takes parameter types and a result count `g`.
    pub(super) method_sig: Vec<(Id, Id, Id)>,
    /// Pairs of `method_sig` signatures that `go_sigs_compatible` accepts (both ways).
    pub(super) sig_compat: HashSet<(Id, Id)>,
    /// C++ `VirtualDecl(o, m)`: `o` declares `m` `virtual`, `override` or `final`.
    pub(super) virt: Vec<(Id, Id)>,
    /// `RetVal(m, s, v)`: unannotated function `m` (symbol `s`) returns value `v`.
    pub(super) ret_val: Vec<(Id, Id, Id)>,
    /// `FnDef(m, r)`: a free function and its return type.
    pub(super) fn_def: Vec<(Id, Id)>,
    /// `CfgFn(m)`: a free function `m` under `#[cfg]`, once per def.
    pub(super) cfg_fn: Vec<Id>,
    /// `OpenArg(c)`: a call whose first argument is a parameter typed by a type parameter.
    pub(super) open_arg: HashSet<Id>,
    /// `Unseen(c)`: the queried trait is not in scope at call `c` (Rust).
    pub(super) trait_unseen: HashSet<Id>,
    /// `SelfStep(t, m, k)`: `t`'s inherent or trait-declared method `m` takes `self` at
    /// autoref step `k` (0 by value, 1 `&self`, 2 `&mut self`).
    pub(super) self_step: Vec<(Id, Id, u8)>,
    /// `Blanket(tr, m, x)`: `impl<X> tr for X` declares `m`; `X` is a type parameter, no type.
    pub(super) blanket: HashSet<(Id, Id, Id)>,
    /// `ForAll(tr, m)`: `impl<X> tr for X` declares `m`, so any type may have it.
    pub(super) for_all: HashSet<(Id, Id)>,
    /// `ForEvery(m)`: an `impl<T> Tr for T` with no bound has the method `m` (with `self`).
    pub(super) for_every: HashSet<(Id, Id)>,
    /// `TraitIn(fi, n)`: a name the file declares as a type or imports.
    pub(super) trait_in: HashSet<(Id, Id)>,
    /// `NoBody(t, m)`: `t`'s method `m` has no body (a required trait method).
    pub(super) no_body: HashSet<(Id, Id)>,
    /// Rust `Spec(o, m)`: `m` is a method of an inherent `impl o<A>` with a written argument.
    pub(super) spec_method: HashSet<(Id, Id)>,
    /// `TypeDecl(t)`, `Implements(t, s)`, `TraitDef(t)`: declared types, supertypes, interfaces.
    pub(super) type_decl: Vec<Id>,
    pub(super) implements: Vec<(Id, Id)>,
    /// `SuperArg(t, s, i, a)`: `t` extends `s<.., a (i-th), ..>`; `TypeParam(t, i, p)`.
    pub(super) super_arg: Vec<(Id, Id, usize, Id)>,
    pub(super) type_param: Vec<(Id, usize, Id)>,
    /// Java: `ParamBound(t, p, b)`: `t`'s type parameter `p` extends `b`.
    pub(super) param_bound: Vec<(Id, Id, Id)>,
    /// Java: `MethodBound(s, p, b)`: the generic method `s`'s own type parameter `p` extends `b`.
    pub(super) method_bound: Vec<(Id, Id, Id)>,
    /// `Field(o, f, t)`: a typed field; `FieldInit(o, f, v)`: an untyped one's initial value.
    pub(super) field: Vec<(Id, Id, Id)>,
    pub(super) field_init: Vec<(Id, Id, Id)>,
    /// `Alias(a, t)`: `type a = t`, `use t as a`; `ImportIn(t, n)`: a name imported in the file
    /// whose top level is `t`.
    pub(super) alias: Vec<(Id, Id)>,
    pub(super) import_in: Vec<(Id, Id)>,
    pub(super) trait_def: Vec<Id>,
    /// Rules-only: `ECbFree(e, m, i, j)`: parameter `j` of the closure passed as argument `i`
    /// of `m()`; `ECb(e, b, m, i, j)`: the same of `b.m()`; `CbArg(s, i, j, t)`: function `s`
    /// takes a callback as parameter `i` whose parameter `j` is `t`; `FnSym(m, s)`.
    pub(super) e_cb_free: Vec<(Id, Id, usize, usize)>,
    pub(super) e_cb: Vec<(Id, Id, Id, usize, usize)>,
    pub(super) cb_arg: Vec<(Id, usize, usize, Id)>,
    pub(super) fn_sym: Vec<(Id, Id)>,
    /// Go: `EFile(e)` the file of each expression (by id), `FileDir(fi)` each file's package
    /// directory; `PkgVar(d, n, v)`: package `d` declares variable `n` bound to value `v`;
    /// `FnIn(d, m, r)`: package `d` declares function `m` returning `r`, or type `m` (`r` the
    /// type, a conversion `m(x)`); `PkgRef(e, d)`: name `e` is an import of package `d`;
    /// `PkgOut(e)`: an import of a package outside the module; `GoNew(c)`: call `c` is a
    /// composite literal `T{..}`.
    pub(super) e_file: Vec<Id>,
    pub(super) file_dir: Vec<Id>,
    pub(super) pkg_var: Vec<(Id, Id, Id)>,
    /// Rust: `ConstRef(e, n, fi)`: name `e` of file `fi`, written as constants are (no file, for
    /// one written with its path); `PkgVar`'s package is the declaring file.
    pub(super) const_ref: Vec<(Id, Id, Id)>,
    pub(super) fn_in: Vec<(Id, Id, Id)>,
    /// Go: `GenRet(d, m, i, k)`: function `m` of package `d` returns its type parameter, which
    /// parameter `i` binds as itself (k 0), as its element (1) or as its key (2);
    /// `EArg(e, i, x)`: the call `e` has argument `i` = `x`.
    pub(super) gen_ret: Vec<(Id, Id, usize, u8)>,
    pub(super) e_arg: Vec<(Id, usize, Id)>,
    pub(super) pkg_ref: Vec<(Id, Id)>,
    pub(super) pkg_out: Vec<Id>,
    pub(super) go_new: HashSet<Id>,
    /// Go: `Under(t, u)`: defined type `t` is made of collection or function type `u`.
    pub(super) under: Vec<(Id, Id)>,
    /// Go: `Core(t, u)`: defined type `t` is written over `u` (`int`, `struct`, `[]byte`);
    /// `Term(i, u)`: the constraint interface `i` admits types whose core is `u`.
    pub(super) core: Vec<(Id, Id)>,
    pub(super) term: Vec<(Id, Id)>,
    /// Dart: `Sees(fi, d)`: file `fi` sees library `d` unprefixed (its own among them);
    /// `Open(fi)`: one it sees is a repository URI no loaded file answers.
    pub(super) sees: Vec<(Id, Id)>,
    /// Dart: `SeesName(fi, d)`, file `fi` sees the queried name bare in library `d`: imported
    /// unprefixed as its combinators let the name through, and the file's own library if the
    /// name is `_`-private.
    pub(super) sees_name: HashSet<(Id, Id)>,
    pub(super) dart_open: HashSet<Id>,
    /// Dart: `Static(s)`, a `static` member; `Promote(e, t, p)`, `if (y is t)` binds `y` to `e`
    /// where `p` is `y` before the test.
    pub(super) static_sym: HashSet<Id>,
    pub(super) promote: Vec<(Id, Id, Id)>,
    /// Java, C#: `Static(s)` too, and `Private(s)`: neither is inherited as an override.
    pub(super) private_sym: HashSet<Id>,
    /// C#: `Virtual(s)`: `virtual`, `abstract`, `override` or an interface's member;
    /// `Override(s)`; `Public(s)`, not returning by reference; `Explicit(s, i)`: an explicit
    /// member of the interface `i` (`void I.M()`); `Shape(s, r, ps)`, see [`Shape`].
    pub(super) virtual_sym: HashSet<Id>,
    pub(super) override_sym: HashSet<Id>,
    pub(super) public_sym: HashSet<Id>,
    pub(super) shape: HashMap<Id, Shape>,
    pub(super) explicit_of: HashMap<Id, Id>,
    /// C#: `OnlyNew(v, t)`: the local bound to the value `v` holds a `new t(..)` all its life.
    pub(super) only_new: HashMap<Id, Id>,
    /// Java, C#: `Lex(c, ts, is)`: call `c` is written bare inside the types `ts` (innermost
    /// first), in a file that imports the static members of the types `is`.
    pub(super) lex_bare: Vec<(Id, Vec<Id>, Vec<Id>)>,
    /// Java, C#: `Either(e)`: `e` is a conditional `c ? a : b`, of its operands' common type.
    pub(super) either: HashSet<Id>,
    /// Java, C#: `MethTp(m, p, j, i)`: a method named `m` declares the type parameter `p` (its
    /// `i`-th), which its parameter `j` is typed by (`usize::MAX`: none named here).
    pub(super) meth_tp: Vec<(Id, Id, usize, usize)>,
    /// Java, C#: `Outer(t, o)`: type `t` is declared inside type `o`; `ImportStatic(fi, m, t)`:
    /// file `fi` imports the static member `m` of type `t` (`""`: every one).
    pub(super) type_outer: Vec<(Id, Id)>,
    pub(super) static_imp: Vec<(Id, Id, Id)>,
    /// Java, C#: `Arity(s, lo, hi)`: method `s` takes from `lo` to `hi` arguments;
    /// `EArgc(e, n)`, `CallArgc(c, n)`: the call expression `e` / site `c` passes `n` arguments.
    pub(super) arity: HashMap<Id, (usize, usize)>,
    /// Java, C#: `Sig(s, gs)`: method `s` is written with the parameter types `gs`.
    pub(super) sig: HashMap<Id, Vec<Id>>,
    pub(super) e_argc: HashMap<Id, usize>,
    pub(super) call_argc: HashMap<Id, usize>,
    /// The member each asked site names (`Only::asks`).
    pub(super) call_name: HashMap<Id, Id>,
    /// Dart: `ExtSees(fi, d)`, file `fi` imports library `d` (with a prefix or not) as the
    /// combinators let the queried extension through; `Heritage(t, bases, mixins)`, the types
    /// whose bodies `t` inherits: its superclass (a mixin's `on` types) and its mixins in order.
    pub(super) ext_sees: HashSet<(Id, Id, Id)>,
    pub(super) heritage: HashMap<Id, (Vec<Id>, Vec<Id>)>,
    /// C# (`terms`): the methods; the calls as written and the call expression or lambda
    /// parameter each is read for (0: an index whose arguments are not known); `Delegate(t, d)`:
    /// `delegate` type `t` is `Func` / `Action` type `d`; `Positional(t, ps)`: record `t` takes
    /// apart into `ps`; `Struct(t)`.
    pub(super) meths: Vec<Meth>,
    pub(super) sites: Vec<Site>,
    pub(super) e_site: HashMap<Id, usize>,
    pub(super) delegates: HashMap<Id, Id>,
    pub(super) positional: HashMap<Id, Vec<Id>>,
    pub(super) structs: HashSet<Id>,
    /// C#: `CallExpr(c, x)`: the site `c` as an expression, for its arguments; the namespace it
    /// is written in, where it may be an extension method's call; `Bounds(s, n, ts)`: the type
    /// parameter `n` of method `s`, or its parameter `n` of such a type, is constrained to `ts`.
    pub(super) call_expr: Vec<(Id, Id)>,
    pub(super) call_space: HashMap<Id, String>,
    /// C#: `Using(fi, ns)`, file `fi` has `using ns;`.
    pub(super) usings: HashSet<(Id, String)>,
    /// C#: a type named with its qualifier (`Outer.T.M()`), no value.
    pub(super) e_static: HashSet<Id>,
    pub(super) bounds: HashMap<(Id, Id), Vec<Id>>,
    /// C#: `EFnParam(e, t, j)`: parameter `j` of a lambda converted to the delegate type `t`.
    pub(super) e_fn_param: Vec<(Id, Id, usize)>,
}

impl Input {
    pub(super) fn site(&self, e: Id) -> Option<&Site> {
        self.sites.get(*self.e_site.get(&e)?)
    }
}

/// Flattens receiver and type-source trees into expression facts.
pub(super) struct Builder<'a> {
    pub(super) s: Strings<'a>,
    pub(super) i: Input,
    pub(super) next: Id,
    /// The rules-only mode's homes, to pin the type names of file `fi` being loaded.
    pub(super) homes: Option<&'a Homes<'a>>,
    pub(super) fi: usize,
    /// How each typed-value node was written: `new`, `cast`, `literal`.
    pub(super) how_ty: HashMap<Id, &'static str>,
    /// C++ in the rules-only mode (`Flag(5)`); `at`: where the type texts being read are
    /// written, the namespace that decides a twin's name.
    pub(super) cxx: bool,
    pub(super) at: usize,
    /// Go in the rules-only mode.
    pub(super) go: bool,
    /// Dart in the rules-only mode.
    pub(super) dart: bool,
    /// Java and C# in the rules-only mode; each functional interface's single abstract method and
    /// each generic type's parameters, by the type's name (see [`lambda_types`]).
    pub(super) nominal: bool,
    pub(super) sams: HashMap<&'a str, &'a SymbolDef>,
    pub(super) type_params: HashMap<&'a str, &'a [String]>,
    /// Java, C#: the first symbol id of the file being loaded; how deep `site_args` is.
    pub(super) sym_base: Id,
    pub(super) arg_depth: u8,
    /// Java, C#: the sites of one file by name (`site_args`), and the chain links already read,
    /// by the link and the symbol it is read in.
    pub(super) sites: (usize, SitesByName<'a>),
    pub(super) chain_memo: HashMap<(*const ReceiverExpr, Id), Id>,
    /// C#: how many links each expression's chain has; the calls already read, by the symbol
    /// they are read in; the offset of the last one.
    pub(super) links: HashMap<Id, usize>,
    pub(super) site_memo: HashMap<(*const CallSite, Id), usize>,
    pub(super) last_site: usize,
    /// Rust: trait-only supertypes and enum variant / tuple-struct fields.
    pub(super) trait_supers: bool,
    /// Rust: `Generics::rust_star` of the file being loaded.
    pub(super) rust_star: HashMap<usize, bool>,
    /// C++: `Generics::cxx_ptrs`: of the file being loaded, and every file's fields.
    pub(super) cxx_ptrs: HashMap<(usize, &'a str), usize>,
    pub(super) cxx_ptr_fields: HashSet<&'a str>,
    /// Rust: the query is `deref` or `deref_mut`, so free functions' parameters are loaded.
    pub(super) deref_q: bool,
    /// Go: the type parameters of the function being loaded, which hide package types of their
    /// names, each with the type a value of it is read as (see `go_tparams`).
    pub(super) tparams: Vec<(&'a str, &'a str)>,
}

impl<'a> Builder<'a> {
    /// A type text written in the file being loaded, its names pinned to their homes.
    pub(super) fn t(&mut self, t: &'a str) -> Id {
        if let Some(u) = go_tparam_subst(t, &self.tparams) {
            return self.t_owned(u);
        }
        match self.homes.and_then(|h| h.rewrite(self.fi, t, self.at)) {
            Some(r) => self.s.cow(Cow::Owned(r)),
            None => self.s.id(t),
        }
    }

    /// The source text of type `t` of the file being loaded.
    fn type_text(&self, t: &TypeDef) -> &'a str {
        (self.homes.and_then(|h| h.files.get(self.fi))).map_or("", |x| type_source(x.1, t))
    }

    /// The head of a supertype text written in the file being loaded, pinned.
    fn t_head(&mut self, t: &'a str) -> Id {
        match self.homes.and_then(|h| h.rewrite(self.fi, t, self.at)) {
            Some(r) => self.s.cow(Cow::Owned(head(&r, self.cxx).to_string())),
            None => self.s.id(head(t, self.cxx)),
        }
    }

    /// A type text computed from the file being loaded, pinned.
    pub(super) fn t_owned(&mut self, t: String) -> Id {
        let t = go_tparam_subst(&t, &self.tparams).unwrap_or(t);
        let r = self.homes.and_then(|h| h.rewrite(self.fi, &t, self.at));
        self.s.cow(Cow::Owned(r.unwrap_or(t)))
    }

    pub(super) fn node(&mut self, s: Id, at: usize) -> Id {
        let e = self.next;
        self.next += 1;
        self.i.e_at.push((e, s, at));
        if self.go || self.dart || self.nominal {
            self.i.e_file.push(self.fi as Id);
        }
        e
    }

    pub(super) fn name(&mut self, n: &'a str, s: Id, at: usize) -> Id {
        let e = self.node(s, at);
        // C++'s one such keyword is `this`: a `self`, `base` or `parent` there is a value. Go has
        // none; its extractor writes a method's receiver as `this`. Dart's and Java's are `this`,
        // `super`, C#'s `this`, `base`.
        let this = match (self.cxx, self.go) {
            (true, _) | (_, true) => n == "this",
            _ if self.dart || self.nominal => n == "this",
            _ => matches!(n, "self" | "this" | "Self" | "Me" | "MyClass" | "static"),
        };
        let sup = match self.dart || self.nominal {
            true => n == if self.is_cs() { "base" } else { "super" },
            false => matches!(n, "super" | "base" | "MyBase" | "parent"),
        };
        if this {
            self.i.e_self.push(e);
        } else if !self.cxx && !self.go && sup {
            self.i.e_super.push(e);
        } else if let Some(t) = n.strip_suffix(".super").filter(|_| self.nominal) {
            // Java `Iface.super.m()`: that superinterface's method, bound as `super`'s is.
            // ESuper(e), ETy(e, t) <- Flag(nominal), written `t.super`.
            self.at = at;
            let t = self.t(t);
            self.i.e_super.push(e);
            self.i.e_ty.push((e, t));
        } else {
            self.at = at;
            let p = self.t(n);
            let text = n;
            let n = match self.go {
                true => self.s.id(n),
                false => p,
            };
            if p != n {
                self.i.e_pin.insert(e, p);
            }
            self.i.e_name.push((e, n));
            let (path, last) = text.rsplit_once("::").unwrap_or(("", text));
            if self.trait_supers && last.len() > 1 && is_constant(last) {
                let (n, fi) = match path.is_empty() {
                    true => (n, self.fi as Id),
                    false => (self.s.id(last), Id::MAX),
                };
                self.i.const_ref.push((e, n, fi));
            }
        }
        e
    }

    pub(super) fn ty(&mut self, t: &'a str, s: Id, at: usize) -> Id {
        let e = self.node(s, at);
        self.at = at;
        // Rust: `let r: Result<_> = ..` does not tell the type.
        if !t.contains('_') || head(t, self.cxx) != "_" {
            let t = self.t(t);
            self.i.e_ty.push((e, t));
        }
        e
    }

    fn field(&mut self, b: Id, f: &'a str, s: Id, at: usize) -> Id {
        let e = self.node(s, at);
        let f = self.s.id(f);
        self.i.e_field.push((e, b, f));
        if let Some(&n) = self.links.get(&b) {
            self.links.insert(e, n);
        }
        e
    }

    fn elem(&mut self, b: Id, s: Id, at: usize) -> Id {
        let e = self.node(s, at);
        self.i.e_elem.push((e, b));
        if let Some(&n) = self.links.get(&b) {
            self.links.insert(e, n + 1);
        }
        e
    }

    fn call(
        &mut self,
        recv: Option<&'a ReceiverExpr>,
        m: &'a str,
        s: Id,
        at: usize,
        argc: Option<usize>,
    ) -> Id {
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
        self.call_on(b, recv, m, s, at, argc)
    }

    /// The call `m(..)` on the value `b` (written `recv`).
    pub(super) fn call_on(
        &mut self,
        b: Option<Id>,
        recv: Option<&'a ReceiverExpr>,
        m: &'a str,
        s: Id,
        at: usize,
        argc: Option<usize>,
    ) -> Id {
        // Go: `g()` may call a variable `g` of function type.
        let cs = self.is_cs();
        let v = ((self.go || cs) && b.is_none()).then(|| self.name(m, s, at));
        let e = self.node(s, at);
        let (name, m) = (m, self.s.id(m));
        if cs {
            let links = b.map_or(0, |b| self.links.get(&b).copied().unwrap_or(0));
            self.links.insert(e, links + 1);
        }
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
        if let Some(n) = argc.filter(|_| self.nominal) {
            self.i.e_argc.insert(e, n);
            match cs {
                true => self.site_of(e, name, Some(n), None, s, at),
                false => self.site_args(e, name, n, s, at),
            }
        }
        e
    }

    /// Java, C#: the arguments of the call `name(..)` of `argc` arguments that the expression `e`
    /// (the call, or a lambda parameter of it) is read from, as far as they are names,
    /// constructions, literals or calls.
    /// EArg(e, j, x) <- Flag(nominal), the call's argument j is the readable value x.
    // shortcut: the site is found by name, argument count and symbol: the one starting at
    // `at` (a chain link starts where its chain starts), else the nearest one; carry the
    // arguments in `ReceiverExpr::CallChain` if a same-named call beside it is taken for it.
    fn site_args(&mut self, e: Id, name: &str, argc: usize, s: Id, at: usize) {
        let Some(f) = (self.homes.and_then(|h| h.files.get(self.fi))).map(|x| x.0) else {
            return;
        };
        let sym = s.checked_sub(self.sym_base).map(|i| i as usize);
        let sym = sym.filter(|&i| i < f.symbols.len());
        self.index_sites(f);
        let site: Option<&'a CallSite> = (self.sites.1.get(name).into_iter().flatten())
            .map(|x| x.0)
            .filter(|c| c.args.len() == argc && c.enclosing_symbol == sym)
            .min_by_key(|c| c.byte_offset.abs_diff(at));
        let Some(site) = site.filter(|_| self.arg_depth < 3) else {
            return;
        };
        self.arg_depth += 1;
        for (j, a) in site.args.iter().enumerate() {
            let x = match a {
                ArgExpr::Ident(n) => self.name(n, s, at),
                ArgExpr::Constructed(t) => {
                    let x = self.ty(t, s, at);
                    self.how_ty.insert(x, "new");
                    x
                }
                ArgExpr::Literal(p) => self.ty(p.canonical_name(), s, at),
                ArgExpr::Call {
                    receiver,
                    method,
                    arg_count,
                } => self.call(receiver.as_deref(), method, s, at, Some(*arg_count)),
                _ => continue,
            };
            self.i.e_arg.push((e, j, x));
        }
        self.arg_depth -= 1;
    }

    /// Dart: whether the repository declares `method<T>` with a result other than `T` (or a
    /// future of it).
    fn dart_generic(&self, method: &str) -> bool {
        let files = self.homes.map_or(&[][..], |h| h.files);
        let of_param = |raw: &str| {
            (raw.split(|c: char| !is_ident(c)))
                .filter(|w| !matches!(*w, "" | "Future" | "FutureOr"))
                .all(is_type_param)
        };
        let generic = |sig: &str| {
            (sig.split_once(&format!("{method}<"))).is_some_and(|(b, _)| !b.ends_with(is_ident))
        };
        (files.iter().flat_map(|(f, _)| &f.symbols))
            .filter(|m| m.name == method && generic(&m.signature))
            .any(|m| m.return_type.as_ref().is_none_or(|r| !of_param(&r.raw)))
    }

    /// Whether the file being loaded is C# (in the rules-only mode).
    pub(super) fn is_cs(&self) -> bool {
        self.nominal
            && (self.homes.and_then(|h| h.files.get(self.fi)))
                .is_some_and(|x| matches!(x.0.lang, LangId::CSharp | LangId::VisualBasic))
    }

    /// The file's sites by name, each with the links of its chain, read once: a chain has a
    /// link per call, and counting a site's links per lookup walks the whole chain.
    fn index_sites(&mut self, f: &'a crate::ir::FileFacts) {
        if self.sites.0 == self.fi && !self.sites.1.is_empty() {
            return;
        }
        let mut by = SitesByName::new();
        for c in &f.calls {
            (by.entry(c.callee_name.as_str()).or_default()).push((c, site_links(c)));
        }
        self.sites = (self.fi, by);
    }

    /// C#: the call `name` that `site_of` reads, by the symbol `s` and the offset `at`.
    fn find_site(
        &mut self,
        name: &str,
        argc: Option<usize>,
        arg: Option<(usize, bool)>,
        s: Id,
        at: usize,
        links: usize,
    ) -> Option<&'a CallSite> {
        let f = self.homes.and_then(|h| h.files.get(self.fi))?.0;
        let sym = s.checked_sub(self.sym_base).map(|i| i as usize);
        let sym = sym.filter(|&i| i < f.symbols.len());
        self.index_sites(f);
        let is_lambda = |c: &CallSite, i: usize| {
            let a = match c.args.get(i) {
                Some(ArgExpr::Named { value, .. }) => Some(value.as_ref()),
                a => a,
            };
            matches!(a, Some(ArgExpr::Lambda { at: l, .. }) if *l == at)
        };
        (self.sites.1.get(name).into_iter().flatten())
            .filter(|(c, _)| argc.is_none_or(|n| c.args.len() == n))
            .filter(|(c, _)| match arg {
                Some((i, false)) => is_lambda(c, i),
                Some((_, true)) => c.byte_offset <= at,
                None => c.byte_offset >= at,
            })
            .min_by_key(|&&(c, n)| {
                (
                    c.enclosing_symbol != sym,
                    c.byte_offset.abs_diff(at),
                    arg.is_none() && n != links,
                )
            })
            .map(|x| x.0)
    }

    /// C#: the call `name(..)` of `argc` arguments that the expression `e` is read from: the
    /// call itself, asked at `at` (a chain link starts where its chain starts, a local's value
    /// after its name), or the one argument `arg` of which is the lambda whose parameter `e` is
    /// (it starts at `at`) or, the `bool`, the `out var` declared at `at`.
    /// Site(e, x), EArg(e, j, a) <- Flag(csharp), the call x's argument j is a.
    fn site_of(
        &mut self,
        e: Id,
        name: &str,
        argc: Option<usize>,
        arg: Option<(usize, bool)>,
        s: Id,
        at: usize,
    ) {
        let links = self.links.get(&e).copied().unwrap_or(1);
        let site = self.find_site(name, argc, arg, s, at, links);
        let Some(site) = site.filter(|_| self.arg_depth < 16) else {
            return;
        };
        if let Some(&i) = self.site_memo.get(&(std::ptr::from_ref(site), s)) {
            self.i.e_site.insert(e, i);
            self.last_site = site.byte_offset;
            // Its arguments are needed for `e` too.
            let args = (self.i.sites.get(i)).map_or(Vec::new(), |x| x.args.clone());
            self.push_args(e, &args);
            return;
        }
        let i = self.i.sites.len();
        self.site_memo.insert((std::ptr::from_ref(site), s), i);
        self.i.e_site.insert(e, i);
        let mut read = Site::default();
        self.at = at;
        for t in &site.type_args {
            read.targs.push(self.t(t));
        }
        self.i.sites.push(Site::default());
        self.arg_depth += 1;
        // The arguments start after the call does: a call of the same name among them is the
        // next one, not this one.
        let mut from = site.byte_offset + 1;
        for a in &site.args {
            let (n, a) = match a {
                ArgExpr::Named { name, value } => (Some(self.s.id(name)), value.as_ref()),
                a => (None, a),
            };
            let v = match a {
                ArgExpr::Ident(n) => ArgV::Value(self.name(n, s, from)),
                ArgExpr::Constructed(t) => {
                    let x = self.ty(t, s, from);
                    self.how_ty.insert(x, "new");
                    ArgV::Value(x)
                }
                ArgExpr::Literal(p) => ArgV::Value(self.ty(
                    match p {
                        crate::ir::PrimitiveType::Float => "double",
                        p => p.canonical_name(),
                    },
                    s,
                    from,
                )),
                ArgExpr::Call {
                    receiver,
                    method,
                    arg_count,
                } => {
                    self.last_site = from;
                    let x = self.call(receiver.as_deref(), method, s, from, Some(*arg_count));
                    from = from.max(self.last_site + 1);
                    ArgV::Value(x)
                }
                ArgExpr::Lambda {
                    params, body, at, ..
                } => ArgV::Lambda {
                    params: *params,
                    body: (body.as_ref()).map(|(at, b)| self.recv(b, s, *at)),
                }
                .after(&mut from, *at),
                ArgExpr::Member { receiver, name } => {
                    let b = self.recv(receiver, s, from);
                    ArgV::Group(b, self.s.id(name))
                }
                ArgExpr::Named { .. } | ArgExpr::Unknown => ArgV::Unknown,
            };
            read.args.push((n, v));
        }
        self.arg_depth -= 1;
        self.last_site = site.byte_offset;
        self.push_args(e, &read.args);
        if let Some(slot) = self.i.sites.get_mut(i) {
            *slot = read;
        }
    }

    fn push_args(&mut self, e: Id, args: &[(Option<Id>, ArgV)]) {
        for (j, (_, a)) in args.iter().enumerate() {
            let x = match a {
                ArgV::Value(x) | ArgV::Lambda { body: Some(x), .. } | ArgV::Group(x, _) => *x,
                _ => continue,
            };
            self.i.e_arg.push((e, j, x));
        }
    }

    /// C#: the method `s` (its symbol `id`) of the file `f`, for `terms`.
    fn meth(&mut self, s: &'a SymbolDef, id: Id, owner: Id, ext: bool, space: Option<String>) {
        let squeezed = |t: &str| t.split_whitespace().collect::<String>();
        // The written text only where it differs by a type parameter's constraint: it has no
        // spaces, which a tuple's element names need.
        let mut text = |w: Option<&'a String>, r: Option<&'a crate::ir::TypeRef>| match (w, r) {
            (Some(w), Some(r)) if *w == squeezed(&r.raw) => self.t(&r.raw),
            (Some(w), _) => self.t(w),
            (None, r) => self.t(r.map_or("", |r| r.raw.as_str())),
        };
        let params = (s.params.iter().enumerate())
            .map(|(i, p)| text(s.decl.written_params.get(i), p.type_ref.as_ref()))
            .collect();
        let ret = text(s.decl.written_return.as_ref(), s.return_type.as_ref());
        let bound = text(None, s.return_type.as_ref());
        let m = Meth {
            sym: id,
            owner,
            name: self.s.id(&s.name),
            ext,
            params,
            names: s.params.iter().map(|p| self.s.id(&p.name)).collect(),
            variadic: s.params.last().is_some_and(|p| p.is_variadic),
            tparams: (s.decl.type_params.iter())
                .map(|(p, _)| self.s.id(p))
                .collect(),
            ret,
            bound,
            space: space.unwrap_or_default(),
        };
        self.i.meths.push(m);
    }

    pub(super) fn recv(&mut self, r: &'a ReceiverExpr, s: Id, at: usize) -> Id {
        match r {
            ReceiverExpr::This => self.name("this", s, at),
            ReceiverExpr::Ident(n) => self.name(n, s, at),
            ReceiverExpr::FieldChain(v) => {
                // Java (JLS 6.5.2): leading names that are no variable name a type through its
                // package or its outer types (`util.Util`, `Outer.Inner`).
                let (k, outside) = self.type_prefix(v, at);
                let mut e = match k {
                    0 => self.name(v.first().map_or("", String::as_str), s, at),
                    _ => {
                        let e = self.node(s, at);
                        self.at = at;
                        // `com.google.Hashing`: a type of a package the repository has not.
                        let t = match outside {
                            true => self.s.cow(Cow::Owned(format!("{}@{}", v[k], super::LIB))),
                            false => self.t_owned(v[..=k].join(".")),
                        };
                        self.i.e_ty.push((e, t));
                        self.how_ty.insert(e, "static");
                        self.i.e_static.insert(e);
                        e
                    }
                };
                for f in v.iter().skip(k + 1) {
                    e = self.field(e, f, s, at);
                }
                e
            }
            // C# `sp.GetRequiredService<IRepo>()`: a call, whose site has its type arguments.
            ReceiverExpr::Lookup {
                receiver,
                method,
                arg_count,
                ..
            } if self.is_cs() => self.call(receiver.as_deref(), method, s, at, Some(*arg_count)),
            // Java `Main.<C2>id(x)`: a call written with its type arguments.
            // ETyArg(e, i, t) <- Flag(nominal), the call e is written with type argument i.
            ReceiverExpr::Lookup {
                receiver,
                method,
                arg_count,
                class,
            } if self.nominal && class.starts_with('<') => {
                let e = self.call(receiver.as_deref(), method, s, at, Some(*arg_count));
                let args = class.trim_start_matches('<').trim_end_matches('>');
                for (i, a) in crate::ir::split_top_level(args, ',')
                    .into_iter()
                    .enumerate()
                {
                    self.at = at;
                    let t = self.t(a.trim());
                    self.i.e_targ.push((e, i, t));
                }
                e
            }
            // Java `f.fetch("k", Basic.class)` of `<T> Optional<T> fetch(String, Class<T>)`: the
            // result with the class for `T`; of any other method, the call's own result
            // (`LoggerFactory.getLogger(Other.class)` is no `Other`).
            ReceiverExpr::Lookup {
                receiver,
                method,
                arg_count,
                class,
            } if self.nominal => {
                let e = self.call(receiver.as_deref(), method, s, at, Some(*arg_count));
                let files = self.homes.map_or(&[][..], |h| h.files);
                let named = || {
                    (files.iter().flat_map(|(f, _)| &f.symbols)).filter(|sym| sym.name == *method)
                };
                // A library's data client or JPA (`em.find(User.class, id)`) and
                // `getAnnotation(A.class)` give the class too, as the matcher's list has it.
                let library = match *arg_count {
                    1 => matches!(method.as_str(), "getAnnotation" | "getDeclaredAnnotation"),
                    _ => matches!(
                        method.as_str(),
                        "fetch" | "get" | "list" | "listAll" | "find" | "getReference"
                    ),
                };
                let result = (named())
                    .find_map(|sym| {
                        let t = crate::resolve::infer::class_param(sym)?;
                        let raw = &sym.return_type.as_ref()?.raw;
                        Some(crate::resolve::infer::apply_subst(
                            raw,
                            &[(t, class.clone())],
                        ))
                    })
                    .or_else(|| (library && named().next().is_none()).then(|| class.clone()));
                match result {
                    Some(r) => {
                        let x = self.node(s, at);
                        self.at = at;
                        let t = self.t_owned(r);
                        self.i.e_ty.push((x, t));
                        self.how_ty.insert(x, "class literal");
                        // The call is still read (as an argument no parameter index names):
                        // the rules ask for its method's declaration, which may take the class.
                        self.i.e_arg.push((x, usize::MAX - 1, e));
                        x
                    }
                    None => e,
                }
            }
            // Dart `context.read<T>()`: only a generic method can take the type argument, so one
            // of the repository that gives anything but its parameter decides.
            ReceiverExpr::Lookup {
                receiver,
                method,
                arg_count,
                ..
            } if self.dart && self.dart_generic(method) => {
                self.call(receiver.as_deref(), method, s, at, Some(*arg_count))
            }
            ReceiverExpr::Lookup { class: t, .. } if self.dart => {
                let e = self.ty(t, s, at);
                self.how_ty.insert(e, "type argument");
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
            // Java, C#: a chain is walked link by link, each read once per symbol: a long one
            // (`b.attr(..).attr(..)`, a thousand links, with a lambda per link that names the
            // chain before it) neither recurses nor is rebuilt per lambda.
            ReceiverExpr::CallChain { .. } if self.nominal => {
                let (mut links, mut cur, mut base) = (Vec::new(), r, None);
                loop {
                    if let Some(&e) = self.chain_memo.get(&(std::ptr::from_ref(cur), s)) {
                        base = Some(e);
                        break;
                    }
                    match cur {
                        ReceiverExpr::CallChain {
                            receiver: Some(inner),
                            ..
                        } => {
                            links.push(cur);
                            cur = inner.as_ref();
                        }
                        _ => break,
                    }
                }
                let mut e = match (base, cur) {
                    (Some(e), _) => e,
                    (
                        None,
                        ReceiverExpr::CallChain {
                            method, arg_count, ..
                        },
                    ) => self.call(None, method, s, at, Some(*arg_count)),
                    (None, other) => self.recv(other, s, at),
                };
                self.chain_memo.insert((std::ptr::from_ref(cur), s), e);
                for link in links.into_iter().rev() {
                    if let ReceiverExpr::CallChain {
                        method, arg_count, ..
                    } = link
                    {
                        e = self.call_on(Some(e), None, method, s, at, Some(*arg_count));
                        self.chain_memo.insert((std::ptr::from_ref(link), s), e);
                    }
                }
                e
            }
            ReceiverExpr::CallChain {
                receiver,
                method,
                arg_count,
                ..
            } => {
                // Once per symbol too: every call of a chain carries the links before it, and
                // reading them again per call made n links n^2 expressions.
                let key = (std::ptr::from_ref(r), s);
                if let Some(&e) = self.chain_memo.get(&key) {
                    return e;
                }
                let e = self.call(receiver.as_deref(), method, s, at, Some(*arg_count));
                self.chain_memo.insert(key, e);
                e
            }
            // EArg(e, i, a) <- Flag(4), the call e's argument i is a readable value a.
            ReceiverExpr::RustCall {
                call,
                args,
                type_args,
            } => {
                let e = self.recv(call, s, at);
                // ETyArg(e, i, t) <- Flag(4), the call e is written with type argument i.
                for (i, a) in type_args.iter().enumerate() {
                    self.at = at;
                    let t = self.t(a);
                    self.i.e_targ.push((e, i, t));
                }
                for (i, a) in args.iter().enumerate() {
                    if let Some(a) = a {
                        let a = self.recv(a, s, at);
                        self.i.e_arg.push((e, i, a));
                    }
                }
                e
            }
            ReceiverExpr::Element(b) => {
                let (mut of, mut depth) = (&**b, 1);
                while let ReceiverExpr::Element(x) = of {
                    (of, depth) = (x, depth + 1);
                }
                // `p[0]` of `Mat* p` is a `Mat`, whatever `Mat::operator[]` returns.
                // shortcut: a field so indexed stays untyped if its type has an `operator[]`:
                // fields are known by name only.
                let (own, field) = match of {
                    ReceiverExpr::Ident(n) => {
                        let sym = s.checked_sub(self.sym_base).map(|i| i as usize);
                        let own = sym.and_then(|i| self.cxx_ptrs.get(&(i, n.as_str())));
                        (own.copied().unwrap_or(0), Some(n))
                    }
                    ReceiverExpr::Field(_, n) => (0, Some(n)),
                    ReceiverExpr::FieldChain(v) => (0, v.last()),
                    _ => (0, None),
                };
                if depth <= own {
                    return self.recv(of, s, at);
                }
                let pointer =
                    own == 0 && field.is_some_and(|n| self.cxx_ptr_fields.contains(n.as_str()));
                let b = self.recv(b, s, at);
                let e = self.elem(b, s, at);
                if self.cxx {
                    let m = self
                        .s
                        .id(if pointer { INDEX_POINTER } else { "operator[]" });
                    self.i.e_call.push((e, b, m));
                }
                if self.is_cs() {
                    // An index, not a `foreach` element, whose call of `this` may not be found.
                    self.i.e_site.insert(e, 0);
                    self.links.entry(e).or_insert(1);
                    self.site_of(e, "this", None, None, s, at);
                }
                e
            }
            // Rust: `*x` of an owned value calls `deref`; of a reference it is `x`; else unknown.
            ReceiverExpr::Star(x, k) => match self.rust_star.get(k) {
                Some(true) => self.call(Some(x), "deref", s, at, None),
                Some(false) => self.node(s, at),
                None => self.recv(x, s, at),
            },
            ReceiverExpr::Field(b, f) => {
                let b = self.recv(b, s, at);
                self.field(b, f, s, at)
            }
            // Java `(c ? a : b).m()`: either operand's value.
            // Either(e), EAlt(e, a), EAlt(e, b) <- Flag(nominal), written `c ? a : b`.
            ReceiverExpr::Either(a, b) if self.nominal => {
                let (first, second) = (a, b);
                self.last_site = at;
                let a = self.recv(first, s, at);
                // C#: a call in the second operand is written after those of the first.
                let from = match self.is_cs() && !Arc::ptr_eq(first, second) {
                    true if self.last_site > at => self.last_site + 1,
                    _ => at,
                };
                let b = self.recv(second, s, from);
                let e = self.node(s, at);
                self.i.e_alt.extend([(e, a), (e, b)]);
                self.i.either.insert(e);
                e
            }
            _ => self.node(s, at),
        }
    }

    /// Java (JLS 9.9): the type of parameter `j` of the single abstract method of the
    /// functional interface `fn_type`, the interface's type arguments substituted.
    // shortcut: interfaces are found by simple name, and an abstract method inherited from a
    // superinterface is not counted; pin the name if two packages declare the interface.
    fn sam_param(&self, fn_type: &str, j: usize) -> Option<String> {
        if !self.nominal {
            return None;
        }
        let base = base_name(fn_type);
        let pt = self.sams.get(base)?.params.get(j)?.type_ref.as_ref()?;
        let pt = pt.raw.trim();
        let ps = self.type_params.get(base).copied().unwrap_or(&[]);
        Some(match ps.iter().position(|p| p == pt) {
            Some(i) => {
                let a = targ_raw(fn_type, i)?;
                let a = a.strip_prefix("? super ").unwrap_or(a);
                a.strip_prefix("? extends ").unwrap_or(a).to_string()
            }
            None => pt.to_string(),
        })
    }

    /// Java, C#: the index of the last name of `chain`'s leading type name (0: none), and whether
    /// it is an outside type. The first name is no parameter, local or field in scope at `at`;
    /// the last is a repository type and those before it are package segments or repository
    /// types, or (outside) it is the first capitalised name after lower-case package segments.
    // shortcut: a field of a type named like a member type is not seen; check `FieldT` in
    // `solve` if a chain through such a field is mistyped.
    fn type_prefix(&self, chain: &[String], at: usize) -> (usize, bool) {
        let Some((h, first)) = (self.homes.filter(|_| self.nominal)).zip(chain.first()) else {
            return (0, false);
        };
        let Some((f, _)) = h.files.get(self.fi) else {
            return (0, false);
        };
        // `this.MAPPER`, `Outer.this.MAPPER`: a value's field.
        if matches!(first.as_str(), "this" | "super") || first.ends_with(".this") {
            return (0, false);
        }
        let around = |sp: &crate::ir::Span| sp.start_byte <= at && at < sp.end_byte;
        let var = (f.symbols.iter().filter(|s| around(&s.span))).any(|s| {
            s.params.iter().any(|p| p.name == *first) || s.locals.iter().any(|l| l.name == *first)
        }) || (f.types.iter().filter(|t| around(&t.span)))
            .any(|t| t.fields.iter().any(|fd| fd.name == *first));
        if var {
            return (0, false);
        }
        let cs = f.lang == LangId::CSharp;
        let ty = |n: &String| h.repo.contains(n.as_str());
        let pkg = |n: &String| n.starts_with(|c: char| c.is_ascii_lowercase());
        // `MediaType.Video` beside a class `Video` is the enum's value: a type has no member and
        // nested type of one name (CS0102).
        let has_field = |t: &String, n: &String| {
            let mut types = h.files.iter().flat_map(|(f, _)| &f.types);
            types.any(|d| d.name == *t && d.fields.iter().any(|fd| fd.name == *n))
        };
        let repo = (1..chain.len()).rev().find(|&k| {
            // C#: a namespace has no case of its own; the homes tell its types.
            let named = || {
                let pin = h.pin_session(self.fi, &chain[..=k].join("."), at);
                pin.is_some_and(|p| !p.ends_with(super::LIB))
            };
            ty(&chain[k])
                && (chain[..k].iter().all(|n| ty(n) || pkg(n)) || cs && named())
                && !(cs && has_field(&chain[k - 1], &chain[k]))
        });
        if let Some(k) = repo {
            return (k, false);
        }
        let cap = |n: &String| n.starts_with(|c: char| c.is_ascii_uppercase());
        match chain.iter().position(cap) {
            Some(k) if k > 0 && chain[..k].iter().all(pkg) && !self.inherits_field(first, at) => {
                (k, true)
            }
            _ => (0, false),
        }
    }

    /// Whether a supertype of a type around byte `at`, by simple name among the loaded files,
    /// declares a field `name`.
    fn inherits_field(&self, name: &str, at: usize) -> bool {
        let Some(h) = self.homes else {
            return false;
        };
        let supers = |t: &TypeDef| {
            t.supertypes
                .iter()
                .map(|s| normalize_type_name(s))
                .collect()
        };
        let mut todo: Vec<String> = (h.files.get(self.fi).into_iter())
            .flat_map(|(f, _)| &f.types)
            .filter(|t| t.span.start_byte <= at && at < t.span.end_byte)
            .flat_map(|t| -> Vec<String> { supers(t) })
            .collect();
        let mut seen = HashSet::new();
        while let Some(n) = todo.pop() {
            if !seen.insert(n.clone()) {
                continue;
            }
            for t in (h.files.iter().flat_map(|(f, _)| &f.types)).filter(|t| t.name == n) {
                if t.fields.iter().any(|fd| fd.name == name) {
                    return true;
                }
                todo.extend(supers(t));
            }
        }
        false
    }

    fn only_new(&mut self, f: &'a FileFacts, l: &crate::ir::LocalBinding, v: Id) {
        let made = |(at, _): &&(usize, String)| *at == l.decl_byte && !l.name.ends_with("()");
        if let Some((_, t)) = f.generics.cs_only_new.iter().find(made) {
            let t = self.t(t);
            self.i.only_new.insert(v, t);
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
                receiver,
                method,
                arg_count,
            } => self.call(receiver.as_ref(), method, s, at, Some(*arg_count)),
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
                arg_count,
                arg_index,
                param_index,
            } if self.homes.is_some() && (param_index.is_some() || self.is_cs()) => {
                // C#: the receiver is before the lambda, so its calls are read from the site's start.
                let arg = Some((*arg_index, param_index.is_none()));
                let site = (self.is_cs())
                    .then(|| self.find_site(method, Some(*arg_count), arg, s, at, 1))
                    .flatten();
                let from = site.map_or(at, |c| c.byte_offset);
                let b = receiver.as_ref().map(|r| self.recv(r, s, from));
                let e = self.node(s, at);
                let m = self.s.id(method);
                // C#: no index is the `out var` itself.
                let j = param_index.unwrap_or(usize::MAX);
                match b {
                    Some(b) => self.i.e_cb.push((e, b, m, *arg_index, j)),
                    None => self.i.e_cb_free.push((e, m, *arg_index, j)),
                }
                if self.is_cs() {
                    self.i.e_argc.insert(e, *arg_count);
                    self.site_of(e, method, Some(*arg_count), arg, s, at);
                    return e;
                }
                // Java, C#: the call's other arguments may bind the method's type parameter that
                // types the lambda's parameter (`each(new C2(), c -> ..)`).
                if self.nominal {
                    self.site_args(e, method, *arg_count, s, at);
                }
                e
            }
            // Java, C#: `Cons<C1> k = c -> ..`: the lambda's parameter is the interface method's.
            TypeSource::FnParam { fn_type, index } if self.nominal => {
                let e = self.node(s, at);
                if self.is_cs() {
                    self.at = at;
                    let t = self.t(fn_type);
                    self.i.e_fn_param.push((e, t, *index));
                    return e;
                }
                let lib = || callback_param_type(fn_type, *index).map(|t| t.raw);
                if let Some(t) = self.sam_param(fn_type, *index).or_else(lib) {
                    self.at = at;
                    let t = self.t_owned(t);
                    self.i.e_ty.push((e, t));
                    self.how_ty.insert(e, "lambda param");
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

    pub(super) fn load_file(
        &mut self,
        f: &'a FileFacts,
        src: &str,
        base: Id,
        hot: &[bool],
        fi: Id,
    ) {
        let top = base + f.symbols.len() as Id;
        self.sym_base = base;
        self.rust_star = f.generics.rust_star.iter().copied().collect();
        self.cxx_ptrs = (f.generics.cxx_ptrs.iter())
            .filter_map(|(s, name, n)| Some((((*s)?, name.as_str()), *n)))
            .collect();
        if self.trait_supers {
            for imp in &f.imports {
                let name = self.s.id(&imp.original_name);
                self.i.trait_in.insert((fi, name));
            }
        }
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
            self.i.local.push((
                top,
                n,
                l.decl_byte.max(l.scope_span.start_byte),
                l.scope_span.end_byte,
                v,
            ));
            // Go: a package's variables are seen by all its files (Dart: a library's).
            // PkgVar(d, n, v) <- Flag(go), FileDir(fi, d), TopLocal(fi, n, v).
            // PkgVar(fi, n, v) <- Flag(rust), TopLocal(fi, n, v).
            if self.go || self.dart {
                self.i.pkg_var.push((dir, n, v));
            } else if self.trait_supers {
                self.i.pkg_var.push((self.fi as Id, n, v));
            }
        }
        let cs = self.is_cs();
        if cs {
            self.at = 0;
            for (n, d) in &f.fn_aliases {
                let (n, d) = (self.t(n), self.t(d));
                self.i.delegates.insert(n, d);
            }
            if self.i.sites.is_empty() {
                self.i.sites.push(Site::default());
            }
        }
        for t in &f.types {
            self.at = t.span.start_byte;
            let tn = self.t(&t.name);
            if cs && t.kind == TypeKind::Struct {
                self.i.structs.insert(tn);
            }
            // §15.16.4: the parameters of a positional record are its first fields, of one span.
            if let Some(sp) = t.fields.first().map(|x| x.span).filter(|_| cs) {
                let ps = (t.fields.iter().take_while(|x| x.span == sp))
                    .map(|x| self.t(x.type_ref.as_ref().map_or("", |r| r.raw.as_str())))
                    .collect();
                self.i.positional.insert(tn, ps);
            }
            if matches!(t.kind, TypeKind::Trait | TypeKind::Interface) {
                self.i.trait_def.push(tn);
            }
            self.i.type_decl.push(tn);
            self.i.type_in.push((fi, tn));
            self.i.trait_in.insert((fi, tn));
            if self.nominal {
                let inside = |o: &&crate::ir::TypeDef| {
                    !std::ptr::eq(*o, t)
                        && o.span.start_byte <= t.span.start_byte
                        && t.span.end_byte <= o.span.end_byte
                };
                for o in f.types.iter().filter(inside) {
                    self.at = o.span.start_byte;
                    let on = self.t(&o.name);
                    self.i.type_outer.push((tn, on));
                }
                self.at = t.span.start_byte;
            }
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
            let body = if self.go { self.type_text(t) } else { "" };
            // Dart: `extends p.Base` keeps the import prefix the extractor's name drops.
            let dart_head = (self.dart.then(|| self.type_text(t)))
                .and_then(|s| s.split(['{', ';']).next())
                .unwrap_or("");
            // Java, C#: so does `extends LabelSelector.Builder`.
            let type_body = if self.nominal { self.type_text(t) } else { "" };
            let written = |sup: &'a str| {
                (go_embedded(body, sup))
                    .or_else(|| dart_written(dart_head, sup))
                    .or_else(|| written_super(type_body, &t.name, sup))
                    .unwrap_or(sup)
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
                let body = self.type_text(t);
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
            // Java (JLS 8.9.3): an enum's implicit `valueOf(String)` and `values()`.
            // Method(t, valueOf, t, _), Method(t, values, t[], _) <- Flag(java), EnumDef(t).
            if self.nominal && f.lang != LangId::CSharp && t.kind == TypeKind::Enum {
                let arr = format!("{}[]", self.s.strs[tn as usize]);
                let (value_of, values) = (self.s.id("valueOf"), self.s.id("values"));
                let arr = self.s.cow(Cow::Owned(arr));
                self.i.method.push((tn, value_of, tn, top));
                self.i.method.push((tn, values, arr, top));
            }
            for fd in &t.fields {
                let name = self.s.id(&fd.name);
                if let Some(tr) = &fd.type_ref {
                    // A nested type's name is read inside the type (C# §7.8.2, JLS 6.4.1).
                    let head = self.at;
                    if self.nominal {
                        self.at = fd.span.start_byte;
                    }
                    // Java: `M mapper` of `Dao<M extends Base>` is the bound, and what a subclass
                    // binds `M` to (as a method's `written_return`).
                    for w in std::iter::once(&tr.raw).chain(&fd.written) {
                        let ty = self.t(w);
                        self.i.field.push((tn, name, ty));
                    }
                    self.at = head;
                } else if let Some(init) = &fd.init {
                    let v = self.source(init, top, fd.span.start_byte);
                    self.i.field_init.push((tn, name, v));
                }
            }
        }
        for (t, sup, args) in &f.generics.supers {
            // Java, C#: named as the type's header writes it, and pinned there.
            let td = (f.types.iter()).find(|x| self.nominal && x.name == *t);
            let sup = td.map_or(sup.as_str(), |x| {
                self.at = x.span.start_byte;
                written_super(self.type_text(x), t, sup).unwrap_or(sup)
            });
            let (t, sup) = (self.t(t), self.t_head(sup));
            for (i, a) in args.iter().enumerate() {
                let a = self.t(a);
                self.i.super_arg.push((t, sup, i, a));
            }
        }
        for (t, ps) in &f.generics.params {
            if let Some(td) = (f.types.iter()).find(|x| self.nominal && x.name == *t) {
                self.at = td.span.start_byte;
            }
            let t = self.t(t);
            for (i, p) in ps.iter().enumerate() {
                // Java: marked where a class has its name (`PARAM`), as the members' types are.
                let p = match self.nominal && !self.is_cs() {
                    true => self.t(p),
                    false => self.s.id(p),
                };
                self.i.type_param.push((t, i, p));
            }
        }
        for (t, p, b) in &f.generics.param_bounds {
            if let Some(td) = f.types.iter().find(|x| x.name == *t) {
                self.at = td.span.start_byte;
            }
            let bound = (self.t(t), self.t(p), self.t(b));
            self.i.param_bound.push(bound);
        }
        for (i, n, list) in f.generics.cs_constraints.iter().filter(|_| cs) {
            self.at = f.symbols.get(*i).map_or(0, |s| s.span.start_byte);
            let ts = list.iter().map(|t| self.t(t)).collect();
            let n = self.s.id(n);
            self.i.bounds.insert((base + *i as Id, n), ts);
        }
        for (i, t) in &f.generics.cs_explicit {
            self.at = f.symbols.get(*i).map_or(0, |s| s.span.start_byte);
            let t = self.t(t);
            self.i.explicit_of.insert(base + *i as Id, t);
        }
        for (i, p, bd) in &f.generics.sym_bounds {
            let (p, bd) = (self.s.id(p), self.t(bd));
            self.i.sym_bound.push((base + *i as Id, p, bd));
        }
        // Rust: enum variant and tuple-struct fields (`Variant.field`, `Variant.i`, `i`), kept
        // out of `TypeDef.fields` so symbol lookup and impact diffs never see synthetic keys.
        // Field(t, f, ty) <- Flag(trait_supers), VariantField(t, f, ty).
        if self.trait_supers {
            for (t, field_key, ty) in &f.generics.variant_fields {
                let tn = self.t(t);
                let fk = self.s.id(field_key);
                let ty = self.t(ty);
                self.i.field.push((tn, fk, ty));
            }
        }
        // AssocTy(x, tr, n, t) <- Flag(trait_supers), RustAssoc(x, tr, n, t).
        if self.trait_supers {
            for (x, tr, n, t) in &f.generics.rust_assoc {
                let item = n == "Item" && matches!(tr.as_str(), "Iterator" | "IntoIterator");
                let index = tr == "Index" && n == "Output";
                let iter = tr == "Iterator";
                let deref = tr == "Deref" && n == "Target";
                let (x, tr, n, t) = (self.t(x), self.s.id(tr), self.s.id(n), self.t(t));
                self.i.assoc_ty.push((x, tr, n, t));
                if deref {
                    self.i.deref_to.push((x, t));
                }
                if item {
                    self.i.item_ty.push((x, t, iter));
                }
                if index {
                    self.i.index_ty.push((x, t));
                }
            }
        }
        let usings = f.generics.cs_usings.iter().map(|ns| (fi, ns.clone()));
        self.i.usings.extend(usings);
        // Dart: prefixes and visible libraries come with the file's context (`PkgRef`, `Sees`).
        let dart = self.dart;
        for im in f.imports.iter().filter(|_| !dart) {
            let l = self.s.id(&im.local_name);
            self.i.import_in.push((top, l));
            // ImportStatic(fi, m, t) <- Flag(nominal), `import static p.T.m;` / `import static p.T.*;`.
            if self.nominal {
                self.at = 0;
                let all = im
                    .module_path
                    .strip_prefix(crate::lang::csharp::STATIC_USING);
                match (all, im.module_path.rsplit_once('.')) {
                    (Some(_), _) => {
                        let t = self.t(&im.local_name);
                        let any = self.s.id("");
                        self.i.static_imp.push((fi, any, t));
                    }
                    (None, Some((ty, m))) if m == im.local_name => {
                        let t = self.t_owned(ty.to_string());
                        self.i.static_imp.push((fi, l, t));
                    }
                    _ => {}
                }
            }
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
                true => go_tparams(&s.decl),
                false => Vec::new(),
            };
            self.i.sym_top.push((id, top));
            self.at = s.span.start_byte;
            // Rust: `fn f<P: Tr>(a: P) -> P::N` has no return type of its own (`head` would read
            // a repository type named `N`); `RustProj` types its calls.
            let proj =
                (f.generics.rust_proj.iter().filter(|_| self.trait_supers)).find(|p| p.0 == i);
            let raw = match &s.return_type {
                Some(t) if proj.is_none() => t.raw.as_str(),
                _ => "",
            };
            let ret = self.t(if self.go { go_result(raw) } else { raw });
            let name = self.s.id(&s.name);
            if self.deref_q && s.owner_type.is_none() {
                for (pi, p) in s.params.iter().enumerate() {
                    if let Some(t) = &p.type_ref {
                        let t = self.t(&t.raw);
                        self.i.fn_param.push((name, pi, t));
                    }
                }
            }
            // shortcut: `P::N` of a method, or of the impl's own type parameter, is not typed.
            if let Some((_, Some(pi), n)) = proj.filter(|_| s.owner_type.is_none()) {
                let n = self.s.id(n);
                self.i.rust_proj.push((name, *pi, n));
            }
            match &s.owner_type {
                Some(o) => {
                    let o = match &s.decl.written_on {
                        Some(on) => self.t_head(on),
                        None => self.t(o),
                    };
                    let ext = s.trait_name.as_ref().filter(|_| !s.decl.has(MOD_EXPLICIT));
                    if let Some(cls) = ext {
                        let cls = self.s.id(cls);
                        self.i.ext_of.push((cls, name, o, dir));
                        // FnIn(d, x, x) <- Flag(dart), FileDir(fi, d), ExtOf(x, _, _, d).
                        //     (an explicit application `p.X(o)`)
                        if self.dart {
                            self.i.fn_in.push((dir, cls, cls));
                        }
                    }
                    if s.decl.written_on.is_some() || cs && ext.is_some() {
                        self.i.ext_sym.insert(id);
                    }
                    self.i.sym_owner.push((id, o));
                    if cs {
                        let cls = ext.map(|c| self.t(c));
                        let space = ext.and_then(|_| f.generics.cs_space(s.span.start_byte));
                        self.meth(s, id, cls.unwrap_or(o), ext.is_some(), space);
                    }
                    self.i.method.push((o, name, ret, id));
                    // Java, C#: `T self()` of `Base<T extends Base<T>>` returns the bound, and what
                    // the receiver's type binds `T` to.
                    if let Some(w) = (s.decl.written_return.as_deref()).filter(|_| self.nominal) {
                        let w = self.t(w);
                        self.i.method.push((o, name, w, id));
                    }
                    // Java, C#: a bare `run(c -> ..)` names a method (`ECbFree` reads `FnSym`).
                    if self.nominal {
                        self.i.fn_sym.push((name, id));
                        let must = |p: &&ParamDef| !p.is_variadic && !p.is_optional;
                        let hi = match s.params.last().is_some_and(|p| p.is_variadic) {
                            true => usize::MAX,
                            false => s.params.len(),
                        };
                        self.i
                            .arity
                            .insert(id, (s.params.iter().filter(must).count(), hi));
                        let sig = (s.decl.written_params.iter())
                            .map(|w| self.s.id(w))
                            .collect();
                        self.i.sig.insert(id, sig);
                        // MethTp(m, p, j, i) <- Flag(nominal), a method m's own type parameter.
                        let java = !self.is_cs();
                        for (ti, (p, bound)) in s.decl.type_params.iter().enumerate() {
                            let pid = match java {
                                true => self.t(p),
                                false => self.s.id(p),
                            };
                            if let Some(b) = bound.as_deref().filter(|_| java) {
                                let b = self.t(b.split('&').next().unwrap_or(b));
                                self.i.method_bound.push((id, pid, b));
                            }
                            self.i.meth_tp.push((name, pid, usize::MAX, ti));
                            for (j, w) in s.decl.written_params.iter().enumerate() {
                                if w == p {
                                    self.i.meth_tp.push((name, pid, j, ti));
                                }
                            }
                        }
                    }
                    if self.trait_supers {
                        // SelfStep(o, m, k) <- Flag(4), an inherent or trait-declared method.
                        if s.decl.has(MOD_SELF)
                            && (s.trait_name.is_none() || s.trait_name == s.owner_type)
                        {
                            let step = match (s.decl.has(MOD_SELF_REF), s.decl.has(MOD_SELF_MUT)) {
                                (false, _) => 0,
                                (true, false) => 1,
                                (true, true) => 2,
                            };
                            self.i.self_step.push((o, name, step));
                        }
                        if s.decl.has(MOD_BLANKET)
                            && let Some(cls) = &s.trait_name
                        {
                            let cls = self.s.id(cls);
                            self.i.blanket.insert((cls, name, o));
                        }
                        if s.decl.has(MOD_NO_BODY) {
                            self.i.no_body.insert((o, name));
                        }
                        if let Some(&(_, unbounded)) =
                            (f.generics.rust_for_all.iter()).find(|&&(x, _)| x == i)
                            && let Some(tr) = &s.trait_name
                        {
                            let tr = self.s.id(tr);
                            self.i.for_all.insert((tr, name));
                            if unbounded && s.decl.has(MOD_SELF) {
                                self.i.for_every.insert((name, tr));
                            }
                        }
                        if f.generics.rust_spec.contains(&i) {
                            self.i.spec_method.insert((o, name));
                        }
                    }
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
                    if self.nominal && s.decl.has(MOD_STATIC) {
                        self.i.static_sym.insert(id);
                    }
                    if self.nominal && (s.decl.has(MOD_PRIVATE) || cs && cs_private(f, s)) {
                        self.i.private_sym.insert(id);
                    }
                    if cs {
                        let of_iface = |t: &&TypeDef| Some(&t.name) == s.owner_type.as_ref();
                        let iface = (f.types.iter().find(of_iface))
                            .is_some_and(|t| t.kind == TypeKind::Interface);
                        if iface || s.decl.has(MOD_VIRTUAL | MOD_OVERRIDE) {
                            self.i.virtual_sym.insert(id);
                        }
                        if s.decl.has(MOD_OVERRIDE) {
                            self.i.override_sym.insert(id);
                        }
                        let result = s.decl.written_return.as_deref().unwrap_or("");
                        let ps = (s.params.iter().zip(&s.decl.written_params))
                            .map(|(p, w)| (p.mode, self.s.id(w)))
                            .collect();
                        let named = |t: &str| !cs_keyword_type(t.trim_end_matches(['?', '[', ']']));
                        let by_name = (s.decl.written_params.iter().map(String::as_str))
                            .chain([result])
                            .any(named);
                        let shape = Shape {
                            file: by_name.then_some(self.fi),
                            result: self.s.id(result),
                            ps,
                        };
                        self.i.shape.insert(id, shape);
                        if s.decl.has(MOD_PUBLIC) && !s.decl.has(MOD_REF_RESULT) {
                            self.i.public_sym.insert(id);
                        }
                    }
                }
                None if s.kind != SymbolKind::Variable => {
                    // `T` is no type: `f::<A>()` is typed by FnRetParam, not by a head `T`.
                    let tp = (s.decl.type_params.iter())
                        .position(|(n, _)| n == raw.trim())
                        .filter(|_| self.trait_supers);
                    let ret = match tp {
                        Some(i) => {
                            self.i.fn_ret_param.push((name, i));
                            self.t("")
                        }
                        None => ret,
                    };
                    self.i.fn_def.push((name, ret));
                    // CfgFn(m) <- Flag(4), FnDef(m, _), the def carries #[cfg].
                    if self.trait_supers && s.decl.has(MOD_CFG) {
                        self.i.cfg_fn.push(name);
                    }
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
                        // Java, C#: a functional interface's method takes what the lambda does
                        // (the repository's, else `java.util.function`'s by its name).
                        let t = (self.sam_param(raw, j))
                            .map(|t| crate::ir::TypeRef::from_raw(&t))
                            .or_else(|| callback_param_type(raw, j));
                        let Some(t) = t else {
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
            for (pi, p) in s.params.iter().enumerate() {
                let n = self.s.id(&p.name);
                self.i.param_name.push((id, n));
                // Go's `xs ...T` is a `[]T` in the body (only Go's rule extractors mark one).
                // Java, C#: a parameter of a type variable bounded by `A & B` has both types' members.
                let bound = (s.decl.written_params.get(pi))
                    .and_then(|w| s.decl.type_params.iter().find(|(tp, _)| tp == w))
                    .and_then(|(_, bd)| bd.as_deref())
                    .filter(|bd| self.nominal && bd.contains('&'));
                if let Some(bd) = bound {
                    for part in bd.split('&') {
                        let t = self.t(part.trim());
                        self.i.param.push((id, n, t));
                    }
                } else if let Some(t) = &p.type_ref {
                    let t = match p.is_variadic {
                        // Java's `T... xs` is a `T[]` in the body.
                        true if self.nominal && !self.is_cs() => {
                            self.t_owned(format!("{}[]", t.raw.trim_end_matches('.').trim_end()))
                        }
                        // C# writes the collection's own type: `params T[] xs`.
                        true if self.nominal => self.t(&t.raw),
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
                self.only_new(f, l, v);
                let n = self.s.id(&l.name);
                // Java, C#: a pattern variable's scope may start at its first use (`x instanceof T p
                // && p.m()`): the scope's first byte is in it (`Vis` reads `d < at`).
                let from = match self.nominal && l.scope_span.start_byte > l.decl_byte {
                    true => l.scope_span.start_byte - 1,
                    false => l.decl_byte.max(l.scope_span.start_byte),
                };
                self.i.local.push((id, n, from, l.scope_span.end_byte, v));
            }
            // Java, C#: a method of a local or anonymous class reads the parameters and locals of
            // the methods around it.
            // Param(s, n, t) <- Flag(nominal), SymIn(s, o), Param(o, n, t), !ParamName(s, n).
            // Local(s, n, d, hi, v) <- Flag(nominal), SymIn(s, o), Local(o, n, d, hi, v), !ParamName(s, n).
            let nominal = self.nominal;
            let around = |o: &&SymbolDef| {
                nominal
                    && !std::ptr::eq(*o, s)
                    && o.span.start_byte <= s.span.start_byte
                    && s.span.end_byte <= o.span.end_byte
            };
            let outer: Vec<&'a SymbolDef> = f.symbols.iter().filter(around).collect();
            // The class's own field hides them (JLS 6.4.1), as its method's parameter does.
            let fields: Vec<&str> = (f.types.iter())
                .filter(|t| {
                    Some(&t.name) == s.owner_type.as_ref()
                        && t.span.start_byte <= s.span.start_byte
                        && s.span.end_byte <= t.span.end_byte
                })
                .flat_map(|t| t.fields.iter().map(|fd| fd.name.as_str()))
                .collect();
            for o in outer {
                let own = |n: &str| s.params.iter().any(|p| p.name == n) || fields.contains(&n);
                for p in o.params.iter().filter(|p| !own(&p.name)) {
                    let n = self.s.id(&p.name);
                    self.i.param_name.push((id, n));
                    if let Some(t) = &p.type_ref {
                        self.at = o.span.start_byte;
                        let t = self.t(&t.raw);
                        self.i.param.push((id, n, t));
                    }
                }
                let seen = |l: &&crate::ir::LocalBinding| l.name != RETURN_LOCAL && !own(&l.name);
                for l in o.locals.iter().filter(seen) {
                    let v = self.source(&l.source, id, l.decl_byte);
                    self.only_new(f, l, v);
                    let n = self.s.id(&l.name);
                    let from = l.decl_byte.max(l.scope_span.start_byte);
                    self.i.local.push((id, n, from, l.scope_span.end_byte, v));
                }
            }
        }
        self.tparams.clear();
    }
}

/// Java (JLS 9.8): each interface's single abstract method, by the interface's name.
pub(super) fn lambda_types<'a>(
    files: &'a [(&'a FileFacts, &'a str)],
) -> HashMap<&'a str, &'a SymbolDef> {
    let mut sams: HashMap<&str, Option<&SymbolDef>> = HashMap::new();
    for (f, _) in files {
        let iface =
            |o: &str| (f.types.iter()).any(|t| t.name == o && t.kind == TypeKind::Interface);
        let abstract_m = |s: &&SymbolDef| {
            s.kind == SymbolKind::Method
                && s.decl.has(MOD_NO_BODY)
                && !s.decl.has(MOD_DEFAULT)
                && !s.decl.has(MOD_STATIC)
                && !s.decl.has(MOD_PRIVATE)
        };
        for s in f.symbols.iter().filter(abstract_m) {
            if let Some(o) = s.owner_type.as_deref().filter(|o| iface(o)) {
                // A second abstract method: no functional interface.
                let slot = sams.entry(o).or_insert(Some(s));
                if slot.is_some_and(|x| !std::ptr::eq(x, s)) {
                    *slot = None;
                }
            }
        }
    }
    sams.into_iter()
        .filter_map(|(k, v)| Some((k, v?)))
        .collect()
}

/// C#: what a method that implements the same interface's repeats, types as written: a type that
/// is no keyword is known to be the same one only in the same file.
pub(super) struct Shape {
    file: Option<usize>,
    pub(super) result: Id,
    ps: Vec<(&'static str, Id)>,
}

impl Shape {
    /// Whether the parameters are surely those of `o`.
    pub(super) fn same_params(&self, o: &Shape) -> bool {
        self.file == o.file && self.ps == o.ps
    }
}

pub(super) struct Consts {
    pub(super) o: Id,
    /// The queried owner's names: `o` and its pinned forms (rules-only mode).
    pub(super) os: Vec<Id>,
    /// `Owner@_any`: the owner's name where a file does not say which twin it means.
    pub(super) any: Option<Id>,
    /// `Undecided(a, v)`: `Name@_any` may be any twin `Name@home`.
    pub(super) undecided: Vec<(Id, Id)>,
    pub(super) m: Id,
    pub(super) empty: Id,
    pub(super) passthrough: HashSet<Id>,
    /// Java, C#: the queried name is a collection's own method (`size`, `add`): no element's;
    /// the query names its parameter types.
    pub(super) own_coll: HashSet<Id>,
    /// The answer is each call's receiver type, no hit of the query.
    pub(super) types: bool,
    pub(super) signed: bool,
    pub(super) explicit_too: bool,
    /// Java, C#: the type names pinned outside the repository (`T@_lib`).
    pub(super) lib_heads: HashSet<Id>,
    pub(super) elem_methods: HashSet<Id>,
    /// C++: `begin()`, `constFind()`: gives an iterator, typed as its element.
    pub(super) iter_methods: HashSet<Id>,
    /// C++: `a[i]`, and an iterator's `value()`.
    pub(super) index_methods: Vec<Id>,
    /// `operator[]`, `INDEX_POINTER` and `COLLECT_ELEMS`.
    pub(super) index: Id,
    pub(super) index_pointer: Id,
    pub(super) collect_elems: Id,
    /// C++: the names `create`, `second` and `operator->`.
    pub(super) create: Id,
    pub(super) second: Id,
    pub(super) arrow: Id,
    /// Rust: the queried method is one the std collections have themselves.
    pub(super) coll_own: bool,
    /// Rust: the queried method is `clone`, which `Rc` and `Arc` have themselves.
    pub(super) own_clone: bool,
    pub(super) implicit_this: bool,
    pub(super) structural: bool,
    pub(super) extensions: bool,
    pub(super) trait_supers: bool,
    /// C++ in the rules-only mode (see [`Flags`]).
    pub(super) cxx: bool,
    /// The rules decide every call of the name (pins, reasons, unique receiver types).
    pub(super) only: bool,
    /// Calls written through a path (`util::save(`).
    pub(super) path_calls: HashSet<Id>,
    /// Calls written after `::` (`util::save(`, `::save(`, `Repo::save(`).
    pub(super) qual_calls: HashSet<Id>,
    /// C++: calls written after `.`, on the value itself (`p.reset(`), not on what it points
    /// to (`p->reset(`).
    pub(super) dot_calls: HashSet<Id>,
    /// A bare name's query (rules-only): the names of its definitions' owners, and whether one
    /// definition is a free function.
    pub(super) bare: Option<(HashSet<Id>, bool)>,
    /// Built-in receiver types (`str`, `String`) the repository declares no type of, so no
    /// repository method is called on them.
    pub(super) builtin: HashSet<Id>,
    /// `HomeMod(fi, n)`: in file `fi`, the name `n` names the home's module.
    pub(super) home_mods: HashSet<(Id, Id)>,
    /// `RepoModule(fi, n)`: in file `fi`, the name `n` names a module of the repository.
    pub(super) repo_mods: HashSet<(Id, Id)>,
    /// The query named the free function's file; `Elsewhere(fi)`: files calling their own.
    pub(super) home: bool,
    pub(super) elsewhere: HashSet<Id>,
    /// Go in the rules-only mode; the owner's name pinned outside (`Reader@_lib`); the
    /// package directory of the query's named file.
    pub(super) go: bool,
    pub(super) lib_o: Option<Id>,
    pub(super) fn_dirs: Vec<Id>,
    /// Dart in the rules-only mode (`fn_dirs` holds the function's libraries); `LexOpen(c)`.
    pub(super) dart: bool,
    /// Java and C# in the rules-only mode (see [`super::Flags`]).
    pub(super) nominal: bool,
    /// C# in the rules-only mode.
    pub(super) csharp: bool,
    pub(super) lex_open: HashSet<Id>,
    /// Dart: a collection's element getters; the map methods whose closure takes a key and a
    /// value.
    pub(super) elem_fields: HashSet<Id>,
    pub(super) pair_methods: HashSet<Id>,
    /// C#: the queried method is one of `object`'s virtual ones; the queried extension methods.
    pub(super) object_virtual: bool,
    pub(super) queried: HashSet<Id>,
}

/// The string functions as relations over every interned string, closed under themselves
/// (`elem(elem(t))`, `head(targ(t, i))`).
pub(super) struct Funcs {
    pub(super) head: Relation<(Id, Id)>,
    pub(super) head_pair: ByPair<()>,
    pub(super) targ: Relation<((Id, usize), Id)>,
    /// Rust: `Tuple(t, i, ti)`: element `i` (as the field name `"i"`) of tuple type `t` is `ti`;
    /// field `0` of a wrapper `W<ti>`, for a `W` nothing declares.
    pub(super) tuple: Relation<((Id, Id), Id)>,
    pub(super) elem: Relation<(Id, Id)>,
    pub(super) held: Relation<(Id, Id)>,
    pub(super) key: Relation<(Id, Id)>,
    /// Go: `ret(t)`, what a call of a value of function type `t` gives.
    pub(super) ret: Relation<(Id, Id)>,
    pub(super) self_head: Relation<(Id, ())>,
    /// Rust: `Assoc(t, n, x)`: type `t` has the argument `n = x` (`Make<Output = Order>`).
    pub(super) assoc: Relation<((Id, Id), Id)>,
    /// Rust: `SelfProj(t, n)`: `t` is `Self::n` or `<Self as ..>::n`.
    pub(super) self_proj: Relation<(Id, Id)>,
    pub(super) type_name: HashSet<Id>,
    /// C++: a smart pointer's or optional's own name (`unique_ptr<T>` gives `unique_ptr`),
    /// which `head` sees through to `T`.
    pub(super) wrapper: Relation<(Id, Id)>,
    /// `Array(t, el)`: the type text `t` is `el[]`.
    pub(super) array: Relation<(Id, Id)>,
    /// `Wrapped(t, x)`: the type text `t` is a wrapper of `x` (`Optional<x>`), which `head`
    /// sees through.
    pub(super) wrapped: Relation<(Id, Id)>,
}

impl Funcs {
    pub(super) fn new(s: &mut Strings, cxx: bool, rust: bool) -> Self {
        let (mut head_v, mut targ_v, mut elem_v, mut held_v, mut type_name) = (
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            HashSet::new(),
        );
        let (mut wrapper_v, mut key_v, mut ret_v) = (Vec::new(), Vec::new(), Vec::new());
        let mut tuple_v = Vec::new();
        let mut array_v = Vec::new();
        let mut wrapped_v = Vec::new();
        let (mut assoc_v, mut self_proj_v) = (Vec::new(), Vec::new());
        let mut i = 0;
        while let Some(t) = s.strs.get(i).cloned() {
            let id = i as Id;
            let bare = t.trim_start_matches('&');
            let w = Some(base_name(bare.strip_prefix("mut ").unwrap_or(bare)))
                .filter(|w| match cxx {
                    true => CXX_WRAPPERS.contains(w),
                    false => matches!(*w, "Rc" | "Arc"),
                })
                .map(str::to_string);
            if !cxx && t.trim_start_matches('&').trim_start().starts_with('(') {
                // shortcut: tuples of up to 16 elements; upgrade on a real miss.
                for j in 0..16 {
                    if let Some(e) = tuple_elem(&t, j) {
                        let (f, e) = (j.to_string(), e.to_string());
                        tuple_v.push(((id, s.cow(Cow::Owned(f))), s.cow(Cow::Owned(e))));
                    }
                }
            }
            if rust && let Some(x) = wrapper_arg(&t) {
                let x = x.to_string();
                tuple_v.push(((id, s.id("0")), s.cow(Cow::Owned(x))));
            }
            if let Some(el) = t.trim_end().strip_suffix("[]") {
                array_v.push((id, s.cow(Cow::Owned(el.trim_end().to_string()))));
            }
            if !cxx
                && super::types::WRAPPERS.contains(&base_name(&t))
                && let Some(x) = targ_raw(&t, 0)
            {
                wrapped_v.push((id, s.cow(Cow::Owned(x.to_string()))));
            }
            if !cxx && let Some(n) = self_proj(&t) {
                self_proj_v.push((id, s.cow(Cow::Owned(n.to_string()))));
            }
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
            // Rust: `char::from(b)`.
            if h.starts_with(|c: char| c.is_ascii_uppercase())
                || rust && RUST_PRIMITIVES.contains(&&*h)
            {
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
                if let Some((n, x)) = assoc_arg(&a).filter(|_| !cxx) {
                    let (n, x) = (n.to_string(), x.to_string());
                    assoc_v.push(((id, s.cow(Cow::Owned(n))), s.cow(Cow::Owned(x))));
                }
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
            assoc: Relation::from_vec(assoc_v),
            self_proj: Relation::from_vec(self_proj_v),
            targ: Relation::from_vec(targ_v),
            tuple: Relation::from_vec(tuple_v),
            elem: Relation::from_vec(elem_v),
            held: Relation::from_vec(held_v),
            key: Relation::from_vec(key_v),
            ret: Relation::from_vec(ret_v),
            type_name,
            wrapper: Relation::from_vec(wrapper_v),
            array: Relation::from_vec(array_v),
            wrapped: Relation::from_vec(wrapped_v),
        }
    }
}

pub(super) fn set<T: Ord + Copy>(r: &Relation<T>, x: T) -> bool {
    r.binary_search(&x).is_ok()
}

/// The values of key `k` in a relation sorted by key.
pub(super) fn get<K: Ord + Copy, V: Ord + Copy>(
    r: &Relation<(K, V)>,
    k: K,
) -> impl Iterator<Item = V> + '_ {
    let from = r.partition_point(|(x, _)| *x < k);
    r.get(from..)
        .unwrap_or(&[])
        .iter()
        .take_while(move |(x, _)| *x == k)
        .map(|&(_, v)| v)
}
