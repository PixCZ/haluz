//! C#: `ExprType` where a rule's head is a type text no file writes (`List<T>` of a
//! `Repo<Order>` is `List<Order>`). The fixpoint in `solve` only joins texts it is given. A C#
//! expression's type depends on its parts alone (no local is typed by its own use), so the
//! program is stratified by expression: each is typed once, after its parts, and a rule may ask
//! what is not known of them (`!Method`, "every other bound converts to it").

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use datafrog::Relation;

use super::By;
use super::facts::{ArgV, Consts, Id, Input, Meth, Site, Strings, get};
use super::types::WRAPPERS;
use crate::ir::{cs_delegate_sig, split_top_level};
use crate::resolve::args::{
    CS_SIMPLE, cs_bounds, cs_name, cs_table_entry, cs_widens, mentions_word,
};
use crate::resolve::infer::{apply_subst, cs_tuple_elems};
use crate::resolve::tables;

/// What an expression node is, from the `E*` relations.
#[derive(Clone, Copy, Default)]
enum Node {
    #[default]
    None,
    Ty(Id),
    This,
    Super,
    Name(Id),
    Field(Id, Id),
    /// The receiver (none: a bare call) and the method.
    Call(Option<Id>, Id),
    Elem(Id),
    /// Parameter `.3` of the lambda (`usize::MAX`: the `out var`) that is argument `.2` of a call.
    Cb(Option<Id>, Id, usize, usize),
    /// Parameter `.1` of a lambda converted to the delegate type `.0`.
    FnParam(Id, usize),
}

/// The scope `solve` has worked out: a name's local (`Bound`), whether a parameter or a field
/// hides a type of its name, the types a symbol's name has as a parameter.
pub(super) struct Scope<'x> {
    pub(super) bound: &'x Relation<(Id, Id)>,
    pub(super) has_local: &'x dyn Fn(Id) -> bool,
    pub(super) params: &'x dyn Fn(Id, Id) -> Option<Vec<Id>>,
    pub(super) type_name: &'x dyn Fn(Id, Id) -> Option<Id>,
}

type Subst = Vec<(String, String)>;

/// The type of an expression that does not compile.
const ERROR: &str = "error@_lib";

pub(super) struct Terms<'x, 'a> {
    s: &'x mut Strings<'a>,
    inp: &'x Input,
    scope: Scope<'x>,
    nodes: Vec<Node>,
    at: HashMap<Id, Id>,
    owner: HashMap<Id, Id>,
    alts: HashMap<Id, Vec<Id>>,
    declared: HashSet<Id>,
    traits: HashSet<Id>,
    params: HashMap<Id, Vec<Id>>,
    outers: HashMap<Id, Vec<Id>>,
    supers: HashMap<Id, Vec<Id>>,
    super_args: HashMap<(Id, Id), Vec<(usize, Id)>>,
    fields: HashMap<(Id, Id), Vec<Id>>,
    meths: HashMap<(Id, Id), Vec<&'x Meth>>,
    exts: HashMap<Id, Vec<&'x Meth>>,
    done: HashMap<Id, Vec<Id>>,
    open: HashSet<Id>,
    /// `a ?? b` with an operand of unknown type, and what is assigned it.
    pub(super) unsure: HashSet<Id>,
    /// A lambda's parameter that holds what the receiver of a library's method holds.
    pub(super) elements: HashSet<Id>,
    /// Values typed by the type argument of a call no file declares: a guess, which may find a
    /// method but never rules one out.
    guessed: HashSet<Id>,
    /// The names that are a type's, not a value's.
    type_refs: HashSet<Id>,
    walks: HashMap<String, Vec<String>>,
}

/// How many expressions may be being typed at once.
const MAX_OPEN: usize = 256;

/// The name of a pinned head (`Order@shop` is `Order`).
fn plain(h: &str) -> &str {
    h.split('@').next().unwrap_or(h)
}

/// `Gen<C2>.Nested`: the generic type a nested one is written in, and the nested one.
fn split_outer(t: &str) -> (Option<&str>, &str) {
    let (mut depth, mut cut) = (0i32, None);
    let b = t.as_bytes();
    for (i, &c) in b.iter().enumerate() {
        depth +=
            i32::from(matches!(c, b'<' | b'(' | b'[')) - i32::from(matches!(c, b'>' | b')' | b']'));
        if depth == 0 && c == b'>' && b.get(i + 1) == Some(&b'.') {
            cut = Some(i + 1);
        }
    }
    match cut {
        Some(i) => (t.get(..i), t.get(i + 1..).unwrap_or("")),
        None => (None, t),
    }
}

fn trim(t: &str) -> &str {
    t.trim().trim_end_matches('?').trim_end()
}

/// `t` with its names as written, without their homes.
fn unpinned(t: &str) -> String {
    let mut out = String::with_capacity(t.len());
    let mut home = false;
    for c in t.chars() {
        home = match c {
            '@' => true,
            '<' | '>' | ',' | '[' | ']' | '(' | ')' | '?' | ' ' => false,
            _ => home,
        };
        if !home {
            out.push(c);
        }
    }
    out
}

/// `t` with one spelling of a list of type arguments: texts are compared.
fn tight(t: &str) -> String {
    t.replace(", ", ",")
}

/// The type's name with its home; `[]` for an array, `()` for a tuple.
fn head(t: &str) -> &str {
    let t = trim(t);
    if t.ends_with(']') {
        return "[]";
    }
    if t.starts_with('(') {
        return "()";
    }
    let n = split_outer(t).1;
    n.split('<').next().unwrap_or(n).trim()
}

/// The type arguments of the last name of `t`; an array's is its element.
fn args(t: &str) -> Vec<&str> {
    let t = trim(t);
    if let Some(el) = array_elem(t) {
        return vec![el];
    }
    let n = split_outer(t).1;
    match (n.find('<'), n.rfind('>')) {
        (Some(a), Some(b)) if a < b => (split_top_level(&n[a + 1..b], ',').into_iter())
            .map(str::trim)
            .collect(),
        _ => Vec::new(),
    }
}

/// `C1[]`, `C1[,]`: `C1`. Of `C1[][]` it is `C1[]`; mixed ranks (`C1[][,]`) read the last one off.
fn array_elem(t: &str) -> Option<&str> {
    let t = trim(t);
    let open = t.strip_suffix(']')?.trim_end_matches([',', ' ']);
    open.strip_suffix('[').map(str::trim_end)
}

fn dictionary(t: &str) -> Option<(&str, &str)> {
    let h = plain(head(t));
    match args(t)[..] {
        [k, v] if h.contains("Dictionary") || h == "SortedList" => Some((k, v)),
        _ => None,
    }
}

impl<'x, 'a> Terms<'x, 'a> {
    pub(super) fn new(s: &'x mut Strings<'a>, inp: &'x Input, scope: Scope<'x>) -> Self {
        let mut nodes = vec![Node::None; inp.e_file.len()];
        let mut put = |e: Id, n: Node| {
            if let Some(slot) = nodes.get_mut(e as usize) {
                *slot = n;
            }
        };
        inp.e_name.iter().for_each(|&(e, n)| put(e, Node::Name(n)));
        inp.e_self.iter().for_each(|&e| put(e, Node::This));
        inp.e_super.iter().for_each(|&e| put(e, Node::Super));
        inp.e_ty.iter().for_each(|&(e, t)| put(e, Node::Ty(t)));
        inp.e_field
            .iter()
            .for_each(|&(e, b, f)| put(e, Node::Field(b, f)));
        inp.e_call
            .iter()
            .for_each(|&(e, b, m)| put(e, Node::Call(Some(b), m)));
        inp.e_call_free
            .iter()
            .for_each(|&(e, m)| put(e, Node::Call(None, m)));
        inp.e_elem.iter().for_each(|&(e, b)| put(e, Node::Elem(b)));
        (inp.e_cb.iter()).for_each(|&(e, b, m, i, j)| put(e, Node::Cb(Some(b), m, i, j)));
        (inp.e_cb_free.iter()).for_each(|&(e, m, i, j)| put(e, Node::Cb(None, m, i, j)));
        inp.e_fn_param
            .iter()
            .for_each(|&(e, t, j)| put(e, Node::FnParam(t, j)));
        fn group<K: std::hash::Hash + Eq, V: PartialEq>(
            it: impl Iterator<Item = (K, V)>,
        ) -> HashMap<K, Vec<V>> {
            let mut m: HashMap<K, Vec<V>> = HashMap::new();
            for (k, v) in it {
                let l = m.entry(k).or_default();
                if !l.contains(&v) {
                    l.push(v);
                }
            }
            m
        }
        let mut params: HashMap<Id, Vec<Id>> = HashMap::new();
        for &(t, i, p) in &inp.type_param {
            let l = params.entry(t).or_default();
            if l.len() == i {
                l.push(p);
            }
        }
        let depth = |o: Id| inp.type_outer.iter().filter(|x| x.0 == o).count();
        let mut outers = group(inp.type_outer.iter().copied());
        for l in outers.values_mut() {
            l.sort_by_key(|&o| std::cmp::Reverse(depth(o)));
        }
        let mut exts: HashMap<Id, Vec<&Meth>> = HashMap::new();
        let mut meths: HashMap<(Id, Id), Vec<&Meth>> = HashMap::new();
        for m in &inp.meths {
            if m.ext {
                exts.entry(m.name).or_default().push(m);
            }
            meths.entry((m.owner, m.name)).or_default().push(m);
        }
        Terms {
            nodes,
            at: inp.e_at.iter().map(|&(e, s, _)| (e, s)).collect(),
            owner: inp.sym_owner.iter().copied().collect(),
            alts: group(inp.e_alt.iter().copied()),
            declared: inp.type_decl.iter().copied().collect(),
            traits: inp.trait_def.iter().copied().collect(),
            params,
            outers,
            supers: group(inp.implements.iter().copied()),
            super_args: group(inp.super_arg.iter().map(|&(t, s, i, a)| ((t, s), (i, a)))),
            fields: group(inp.field.iter().map(|&(t, f, ft)| ((t, f), ft))),
            meths,
            exts,
            done: HashMap::new(),
            open: HashSet::new(),
            unsure: HashSet::new(),
            elements: HashSet::new(),
            guessed: HashSet::new(),
            type_refs: HashSet::new(),
            walks: HashMap::new(),
            s,
            inp,
            scope,
        }
    }

    fn text(&self, i: Id) -> &str {
        self.s.strs.get(i as usize).map_or("", |t| t.as_ref())
    }

    fn id(&mut self, t: String) -> Id {
        self.s.cow(Cow::Owned(t))
    }

    /// The type named `h`, if a loaded file declares it.
    fn decl(&self, h: &str) -> Option<Id> {
        (self.s.ids.get(h).copied()).filter(|i| self.declared.contains(i))
    }

    fn is_struct(&self, t: &str) -> bool {
        CS_SIMPLE.contains(&cs_name(trim(t))) && trim(t) != "string"
            || (self.decl(head(t))).is_some_and(|d| self.inp.structs.contains(&d))
    }

    fn same_head(&self, a: &str, b: &str) -> bool {
        a == b || (plain(a) == plain(b) && self.decl(a).is_none() && self.decl(b).is_none())
    }

    /// `t` without `?` and the wrappers an `await` or a table of the library sees through.
    fn norm(&self, t: &str) -> String {
        let mut t = trim(t);
        while WRAPPERS.contains(&plain(head(t))) && self.decl(head(t)).is_none() {
            match args(t)[..] {
                [x] => t = trim(x),
                _ => break,
            }
        }
        t.to_string()
    }

    /// The `T` of a `Task<T>`: an expression does not say it is awaited (`(await F()).M()`).
    fn awaited<'t>(&self, t: &'t str) -> Option<&'t str> {
        let of = matches!(plain(head(t)), "Task" | "ValueTask") && self.decl(head(t)).is_none();
        match args(t)[..] {
            [x] if of => Some(x),
            _ => None,
        }
    }

    /// The arguments the type `t` gives the type parameters of its declaration and, written
    /// `Gen<C2>.Nested`, of the types around it. An open type (`this` in `Gen<T>`) gives none.
    fn subst_of(&self, t: &str) -> Subst {
        let mut out = Vec::new();
        let mut cur = Some(trim(t));
        while let Some(t) = cur {
            let ps = self.decl(head(t)).and_then(|d| self.params.get(&d));
            for (p, a) in ps.into_iter().flatten().zip(args(t)) {
                out.push((self.text(*p).to_string(), a.to_string()));
            }
            cur = split_outer(t).0;
        }
        out
    }

    /// The type parameters a member of the type `d` may name.
    fn class_params(&self, d: Id) -> Vec<String> {
        (std::iter::once(&d).chain(self.outers.get(&d).into_iter().flatten()))
            .flat_map(|o| self.params.get(o).into_iter().flatten())
            .map(|&p| self.text(p).to_string())
            .collect()
    }

    /// The type and, breadth first, its bases, their arguments read through its own (§12.6.3.10).
    fn walk(&mut self, t: &str) -> Vec<String> {
        if let Some(w) = self.walks.get(t) {
            return w.clone();
        }
        let mut seen = vec![t.to_string()];
        let mut i = 0;
        while i < seen.len() && i < 24 {
            let cur = seen[i].clone();
            i += 1;
            for b in self.bases(&cur) {
                // (`class K<P> : L<K<K<P>>>` grows with each step.)
                if b.len() < 512 && !seen.contains(&b) {
                    seen.push(b);
                }
            }
        }
        self.walks.insert(t.to_string(), seen.clone());
        seen
    }

    fn bases(&self, t: &str) -> Vec<String> {
        let h = head(t);
        if let Some(d) = self.decl(h) {
            let subst = self.subst_of(t);
            return (self.supers.get(&d).into_iter().flatten())
                .map(|&b| {
                    let mut given = self.super_args.get(&(d, b)).cloned().unwrap_or_default();
                    given.sort_unstable();
                    let given: Vec<String> = (given.iter())
                        .map(|&(_, a)| apply_subst(self.text(a), &subst))
                        .collect();
                    match given.is_empty() {
                        true => self.text(b).to_string(),
                        false => format!("{}<{}>", self.text(b), given.join(",")),
                    }
                })
                .collect();
        }
        let Some((_, ps, bases, _)) = cs_table_entry(plain(h)) else {
            return Vec::new();
        };
        let subst: Subst = (ps.iter().map(|p| p.to_string()))
            .zip(args(t).into_iter().map(str::to_string))
            .collect();
        bases.iter().map(|b| apply_subst(b, &subst)).collect()
    }

    /// `t` seen as the type `base`: its one instantiation of it.
    fn view(&mut self, t: &str, base: &str) -> Option<String> {
        let w = self.walk(t);
        let mut of = w.into_iter().filter(|x| self.same_head(head(x), base));
        let first = of.next()?;
        of.all(|x| x == first).then_some(first)
    }

    /// A member's type `raw`, written in the type `d`, for a receiver giving `subst`; `Slot`
    /// written in the generic `Depot<T>` is `Depot<T>.Slot` (§15.3.9.7). `None`: it names a type
    /// parameter with no argument here; a receiver open in all of them (`this` in `Gen<T>`)
    /// keeps the name inside a type (`IEnumerable<IRepo<T>>`), as a local declared there does.
    fn member_type(&self, raw: &str, d: Id, subst: &Subst) -> Option<String> {
        let ps = self.class_params(d);
        let mut raw = raw.to_string();
        if !raw.contains(['<', '(', '['])
            && let Some(n) = self.decl(head(&raw))
            && let Some(&g) = (std::iter::once(&d))
                .chain(self.outers.get(&d).into_iter().flatten())
                .find(|g| {
                    self.outers.get(&n).is_some_and(|o| o.contains(g))
                        && self.params.get(g).is_some_and(|p| !p.is_empty())
                })
        {
            let ps: Vec<&str> = self.params[&g].iter().map(|&p| self.text(p)).collect();
            // Open (`this` in `Depot<T>`): the nested type as it is written.
            if ps.iter().all(|p| subst.iter().any(|(s, _)| s == p)) {
                raw = format!("{}<{}>.{raw}", self.text(g), ps.join(","));
            }
        }
        let open =
            |p: &String| mentions_word(&raw, &[p.as_str()]) && !subst.iter().any(|(s, _)| s == p);
        // The home a name is pinned to may hold a word that is a parameter's: texts are bounded.
        let inside = subst.is_empty() && raw.contains('<');
        (inside || !ps.iter().any(open))
            .then(|| tight(&apply_subst(&raw, subst)))
            .filter(|t| t.len() < 512)
    }

    /// Member `f` of a value of type `t` (§8.3.11 for a tuple's elements), its or a base's.
    // FieldOf(t, f, x) <- Walk(t, v), let d = head(v), Field(d, f, ft), let x = subst(ft, args(v)).
    fn member(&mut self, t: &str, f: &str) -> Option<String> {
        if let Some(elems) = cs_tuple_elems(t) {
            let nth = f.strip_prefix("Item").and_then(|n| n.parse::<usize>().ok());
            return (elems.iter().enumerate())
                .find(|(i, (_, n))| *n == Some(f) || nth == Some(i + 1))
                .map(|(_, (ty, _))| ty.to_string())
                .filter(|ty| ty != "var");
        }
        let inner = self.norm(t);
        // §8.3.12: `s.Value` of an `S?` is the struct, whatever `S` declares.
        if f == "Value" && t.trim().ends_with('?') && self.is_struct(t) {
            return Some(inner);
        }
        if let Some(&fid) = self.s.ids.get(f) {
            for v in self.walk(&inner) {
                if let Some(d) = self.decl(head(&v))
                    && let Some(&ft) = self.fields.get(&(d, fid)).and_then(|l| l.first())
                {
                    let subst = self.subst_of(&v);
                    return self.member_type(self.text(ft), d, &subst);
                }
            }
        }
        let h = plain(head(&inner));
        let list = |x: &str| Some(format!("IEnumerable<{x}>"));
        match (f, dictionary(&inner), &args(&inner)[..]) {
            ("Keys", Some((k, _)), _) => list(k),
            ("Values", Some((_, v)), _) => list(v),
            ("Key", _, [k, _]) if matches!(h, "KeyValuePair" | "IGrouping") => Some(k.to_string()),
            ("Value", _, [_, v]) if h == "KeyValuePair" => Some(v.to_string()),
            // `Tuple<A, B>.Item1`.
            (_, _, given) if matches!(h, "Tuple" | "ValueTuple") => {
                let n = f.strip_prefix("Item")?.parse::<usize>().ok()?;
                given.get(n.checked_sub(1)?).map(|t| t.to_string())
            }
            // Moq `mock.Object`.
            ("Object", _, [x]) if h == "Mock" => Some(x.to_string()),
            // `Nullable<S>.Value`, `Task<T>.Result`, `Lazy<T>.Value`.
            ("Value" | "Result", ..) if inner != t.trim() => Some(inner),
            _ => None,
        }
    }

    /// The methods `m` of the first type of `starts`, walked to its bases, that has one taking
    /// `argc` arguments and as many type arguments as the call writes, each with its type's
    /// arguments.
    // Cand(e, s, v) <- Walk(t, v), let d = head(v), Meth(d, m, s), Takes(s, argc),
    //     !(Walk(t, v2), v2 before v, Meth(head(v2), m, _)).
    fn candidates(
        &mut self,
        starts: &[String],
        m: Id,
        argc: Option<usize>,
        targs: usize,
    ) -> Vec<(&'x Meth, Subst)> {
        for t in starts {
            for v in self.walk(t) {
                let Some(d) = self.decl(head(&v)) else {
                    continue;
                };
                let of: Vec<&'x Meth> = (self.meths.get(&(d, m)).into_iter().flatten())
                    .filter(|x| {
                        !x.ext && self.takes(x, argc) && (targs == 0 || x.tparams.len() == targs)
                    })
                    .copied()
                    .collect();
                if !of.is_empty() {
                    let subst = self.subst_of(&v);
                    return of.into_iter().map(|x| (x, subst.clone())).collect();
                }
            }
        }
        Vec::new()
    }

    fn takes(&self, x: &Meth, argc: Option<usize>) -> bool {
        match (self.inp.arity.get(&x.sym), argc) {
            (Some(&(lo, hi)), Some(n)) => lo <= n && n <= hi,
            _ => true,
        }
    }

    /// §12.8.10.3: the extension methods `m` whose first parameter takes a `t`.
    fn extensions(&mut self, t: &str, m: Id, argc: usize, targs: usize) -> Vec<(&'x Meth, Subst)> {
        let all: Vec<&'x Meth> = self.exts.get(&m).cloned().unwrap_or_default();
        if all.is_empty() {
            return Vec::new();
        }
        let walk = self.walk(t);
        (all.into_iter())
            .filter(|x| self.takes(x, Some(argc + 1)))
            .filter(|x| targs == 0 || x.tparams.len() == targs)
            .filter(|x| self.ext_takes(x, &walk))
            .map(|x| (x, Vec::new()))
            .collect()
    }

    /// Whether the first parameter of the extension method `x` takes a value whose type and
    /// bases are `walk`.
    fn ext_takes(&self, x: &Meth, walk: &[String]) -> bool {
        let Some(&p0) = x.params.first() else {
            return false;
        };
        let p0 = trim(self.text(p0));
        let tps: Vec<&str> = x.tparams.iter().map(|&p| self.text(p)).collect();
        if let Some(&q) = x.tparams.iter().find(|&&q| self.text(q) == p0) {
            // §15.2.5: the receiver's type satisfies the parameter's constraints.
            let bounds = self.inp.bounds.get(&(x.sym, q));
            let whole = walk.iter().all(|w| self.known(w));
            return (bounds.into_iter().flatten()).all(|&b| {
                let b = head(self.text(b));
                !whole || self.decl(b).is_none() || walk.iter().any(|w| self.same_head(head(w), b))
            });
        }
        if matches!(plain(p0), "object" | "Object" | "dynamic") {
            return true;
        }
        let same = |a: &str, b: &str| self.same_head(head(a), head(b));
        (walk.iter().filter(|w| same(w, p0))).any(|w| match mentions_word(p0, &tps) {
            true => cs_bounds(p0, w, &tps, false, &mut Vec::new(), &same),
            false => !p0.contains('<') || args(w) == args(p0) || args(w).is_empty(),
        })
    }

    /// Whether the bases and members of the type `t` can be told.
    fn known(&self, t: &str) -> bool {
        let h = head(t);
        CS_SIMPLE.contains(&cs_name(t))
            || matches!(plain(h), "object" | "Object" | "Mock")
            || self.decl(h).is_some()
            || cs_table_entry(plain(h)).is_some()
    }

    /// The extension methods `m` on a type from outside: a receiver from outside, `t`, may
    /// implement it.
    fn outside(&self, t: &str, m: Id, argc: usize) -> Vec<&'x Meth> {
        if self.known(t) {
            return Vec::new();
        }
        (self.exts.get(&m).into_iter().flatten())
            .filter(|s| {
                let p = s.params.first().map(|&p| self.text(p));
                self.takes(s, Some(argc + 1))
                    && p.is_some_and(|p| {
                        self.decl(head(p)).is_none()
                            && !p.contains('<')
                            && !CS_SIMPLE.contains(&cs_name(p))
                    })
            })
            .copied()
            .collect()
    }

    /// The methods a call reaches: of its receiver's type, else extension methods; how many
    /// leading parameters the receiver fills.
    fn reached(
        &mut self,
        e: Id,
        b: Option<Id>,
        m: Id,
        argc: usize,
    ) -> Vec<(&'x Meth, Subst, usize)> {
        let targs = self.inp.site(e).map_or(0, |s| s.targs.len());
        let plain_call = |v: Vec<(&'x Meth, Subst)>| -> Vec<(&'x Meth, Subst, usize)> {
            v.into_iter().map(|(x, s)| (x, s, 0)).collect()
        };
        let Some(b) = b else {
            // §12.8.4: the enclosing type, then the types around it, then `using static`.
            let mut starts = self.around(e);
            let fi = self.inp.e_file.get(e as usize).copied();
            starts.extend(
                (self.inp.static_imp.iter())
                    .filter(|x| Some(x.0) == fi)
                    .map(|&(.., t)| self.text(t).to_string()),
            );
            return plain_call(self.candidates(&starts, m, Some(argc), targs));
        };
        let mut out = Vec::new();
        for t in self.ty(b) {
            let t = self.norm(self.text(t));
            let own = self.candidates(std::slice::from_ref(&t), m, Some(argc), targs);
            if !own.is_empty() {
                out.extend(plain_call(own));
                continue;
            }
            // `Ext.Wrap(x)`: the static class's method, its receiver written as an argument.
            let of_class: Vec<&'x Meth> = (self.decl(&t))
                .and_then(|d| self.meths.get(&(d, m)))
                .map(|l| {
                    l.iter()
                        .filter(|x| x.ext && self.takes(x, Some(argc)))
                        .copied()
                        .collect()
                })
                .unwrap_or_default();
            if !of_class.is_empty() {
                out.extend(of_class.into_iter().map(|x| (x, Vec::new(), 0)));
                continue;
            }
            let mut exts = self.extensions(&t, m, argc, targs);
            if exts.is_empty() {
                exts = (self.outside(&t, m, argc).into_iter())
                    .map(|x| (x, Vec::new()))
                    .collect();
            }
            out.extend(exts.into_iter().map(|(x, s)| (x, s, 1)));
        }
        out
    }

    /// The type an expression is written in and the types around it, innermost first.
    fn around(&self, e: Id) -> Vec<String> {
        let own = (self.at.get(&e).and_then(|s| self.owner.get(s)).copied()).or_else(|| {
            // A field initializer is in no symbol.
            let c = self.inp.call_recv.iter().find(|x| x.1 == e)?.0;
            Some(self.inp.call_in.iter().find(|x| x.0 == c)?.1)
        });
        (own.iter())
            .chain(
                own.iter()
                    .flat_map(|o| self.outers.get(o).into_iter().flatten()),
            )
            .map(|&o| self.text(o).to_string())
            .collect()
    }

    /// Whether a value of type `a` converts implicitly to `b` (§10.2); `None`: not known here.
    fn converts(&mut self, a: &str, b: &str) -> Option<bool> {
        let simple = |t: &str| CS_SIMPLE.contains(&t);
        let nullable = b.trim().ends_with('?');
        // §10.2.6: no implicit conversion of a `T?` to the value type `T`.
        if a.trim().ends_with('?') && !nullable && self.is_struct(b) {
            return Some(false);
        }
        let (x, y) = (cs_name(trim(a)), cs_name(trim(b)));
        if x == y || matches!(plain(y), "object" | "dynamic") {
            return Some(true);
        }
        match (x, array_elem(x), array_elem(y)) {
            ("object", ..) => return Some(false),
            ("null", ..) => return Some(nullable || y == "string" || !simple(y)),
            // §17.6: arrays are covariant for reference elements only.
            (_, Some(p), Some(q)) => {
                return match simple(cs_name(p)) || simple(cs_name(q)) {
                    true => Some(false),
                    false => self.converts(p, q),
                };
            }
            (_, None, Some(_)) => return Some(false),
            _ => {}
        }
        if simple(x) && simple(y) {
            // A constant `int` also fits the smaller and unsigned types; its value is not read.
            let small = ["sbyte", "byte", "short", "ushort", "uint", "ulong"];
            return (x != "int" || !small.contains(&y)).then(|| cs_widens(x, y));
        }
        let (hx, hy) = (head(x), head(y));
        // shortcut: a user-defined `implicit operator` is not followed: its type is unknown.
        let op = self.s.ids.get("op_Implicit").copied();
        let custom = |h: &str| (self.decl(h).zip(op)).is_some_and(|k| self.meths.contains_key(&k));
        if custom(hx) || custom(hy) {
            return None;
        }
        if let Some(v) = self.view(x, hy) {
            // shortcut: variance of the arguments is not judged.
            return (args(&v) == args(y) || args(y).is_empty()).then_some(true);
        }
        let known =
            |s: &Self, t: &str| simple(t) || array_elem(t).is_some() || s.decl(head(t)).is_some();
        // The constant `0` is any enum; the bases of an outside type are not all known.
        let zero = x == "int" && !simple(y);
        let whole = (self.walk(x).iter())
            .all(|t| known(self, t) || cs_table_entry(plain(head(t))).is_some());
        (known(self, y) && known(self, x) && whole && !zero).then_some(false)
    }

    /// The type of the call argument `a` when it has one.
    fn arg_type(&mut self, a: &ArgV) -> Option<String> {
        let ArgV::Value(x) = a else {
            return None;
        };
        // shortcut: arguments nest (`x2 = F(x1)`, `x1 = F(x0)`, ..) this deep on the stack; past
        // it the type stays unknown.
        if self.open.len() > MAX_OPEN {
            return None;
        }
        match self.ty(*x)[..] {
            // A type's name is no value: the argument is a method group of the name.
            [t] if !self.type_refs.contains(x) => Some(self.text(t).to_string()),
            _ => None,
        }
    }

    /// The parameter that takes argument `i` of the call, `None` past the list or in a `params`
    /// array.
    fn slot(&self, x: &Meth, site: &Site, i: usize, shift: usize) -> Option<usize> {
        let j = match site.args.get(i)?.0 {
            Some(n) => x.names.iter().position(|&p| p == n)?,
            None => i + shift,
        };
        (j < x.params.len() && !(x.variadic && j + 1 == x.params.len())).then_some(j)
    }

    /// Of several methods, those no argument rules out; of these, the ones every known argument
    /// fits as its own type (§12.6.4).
    fn pick(
        &mut self,
        e: Id,
        cands: Vec<(&'x Meth, Subst, usize)>,
    ) -> Vec<(&'x Meth, Subst, usize)> {
        let inp = self.inp;
        let Some(site) = inp.site(e).filter(|_| cands.len() > 1) else {
            return cands;
        };
        let types: Vec<Option<String>> = site.args.iter().map(|a| self.arg_type(&a.1)).collect();
        // §12.6.3.1: a type parameter no parameter mentions is never inferred (`T Get<T>(int id)`).
        let mut cands = cands;
        cands.retain(|(x, ..)| {
            let used = |tp: &str| (x.params.iter()).any(|&p| mentions_word(self.text(p), &[tp]));
            !site.targs.is_empty() || x.tparams.iter().all(|&tp| used(self.text(tp)))
        });
        let mut left = Vec::new();
        for (x, subst, shift) in cands {
            let (mut fits, mut same) = (true, true);
            for (i, t) in types.iter().enumerate() {
                let Some(j) = self.slot(x, site, i, shift) else {
                    same = false;
                    continue;
                };
                let p = apply_subst(self.text(x.params[j]), &subst);
                let open = x
                    .tparams
                    .iter()
                    .any(|&tp| mentions_word(&p, &[self.text(tp)]));
                match (&site.args[i].1, t) {
                    (ArgV::Lambda { params, .. }, _) => {
                        fits &= self.delegate(&p).is_none_or(|(ps, _)| ps.len() == *params)
                            && !CS_SIMPLE.contains(&cs_name(&p));
                    }
                    (_, Some(t)) if !open => {
                        same &= trim(t) == trim(&p);
                        fits &= self.converts(t, &p) != Some(false);
                    }
                    _ => same = false,
                }
            }
            if fits {
                left.push((same, (x, subst, shift)));
            }
        }
        let sure = left.iter().any(|l| l.0);
        left.into_iter()
            .filter(|l| l.0 || !sure)
            .map(|l| l.1)
            .collect()
    }

    /// The parameter types and the result of a delegate type: `Func`/`Action` (in an
    /// `Expression<..>` too), or one a file declares.
    fn delegate(&self, t: &str) -> Option<(Vec<String>, Option<String>)> {
        let t = trim(t);
        let own = (self.s.ids.get(head(t)))
            .and_then(|h| self.inp.delegates.get(h))
            .map(|&d| self.text(d));
        let t = own.unwrap_or(t);
        // `Func@_lib<..>`: the shape is read by the plain name.
        let t = match t.split_once('<') {
            Some((h, rest)) => format!("{}<{rest}", plain(h)),
            None => plain(t).to_string(),
        };
        if plain(head(&t)) == "Expression" {
            return self.delegate(args(&t).first()?);
        }
        let (ps, r) = cs_delegate_sig(&t)?;
        Some((
            ps.iter().map(|p| p.to_string()).collect(),
            r.map(str::to_string),
        ))
    }

    /// §12.6.3: what the call fixes the type parameters of the method `x` to. `outputs`: the
    /// second phase too, in which a lambda's value and a method group's result count.
    // Bound(e, p, a, exact) <- Cand(e, s, _), MethTp(s, p), EArg(e, i, x), ExprType(x, t),
    //     let (a, exact) = bounds(param(s, i), t).
    // Fixed(e, p, a) <- Bound(e, p, a, _), !Open(e, p), (every other bound converts to a).
    fn infer(
        &mut self,
        e: Id,
        x: &Meth,
        subst: &Subst,
        recv: Option<&str>,
        shift: usize,
        outputs: bool,
    ) -> Subst {
        let inp = self.inp;
        let tps: Vec<String> = x
            .tparams
            .iter()
            .map(|&p| self.text(p).to_string())
            .collect();
        let Some(site) = inp.site(e) else {
            return Vec::new();
        };
        if site.targs.len() == tps.len() {
            let given = site.targs.iter().map(|&t| self.text(t).to_string());
            return tps.into_iter().zip(given).collect();
        }
        let tp: Vec<&str> = tps.iter().map(String::as_str).collect();
        let params: Vec<String> =
            (x.params.iter().map(|&p| apply_subst(self.text(p), subst))).collect();
        let named = |t: &str| -> Vec<&str> {
            tp.iter()
                .copied()
                .filter(|p| mentions_word(t, &[*p]))
                .collect()
        };
        let (mut bounds, mut open) = (Vec::<(&str, String, bool)>::new(), Vec::<&str>::new());
        let take = |s: &mut Self, p: &str, t: &str, bounds: &mut Vec<(_, String, bool)>| {
            let view = s
                .view(&s.norm(t), head(p))
                .filter(|_| p.contains(['<', '[']));
            let same = |a: &str, b: &str| s.same_head(head(a), head(b));
            cs_bounds(p, view.as_deref().unwrap_or(t), &tp, false, bounds, &same)
        };
        if let (1, Some(r), Some(p0)) = (shift, recv, params.first())
            && !take(self, p0, r, &mut bounds)
        {
            open.extend(named(p0));
        }
        for (i, (_, a)) in site.args.iter().enumerate() {
            let Some(p) = self.slot(x, site, i, shift).map(|j| params[j].as_str()) else {
                // §12.6.2.4: arguments of a `params` array, each an element.
                if let Some(p) = params.last().filter(|_| x.variadic) {
                    let el = array_elem(p).unwrap_or(p);
                    match self.arg_type(a) {
                        Some(t) if take(self, el, &t, &mut bounds) => {}
                        _ => open.extend(named(p)),
                    }
                }
                continue;
            };
            if let Some(t) = self.arg_type(a) {
                if t != "null" && !take(self, p, &t, &mut bounds) {
                    open.extend(named(p));
                }
                continue;
            }
            let sig = self.delegate(p);
            let ret = sig.as_ref().and_then(|(_, r)| r.clone());
            let value = match &sig {
                _ if !outputs || ret.as_deref().is_none_or(|r| named(r).is_empty()) => None,
                Some((ps, _)) => self.value_of(e, a, ps.len()),
                None => None,
            };
            let bound = value
                .zip(ret.as_deref())
                .is_some_and(|(v, r)| take(self, r, &v, &mut bounds));
            match a {
                _ if bound => {}
                ArgV::Lambda { .. } if sig.is_some() => {
                    open.extend(ret.as_deref().map(&named).unwrap_or_default());
                }
                _ => open.extend(named(p)),
            }
        }
        let mut out = Vec::new();
        for p in &tp {
            let of: Vec<(String, bool)> = (bounds.iter().filter(|b| b.0 == *p))
                .map(|b| (b.1.clone(), b.2))
                .collect();
            // §12.6.3.12: an exact bound is the type, whatever an argument not known here gives;
            // else the one every other converts to.
            if open.contains(p) && !of.iter().any(|b| b.1) {
                continue;
            }
            let fixed = match of.iter().find(|b| b.1) {
                Some(b) => Some(b.0.clone()),
                None => (of.iter())
                    .find(|c| {
                        of.iter()
                            .all(|o| o.0 == c.0 || self.converts(&o.0, &c.0) == Some(true))
                    })
                    .map(|c| c.0.clone()),
            };
            if let Some(t) = fixed
                && (of.iter()).all(|o| o.0 == t || (!o.1 && self.converts(&o.0, &t) == Some(true)))
            {
                out.push((p.to_string(), t));
            }
        }
        out
    }

    fn node(&self, e: Id) -> Node {
        self.nodes.get(e as usize).copied().unwrap_or_default()
    }

    /// The type of what the argument `a` of the call `e`, a lambda or a method group, gives when
    /// called with `argc` arguments.
    fn value_of(&mut self, e: Id, a: &ArgV, argc: usize) -> Option<String> {
        match a {
            ArgV::Lambda { body: Some(b), .. } => match self.ty(*b)[..] {
                [t] => Some(self.text(t).to_string()),
                _ => None,
            },
            // §12.6.3.15: the method a group converts to takes the delegate's parameters.
            ArgV::Value(v) => match self.node(*v) {
                Node::Name(n) => self.group_result(e, None, n, argc),
                _ => None,
            },
            ArgV::Group(r, n) => self.group_result(e, Some(*r), *n, argc),
            _ => None,
        }
    }

    /// The one result type of the methods `n` that take `argc` arguments, as a method group.
    // shortcut: a group's method with type parameters of its own is not read.
    fn group_result(&mut self, e: Id, r: Option<Id>, n: Id, argc: usize) -> Option<String> {
        let cands = match r {
            None => {
                let starts = self.around(e);
                self.candidates(&starts, n, Some(argc), 0)
            }
            Some(b) => {
                let ts: Vec<String> = (self.ty(b).into_iter())
                    .map(|t| self.text(t).to_string())
                    .collect();
                self.candidates(&ts, n, Some(argc), 0)
            }
        };
        let mut out: Option<String> = None;
        for (x, subst) in cands.into_iter().filter(|c| c.0.tparams.is_empty()) {
            let r = self.member_type(self.text(x.ret), x.owner, &subst)?;
            if out.as_ref().is_some_and(|o| *o != r) {
                return None;
            }
            out = Some(r);
        }
        out.filter(|t| t != "void")
    }

    /// The type `raw`, written in the method `x`, at the call `e`: the type's parameters are the
    /// receiver's arguments, the method's own are what the call fixes; `None`: one is not known.
    #[allow(clippy::too_many_arguments)]
    fn at_call(
        &mut self,
        e: Id,
        x: &Meth,
        subst: &Subst,
        recv: Option<&str>,
        shift: usize,
        raw: &str,
        outputs: bool,
    ) -> Option<String> {
        let own = |s: &Self| -> Vec<String> {
            (x.tparams.iter().map(|&p| s.text(p).to_string()))
                .filter(|p| mentions_word(raw, &[p.as_str()]))
                .collect()
        };
        let need = own(self);
        let mut all = subst.clone();
        if !need.is_empty() {
            let fixed = self.infer(e, x, subst, recv, shift, outputs);
            if need.iter().any(|p| !fixed.iter().any(|(f, _)| f == p)) {
                return None;
            }
            // The method's own parameters first: one named like the type's hides it.
            all.splice(0..0, fixed);
        }
        self.member_type(raw, x.owner, &all)
    }

    /// The result of the call `e` of `m` on `b`.
    // ExprType(e, r) <- ECall(e, b, m), ExprType(b, t), Cand(e, s, v), Meth(_, m, s, ret),
    //     let r = subst(ret, args(v) + Fixed(e)).
    // ExprType(e, r) <- ECall(e, b, m), ExprType(b, t), !Cand(e, _, _), Member(t, m, d),
    //     let r = result(d).    (a delegate called)
    // ExprType(e, r) <- (the library's: an element, the receiver, the written type argument).
    fn call(&mut self, e: Id, b: Option<Id>, m: Id) -> Vec<String> {
        let inp = self.inp;
        let argc = inp.e_argc.get(&e).copied().unwrap_or(0);
        // §12.8.10.4: `f(1)` of a variable `f` calls its value.
        if b.is_none()
            && let Some(&(_, v)) = inp.e_call_val.iter().find(|x| x.0 == e)
        {
            let rs: Vec<String> = (self.ty(v).into_iter())
                .filter_map(|t| self.delegate(self.text(t))?.1)
                .collect();
            if !rs.is_empty() {
                return rs;
            }
        }
        let found = self.reached(e, b, m, argc);
        if !found.is_empty() {
            let recv: Option<String> = b.and_then(|b| match self.ty(b)[..] {
                [t] => Some(self.text(t).to_string()),
                _ => None,
            });
            let mut out: Vec<String> = Vec::new();
            let mut unknown = false;
            for (x, subst, shift) in self.pick(e, found) {
                let written = self.text(x.ret).to_string();
                let r = self.at_call(e, x, &subst, recv.as_deref(), shift, &written, true);
                // A result typed by a parameter nothing fixes: its constraint, if it has one.
                let bound = self.text(x.bound).to_string();
                match r.or_else(|| Some(bound).filter(|b| *b != written && !b.is_empty())) {
                    Some(r) if plain(&r) == "void" => {}
                    Some(r) if !out.contains(&r) => out.push(r),
                    Some(_) => {}
                    None => unknown = true,
                }
            }
            // Overloads that no argument decides and that disagree say nothing.
            return match unknown || (out.len() > 1 && b.is_none_or(|b| self.ty(b).len() < 2)) {
                true => Vec::new(),
                false => out,
            };
        }
        let mm = self.text(m).to_string();
        let site = inp.site(e);
        // `sp.GetRequiredService<IRepo>()`, `Substitute.For<IRepo>()`: a library's method no
        // file declares gives the type it is asked for.
        if let Some([t]) = site.map(|s| &s.targs[..]) {
            let on = b.and_then(|b| self.ty(b).first().copied());
            let t = self.text(*t);
            let mut guess = false;
            let r = match (on.map(|o| plain(self.text(o))), mm.as_str()) {
                (Some("Array"), "Empty") => format!("{t}[]"),
                (Some("Enumerable"), "Empty") => format!("IEnumerable<{t}>"),
                (_, "GetServices" | "GetKeyedServices" | "OfType" | "Cast") => {
                    format!("IEnumerable<{t}>")
                }
                _ => {
                    guess = true;
                    t.to_string()
                }
            };
            if guess {
                self.guessed.insert(e);
            }
            return vec![r];
        }
        let Some(b) = b else {
            return Vec::new();
        };
        // Past a guessed receiver, the repository's extension methods of the name, where their
        // written results agree, type the value: probably, as the receiver's own method would win.
        if self.guessed.contains(&b) {
            let mut rets: Vec<String> = (self.exts.get(&m).into_iter().flatten())
                .filter(|x| self.takes(x, Some(argc + 1)) && x.tparams.is_empty())
                .map(|x| self.text(x.ret).to_string())
                .collect();
            rets.sort();
            rets.dedup();
            if let [r] = &rets[..]
                && r != "void"
            {
                self.unsure.insert(e);
                return rets;
            }
        }
        // §8.2.3: a member of `object`, on a value of any type.
        if let Some(r) = tables::CS_OBJECT_RESULTS.iter().find(|r| r.0 == mm) {
            return vec![r.1.to_string()];
        }
        let mut out = Vec::new();
        for t in self.ty(b) {
            let t = self.text(t).to_string();
            let inner = self.norm(&t);
            let field = (self.member(&t, &mm)).and_then(|d| self.delegate(&d));
            let own = self.delegate(&t).filter(|_| mm == "Invoke");
            if let Some((_, r)) = field.or(own) {
                out.extend(r);
                continue;
            }
            // NSubstitute's extensions, on any type.
            if tables::MOCK_IDENTITY_METHODS.contains(&mm.as_str()) {
                out.push(t);
                continue;
            }
            // A repository type has only its own methods, unless it is a collection.
            let lib = self.decl(head(&t)).is_none();
            if !lib && self.view(&inner, "IEnumerable").is_none() {
                continue;
            }
            if let ("Select" | "SelectMany", Some((_, a))) =
                (mm.as_str(), site.and_then(|s| s.args.first()))
            {
                let r = self.value_of(e, a, 1);
                let r = match mm == "Select" {
                    true => r,
                    false => r.and_then(|r| self.element(&r, true)),
                };
                out.push(r.map_or("IEnumerable".into(), |r| format!("IEnumerable<{r}>")));
            } else if (super::types::ELEM_METHODS.contains(&mm.as_str())
                || tables::CS_ELEMENT.contains(&mm.as_str())
                || tables::CS_DICT_VALUE.contains(&mm.as_str()))
                && let Some(el) =
                    self.element(&inner, !tables::CS_DICT_VALUE.contains(&mm.as_str()))
            {
                out.push(el);
            } else if cs_name(&inner) == "string" && tables::CS_STRING_STRING.contains(&mm.as_str())
            {
                out.push("string".into());
            } else if cs_name(&inner) == "string" && mm == "Split" {
                out.push("string[]".into());
            } else if super::types::PASSTHROUGH.contains(&mm.as_str())
                || tables::ELEMENT_PRESERVING_METHODS.contains(&mm.as_str())
            {
                out.push(self.kept(self.awaited(&t).unwrap_or(&t).to_string(), &mm));
            }
        }
        out
    }

    /// What a LINQ method that keeps the elements of the sequence `t` gives: `ToList()` a list
    /// of them, `Where(..)` no more than an `IEnumerable`. A query (`IQueryable`) stays one.
    fn kept(&mut self, t: String, m: &str) -> String {
        let inner = self.norm(&t);
        let seq = match array_elem(&inner) {
            Some(el) => Some(el.to_string()),
            None => (self.view(&inner, "IEnumerable"))
                .and_then(|v| args(&v).first().map(|a| a.to_string())),
        };
        // A sequence no table knows (`DbSet<T>`).
        let one = match args(&inner)[..] {
            [a] => Some(a.to_string()),
            _ => None,
        };
        let sure = seq.is_some();
        let Some(el) = seq.or(one) else {
            return t;
        };
        match m {
            "ToList" | "ToListAsync" => format!("List<{el}>"),
            "ToArray" | "ToArrayAsync" => format!("{el}[]"),
            "ToHashSet" => format!("HashSet<{el}>"),
            _ if sure
                && tables::CS_SEQUENCE.contains(&m)
                && self.view(&inner, "IQueryable").is_none() =>
            {
                format!("IEnumerable<{el}>")
            }
            _ => t,
        }
    }

    /// The element of a value of type `t`: what `foreach` gives, else what an index does.
    fn element(&mut self, t: &str, each: bool) -> Option<String> {
        if let Some(el) = array_elem(t) {
            return Some(el.to_string());
        }
        let t = self.norm(t);
        if let Some(el) = array_elem(&t) {
            return Some(el.to_string());
        }
        if let Some((k, v)) = dictionary(&t) {
            return Some(match each {
                true => format!("KeyValuePair<{k},{v}>"),
                false => v.to_string(),
            });
        }
        if self.decl(head(&t)).is_some() {
            // §12.20.4: a query source's own `Select` / `Where` says what it ranges over.
            for n in ["Select", "Where"] {
                let Some(&n) = self.s.ids.get(n) else {
                    continue;
                };
                for (x, subst) in self.candidates(std::slice::from_ref(&t), n, Some(1), 0) {
                    let p = x.params.first().map(|&p| self.text(p).to_string());
                    let first = p.and_then(|p| self.delegate(&p)?.0.into_iter().next());
                    if let Some(r) = first.and_then(|f| self.member_type(&f, x.owner, &subst)) {
                        return Some(r);
                    }
                }
            }
            let v = self.view(&t, "IEnumerable");
            return v.and_then(|v| args(&v).first().map(|a| a.to_string()));
        }
        args(&t).last().map(|a| a.to_string())
    }

    /// The type of a lambda's parameter `j`, or of the `out var` (`j` is `usize::MAX`), that is
    /// argument `i` of the call `m` on `b`.
    // ExprType(e, t) <- ECb(e, b, m, i, j), Cand(e, s, v), let t = subst(param(delegate(param(s, i)), j)).
    fn callback(&mut self, e: Id, b: Option<Id>, m: Id, i: usize, j: usize) -> Vec<String> {
        let inp = self.inp;
        let argc = inp.e_argc.get(&e).copied().unwrap_or(0);
        let mm = self.text(m).to_string();
        let out_var = j == usize::MAX;
        let recvs: Vec<String> = (b.map(|b| self.ty(b)).unwrap_or_default().into_iter())
            .map(|t| self.text(t).to_string())
            .collect();
        // §12.7: a tuple is taken apart by its elements.
        if out_var
            && mm == "Deconstruct"
            && let [t] = &recvs[..]
            && let Some(elems) = cs_tuple_elems(t)
        {
            let el = elems.get(i).filter(|_| elems.len() == argc);
            return (el.map(|x| x.0.to_string()).into_iter())
                .filter(|t| t != "var")
                .collect();
        }
        let recv = recvs.first().filter(|_| recvs.len() == 1).cloned();
        let found = self.reached(e, b, m, argc);
        let mut out: Vec<String> = Vec::new();
        let mut unknown = false;
        for (x, subst, shift) in &found {
            let slot = match inp.site(e) {
                Some(s) => self.slot(x, s, i, *shift),
                None => Some(i + shift).filter(|&j| j < x.params.len()),
            };
            let p = slot.map(|j| self.text(x.params[j]).to_string());
            // A lambda converts to a delegate type only: not this overload's.
            if let Some(p) = p.as_deref().filter(|_| !out_var)
                && self.delegate(p).is_none()
                && (CS_SIMPLE.contains(&cs_name(p)) || self.decl(head(p)).is_some())
            {
                continue;
            }
            let raw = match out_var {
                true => p,
                false => p.and_then(|p| self.delegate(&p)?.0.into_iter().nth(j)),
            };
            let t = raw.and_then(|r| self.at_call(e, x, subst, recv.as_deref(), *shift, &r, false));
            match t {
                Some(t) if !out.contains(&t) => out.push(t),
                Some(_) => {}
                None => unknown = true,
            }
        }
        if !found.is_empty() {
            return match unknown && !out.is_empty() || out.len() > 1 {
                true => Vec::new(),
                false => out,
            };
        }
        let Some(t) = recv else {
            return Vec::new();
        };
        let inner = self.norm(&t);
        if out_var {
            // `d.TryGetValue(k, out var v)`; §15.16.4: a positional record declares its
            // `Deconstruct` without writing it.
            if let Some((_, v)) = dictionary(&inner).filter(|_| mm == "TryGetValue") {
                return vec![v.to_string()];
            }
            let d = self.decl(head(&inner)).filter(|_| mm == "Deconstruct");
            let ps = d
                .and_then(|d| inp.positional.get(&d))
                .filter(|ps| ps.len() == argc);
            let ty = d.zip(ps.and_then(|ps| ps.get(i)));
            let subst = self.subst_of(&inner);
            return (ty.and_then(|(d, &p)| self.member_type(self.text(p), d, &subst)))
                .into_iter()
                .collect();
        }
        // `xs.Sort((a, b) => ..)`: both are elements.
        if i != 0 || j != 0 && !(j == 1 && mm == "Sort") {
            return Vec::new();
        }
        // Moq `mock.Setup(r => ..)` gives the mocked type; any other library method what the
        // receiver holds.
        if self.decl(head(&inner)).is_some() && self.view(&inner, "IEnumerable").is_none() {
            return Vec::new();
        }
        match args(&inner).is_empty() && inner == trim(&t) {
            true => Vec::new(),
            false => {
                self.elements.insert(e);
                self.element(&inner, true).into_iter().collect()
            }
        }
    }

    /// §12.18: the type of `c ? a : b` and `a ?? b`: the operand type the other converts to.
    // ExprType(e, t) <- Either(e), EAlt(e, a), EAlt(e, b), ExprType(a, t), ExprType(b, u),
    //     Converts(u, t).
    fn common(&mut self, ts: Vec<Vec<Id>>) -> Vec<String> {
        let mut texts: Vec<String> = Vec::new();
        for &t in ts.iter().flatten() {
            let t = self.text(t).to_string();
            if t != "null" && !texts.contains(&t) {
                texts.push(t);
            }
        }
        if texts.len() < 2 {
            return texts;
        }
        let wide = (texts.iter()).find(|c| {
            texts
                .iter()
                .all(|o| o == *c || self.converts(o, c) == Some(true))
        });
        let related = (texts.iter()).any(|a| {
            texts
                .iter()
                .any(|b| a != b && self.converts(a, b).is_none())
        });
        match wide {
            Some(w) => vec![w.clone()],
            None if related => texts,
            None => Vec::new(),
        }
    }

    /// The expression `e` reads its type from first: chains are typed from their start, not
    /// by recursion (a fluent chain may have a thousand links).
    fn base(&self, e: Id) -> Option<Id> {
        match self.node(e) {
            Node::Field(b, _) | Node::Call(Some(b), _) | Node::Elem(b) | Node::Cb(Some(b), ..) => {
                Some(b)
            }
            Node::Name(_) => get(self.scope.bound, e).next(),
            _ => None,
        }
    }

    /// `ExprType(e, _)`.
    pub(super) fn ty(&mut self, e: Id) -> Vec<Id> {
        let (mut path, mut cur) = (vec![e], e);
        while let Some(b) = self.base(cur) {
            if self.done.contains_key(&b) || self.open.contains(&b) || path.contains(&b) {
                break;
            }
            path.push(b);
            cur = b;
        }
        for &x in path.iter().rev() {
            if self.done.contains_key(&x) || !self.open.insert(x) {
                continue;
            }
            let ts: Vec<Id> = (self.eval(x).into_iter())
                .filter(|t| !matches!(t.as_str(), "" | "var"))
                .map(|t| self.id(tight(&t)))
                .collect();
            // §15.2.5: a value typed by `T` alone (an element of `List<T>`) is its constraint's.
            // ExprType(e, b) <- ExprType(e, p), At(e, s), Bound(s, p, b).
            let of = |t: &Id| Some(self.inp.bounds.get(&(*self.at.get(&x)?, *t))?.clone());
            let ts = (ts.iter())
                .flat_map(|t| of(t).unwrap_or_else(|| vec![*t]))
                .collect();
            self.open.remove(&x);
            self.done.insert(x, ts);
        }
        self.done.get(&e).cloned().unwrap_or_default()
    }

    /// The types of `e` as the rules after `ExprType` read them: a nested type by its own name.
    /// §15.2.5: of a value of `T : A, J` a class's `m` hides an interface's.
    pub(super) fn shown(&mut self, e: Id, m: Id) -> Vec<(Id, Id)> {
        let mut ts = self.ty(e);
        if ts.len() > 1 {
            let of_class: Vec<Id> = (ts.iter().copied())
                .filter(|&t| {
                    let t = self.text(t).to_string();
                    let class = !self
                        .decl(head(&t))
                        .is_some_and(|d| self.traits.contains(&d));
                    class && !self.candidates(&[t], m, None, 0).is_empty()
                })
                .collect();
            if let [t] = of_class[..] {
                ts = vec![t];
            }
        }
        (ts.into_iter())
            .map(|t| match split_outer(self.text(t)) {
                // §17.2: an array's members are `System.Array`'s, never its elements'.
                _ if trim(self.text(t)).ends_with(']') => (e, self.id("Array@_lib".into())),
                (Some(_), n) => (e, self.id(n.to_string())),
                _ => (e, t),
            })
            .collect()
    }

    fn eval(&mut self, e: Id) -> Vec<String> {
        if let Some(xs) = self.alts.get(&e).cloned() {
            let ts: Vec<Vec<Id>> = xs.iter().map(|&x| self.ty(x)).collect();
            if xs.iter().any(|x| self.guessed.contains(x)) {
                self.guessed.insert(e);
            }
            if ts.iter().any(Vec::is_empty) {
                self.unsure.insert(e);
            }
            return self.common(ts);
        }
        match self.node(e) {
            Node::None => Vec::new(),
            Node::Ty(t) => vec![self.text(t).to_string()],
            Node::This => self.around(e).into_iter().take(1).collect(),
            Node::Super => {
                let own = self.around(e).into_iter().next();
                let bases = own.map(|o| self.bases(&o)).unwrap_or_default();
                let class = |b: &String| {
                    self.s
                        .ids
                        .get(head(b))
                        .is_none_or(|h| !self.traits.contains(h))
                };
                bases.into_iter().filter(class).take(1).collect()
            }
            Node::Name(n) => self.name(e, n),
            Node::Field(b, f) => {
                let f = self.text(f).to_string();
                let ts = self.ty(b);
                (ts.into_iter())
                    .filter_map(|t| {
                        let t = self.text(t).to_string();
                        self.member(&t, &f)
                    })
                    .collect()
            }
            Node::Call(b, m) => self.call(e, b, m),
            Node::Elem(b) => {
                let each = !self.inp.e_site.contains_key(&e);
                let mut out = Vec::new();
                let this = self.s.ids.get("this").copied();
                let argc = self.inp.site(e).map(|s| s.args.len());
                for t in self.ty(b) {
                    let t = self.text(t).to_string();
                    let start = self.norm(&t);
                    let cands = match this.filter(|_| !each) {
                        Some(m) => self.candidates(&[start], m, argc, 0),
                        None => Vec::new(),
                    };
                    let cands = cands.into_iter().map(|(x, s)| (x, s, 0)).collect();
                    let mut rs: Vec<String> = (self.pick(e, cands).into_iter())
                        .filter_map(|(x, s, _)| self.member_type(self.text(x.ret), x.owner, &s))
                        .collect();
                    rs.dedup();
                    match rs.len() {
                        0 => out.extend(self.element(&t, each)),
                        1 => out.append(&mut rs),
                        _ => {}
                    }
                }
                out
            }
            Node::Cb(b, m, i, j) => self.callback(e, b, m, i, j),
            Node::FnParam(t, j) => (self.delegate(self.text(t)))
                .and_then(|(ps, _)| ps.into_iter().nth(j))
                .into_iter()
                .collect(),
        }
    }

    /// §12.8.4: a name is a local, a parameter, a member of the enclosing types (inherited ones
    /// with the base's arguments), one imported by `using static`, or a type.
    fn name(&mut self, e: Id, n: Id) -> Vec<String> {
        if (self.scope.has_local)(e) {
            let vs: Vec<Id> = get(self.scope.bound, e).collect();
            let mut out = Vec::new();
            for v in vs {
                // §13.6.2.2: `var v = F(v)` is an error, not a value of unknown type.
                if self.open.contains(&v) {
                    return vec![ERROR.to_string()];
                }
                for t in self.ty(v) {
                    let t = self.text(t).to_string();
                    if !out.contains(&t) {
                        out.push(t);
                    }
                }
                if self.unsure.contains(&v) {
                    self.unsure.insert(e);
                }
                if self.guessed.contains(&v) {
                    self.guessed.insert(e);
                }
            }
            return out;
        }
        if let Some(ts) = self.at.get(&e).and_then(|&s| (self.scope.params)(s, n)) {
            // §15.2.5: a value of `T : A, J` has the members of both.
            let bounds = self.at.get(&e).and_then(|&s| self.inp.bounds.get(&(s, n)));
            let ts = bounds.cloned().unwrap_or(ts);
            return ts.into_iter().map(|t| self.text(t).to_string()).collect();
        }
        let f = self.text(n).to_string();
        let mut starts = self.around(e);
        // `Order Order;`: a member named like its type is that type either way.
        let fi = self.inp.e_file.get(e as usize).copied();
        starts.extend(
            (self.inp.static_imp.iter())
                .filter(|x| Some(x.0) == fi)
                .map(|&(.., t)| self.text(t).to_string()),
        );
        for t in starts {
            if let Some(r) = self.member(&t, &f) {
                return vec![r];
            }
        }
        // §15.7.4.4: `T.Create()` is the constraint's static member.
        let bounds = self.at.get(&e).and_then(|&s| self.inp.bounds.get(&(s, n)));
        let named = (self.scope.type_name)(e, n).filter(|_| bounds.is_none());
        self.type_refs.extend(named.map(|_| e));
        (bounds.into_iter().flatten().copied())
            .chain(named)
            .map(|t| self.text(t).to_string())
            .collect()
    }

    /// The types of the arguments of the call `x`, by simple name, for `QuerySession::rule_fit`.
    pub(super) fn arg_texts(&mut self, x: Id) -> Vec<Option<String>> {
        let inp = self.inp;
        (inp.site(x).into_iter().flat_map(|s| &s.args))
            .map(|(_, a)| {
                // A `T item`: its constraint says what it converts to, not what it is.
                if let ArgV::Value(v) = a
                    && let Node::Name(n) = self.node(*v)
                    && (self.at.get(v)).is_some_and(|&s| inp.bounds.contains_key(&(s, n)))
                {
                    return None;
                }
                self.arg_type(a).map(|t| unpinned(&t))
            })
            .collect()
    }

    /// What the call `x` of `m` on `e` is bound by when not by a method of its receiver's type,
    /// if to a queried method: its label and the receiver's type. `judge`: whether a method takes
    /// the call's arguments; `space`: the namespace it is written in.
    pub(super) fn bind(
        &mut self,
        (x, e, m): (Id, Id, Id),
        k: &Consts,
        space: &str,
        judge: &dyn Fn(Id) -> Option<bool>,
    ) -> Option<(u8, Id, By)> {
        let mut ts = self.ty(e);
        let dynamic = |t: &Id| self.text(*t) == "dynamic";
        // §12.3.3: bound at run time, to any method of the name its arguments fit; never to an
        // extension method.
        // Hit(c, 3) <- ExprType(e, dynamic), Method(o, m, _, s), !ExtSym(s), Fits(c, s).
        // shortcut: members of a dynamic value (`d.X.M()`) are not followed.
        if let Some(&t) = ts.iter().find(|t| dynamic(t)) {
            let argc = self.inp.e_argc.get(&x).copied();
            let one = (k
                .os
                .iter()
                .flat_map(|&o| self.meths.get(&(o, m)).into_iter().flatten()))
            .any(|s| !s.ext && self.takes(s, argc) && judge(s.sym) != Some(false));
            return one.then_some((3, t, By::Dynamic));
        }
        if matches!(self.text(m), "op_Implicit" | "op_Explicit") {
            return self.conversion(x, m, &ts, k);
        }
        if k.queried.is_empty() {
            return None;
        }
        // C# 14: `Target.Make()` of a `static` member in an `extension(Target)` block.
        // Hit(c, 0) <- Query(o, m), TyName(e, t), Meth(o, m, s), ExtSym(s), Extends(s, t),
        //     !Meth(t, m, _).
        if let [t] = ts[..]
            && (self.type_refs.contains(&e) || self.inp.e_static.contains(&e))
        {
            let h = head(self.text(t)).to_string();
            let d = self.decl(&h);
            if d.is_some_and(|d| self.meths.contains_key(&(d, m))) {
                return None;
            }
            let argc = self.inp.e_argc.get(&x).copied();
            let hit = (self.exts.get(&m).into_iter().flatten()).any(|s| {
                let of = self.owner.get(&s.sym).map(|&o| self.text(o));
                k.queried.contains(&s.sym)
                    && of.is_some_and(|o| self.same_head(head(o), &h))
                    && self.takes(s, argc)
            });
            if hit {
                return Some((0, t, By::Extension));
            }
            // A type the repository declares has no such member: the name is a value's, of a
            // property inherited from outside (`Server.PatchAsync()`).
            let ghost = d.is_some() && self.candidates(&[h], m, argc, 0).is_empty();
            if !ghost {
                return None;
            }
            ts.clear();
        }
        // §12.8.10.3: an extension method on a receiver of unknown type.
        let unknown = |s: &Self| {
            let argc = s.inp.e_argc.get(&x).copied().unwrap_or(0);
            let takes = (s.exts.get(&m).into_iter().flatten())
                .any(|y| k.queried.contains(&y.sym) && s.takes(y, Some(argc + 1)));
            takes.then_some((2, k.empty, By::Extension))
        };
        if ts.is_empty() {
            return unknown(self);
        }
        let hit = (ts.into_iter())
            .filter_map(|t| {
                let on = |s: &mut Self, t| s.extension(x, t, m, &k.queried, space, judge);
                let own = on(self, t).map(|l| (l, t));
                let Some(of) = self.awaited(self.text(t)).map(str::to_string) else {
                    return own;
                };
                let of = self.id(of);
                let hit = own.or_else(|| Some((on(self, of)?, of)))?;
                // The facts do not say whether the task was awaited: with extensions for both,
                // either may be called.
                let all: HashSet<Id> = (self.exts.get(&m).into_iter().flatten())
                    .map(|s| s.sym)
                    .collect();
                let mut any = |t| self.extension(x, t, m, &all, space, judge).is_some();
                let both = any(t) && any(of);
                Some((if both { 3 } else { hit.0 }, hit.1))
            })
            .min_by_key(|r| r.0)
            .map(|(l, t)| (l, t, By::Extension));
        // A guessed type that misses is a receiver of unknown type.
        hit.or_else(|| unknown(self).filter(|_| self.guessed.contains(&e)))
    }

    /// §10.5.3-10.5.5: a conversion site (its receiver the source, its argument the target type)
    /// binds to the queried type's operator taking the one and giving the other.
    // Hit(c, 0) <- Query(o, m), ExprType(e, t), Target(c, g), t != g, !Sub(t, g), !Sub(g, t),
    //     Meth(o, m, s), Sub*(t, param(s, 0)), ret(s) = g.
    // shortcut: bases of the two types declaring operators, lifted `T?` conversions and "most
    // specific" among several fitting operators are not modelled.
    fn conversion(&mut self, x: Id, m: Id, ts: &[Id], k: &Consts) -> Option<(u8, Id, By)> {
        let inp = self.inp;
        let target = match inp.site(x)?.args.first()?.1 {
            ArgV::Value(a) => *self.ty(a).first()?,
            _ => return None,
        };
        let by = By::Conversion(target);
        let goal = self.text(target).to_string();
        let ops: Vec<&'x Meth> = (k.os.iter())
            .flat_map(|&o| self.meths.get(&(o, m)).into_iter().flatten().copied())
            .filter(|s| self.same_head(head(self.text(s.ret)), head(&goal)))
            .collect();
        let Some(&t) = ts.first() else {
            return (!ops.is_empty()).then_some((2, k.empty, by));
        };
        let source = trim(self.text(t)).to_string();
        let (up, down) = (self.walk(&source), self.walk(trim(&goal)));
        if up.iter().any(|b| self.same_head(head(b), head(&goal)))
            || down.iter().any(|b| self.same_head(head(b), head(&source)))
        {
            return None;
        }
        (ops.iter())
            .filter_map(|s| {
                let p = self.text(*s.params.first()?).to_string();
                let open = self.class_params(s.owner).contains(&p);
                (up.iter().any(|b| self.same_head(head(b), head(&p))))
                    .then_some(0)
                    .or(open.then_some(3))
            })
            .min()
            .map(|l| (l, t, by))
    }

    /// Whether the method `s`, whose first `shift` parameters the receiver fills, takes the
    /// call's arguments; `None`: not known.
    fn applies(&mut self, x: Id, s: &Meth, shift: usize) -> Option<bool> {
        let site = self.inp.site(x)?;
        let mut sure = true;
        for (i, (_, a)) in site.args.iter().enumerate() {
            let Some(j) = self.slot(s, site, i, shift) else {
                sure = false;
                continue;
            };
            let p = self.text(s.params[j]).to_string();
            if s.tparams
                .iter()
                .any(|&tp| mentions_word(&p, &[self.text(tp)]))
            {
                continue;
            }
            let fit = match (a, self.arg_type(a)) {
                (_, Some(t)) => self.converts(&t, &p),
                (ArgV::Lambda { params, .. }, _) => match self.delegate(&p) {
                    Some((ps, _)) => Some(ps.len() == *params),
                    None => CS_SIMPLE.contains(&cs_name(&p)).then_some(false),
                },
                _ => None,
            };
            match fit {
                Some(false) => return Some(false),
                Some(true) => {}
                None => sure = false,
            }
        }
        sure.then_some(true)
    }

    /// §12.8.10.3: what the queried extension methods are to the call `x` of `m` on a `t`: 0, the
    /// ones called; 3, perhaps.
    // Taken(c) <- Walk(t, v), Meth(head(v), m, s), Fits(c, s).
    // Cand(c, s, r) <- !Taken(c), ExtMeth(m, s), This(s, p), Walk(t, p), Fits(c, s), let r = near(s).
    // Hit(c, 0) <- Cand(c, s, r), Queried(s), !(Cand(c, _, r2), r2 > r), !(Cand(c, s2, r), This(s2)
    //     more specific than This(s)).
    fn extension(
        &mut self,
        x: Id,
        t: Id,
        m: Id,
        queried: &HashSet<Id>,
        space: &str,
        judge: &dyn Fn(Id) -> Option<bool>,
    ) -> Option<u8> {
        let inp = self.inp;
        let argc = inp.e_argc.get(&x).copied().unwrap_or(0);
        let targs = inp.site(x).map_or(0, |s| s.targs.len());
        let t = trim(self.text(t)).to_string();
        // `Ext.M(x)`: the static class names its method.
        let of_class = self.decl(&t).and_then(|d| self.meths.get(&(d, m)));
        if of_class.is_some_and(|l| l.iter().any(|s| s.ext)) {
            return None;
        }
        let walk = self.walk(&t);
        let mut open = false;
        for v in &walk {
            let own = (self.decl(head(v))).and_then(|d| self.meths.get(&(d, m)));
            for s in own.into_iter().flatten().filter(|s| !s.ext) {
                match judge(s.sym).filter(|_| self.takes(s, Some(argc))) {
                    Some(true) => return None,
                    None if self.takes(s, Some(argc)) => open = true,
                    _ => {}
                }
            }
        }
        let fi = inp.e_file.get(x as usize).copied().unwrap_or_default();
        let mut cands: Vec<(&'x Meth, usize)> = Vec::new();
        for (s, _) in self.extensions(&t, m, argc, targs) {
            if self.applies(x, s, 1) != Some(false) {
                // The call's own namespace first, then the ones around it, then imported ones
                // (one the file does not import may be by a `global using`).
                let around = s.space.is_empty()
                    || space == s.space
                    || space.starts_with(&format!("{}.", s.space));
                let near = match around {
                    true => s.space.len() + 2,
                    false => usize::from(inp.usings.contains(&(fi, s.space.clone()))),
                };
                cands.push((s, near));
            }
        }
        if cands.is_empty() {
            let may = self.outside(&t, m, argc);
            return (may.iter().any(|s| queried.contains(&s.sym))).then_some(3);
        }
        let nearest = cands.iter().map(|c| c.1).max();
        cands.retain(|c| Some(c.1) == nearest);
        // §12.6.4.4: the more specific receiver parameter, then the one that is no type parameter.
        let rank = |s: &Meth| {
            let p = s.params.first().map_or("", |&p| trim(self.text(p)));
            let tp = s.tparams.iter().any(|&q| self.text(q) == p);
            let at = walk.iter().position(|v| self.same_head(head(v), head(p)));
            (if tp { 0 } else { at.unwrap_or(usize::MAX) }, tp)
        };
        let best = cands.iter().map(|c| rank(c.0)).min();
        cands.retain(|c| Some(rank(c.0)) == best);
        if cands.len() > 1 {
            let of = cands.into_iter().map(|c| (c.0, Vec::new(), 1)).collect();
            cands = self.pick(x, of).into_iter().map(|c| (c.0, 0)).collect();
        }
        // `xs.Select(..)` of values of unknown type.
        let raw = best.and_then(|b| walk.get(b.0)).is_some_and(|v| {
            let of = |s: &Meth| {
                s.params
                    .first()
                    .is_some_and(|&p| self.text(p).contains('<'))
            };
            args(v).is_empty() && cands.iter().any(|c| of(c.0))
        });
        let hit = cands.iter().filter(|c| queried.contains(&c.0.sym)).count();
        if hit == 0 {
            return None;
        }
        // A type from outside may declare the method itself; not the one the extension is written
        // for (it would never be called), nor an interface of a class (§19.6.5: the class would).
        let class = (self.decl(head(&t))).is_some_and(|d| !self.traits.contains(&d));
        let ifc = |v: &str| {
            let mut c = plain(head(v)).chars();
            c.next() == Some('I') && c.next().is_some_and(|c| c.is_ascii_uppercase())
        };
        let at = best.map_or(0, |b| b.0);
        let whole = (walk.iter().enumerate()).all(|(i, v)| match best {
            Some((_, false)) if i >= at => true,
            _ => self.known(v) || class && ifc(v),
        });
        let mm = self.text(m);
        // An outside type's own method of the name, or LINQ's, may take the call first.
        let lib = (walk.iter().filter(|v| self.decl(head(v)).is_none()))
            .filter_map(|v| cs_table_entry(plain(head(v))))
            .any(|e| {
                e.3.contains(&mm)
                    || tables::CS_OBJECT_METHODS.contains(&mm)
                    || tables::ELEMENT_PRESERVING_METHODS.contains(&mm)
                    || crate::lang::ELEMENT_LAMBDA_METHODS.contains(&mm)
            });
        Some(if open || raw || lib || !whole || hit < cands.len() {
            3
        } else {
            0
        })
    }
}
