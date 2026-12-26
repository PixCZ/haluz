//! Stratified Datalog fixpoint solver over `datafrog` relations.

use std::collections::{BTreeMap, HashMap, HashSet};

use datafrog::{Iteration, Relation};

use super::dart::dart_runs;
use super::facts::{ByPair, Consts, Funcs, Id, Input, Strings, get, set};
use super::terms::{Scope, Terms};
use super::{By, How, Ruled, Solved};

/// Whether the method (second) takes the call (first), given the types of its arguments.
type Judge<'j> = dyn Fn(Id, Id, &[Option<String>]) -> Option<bool> + 'j;

/// Runs the program to its fixpoint, stratum by stratum: each negated relation is complete
/// before a rule reads its complement. Returns each call's strongest label and the `Want` names.
pub(super) fn solve(
    strs: &mut Strings,
    inp: &Input,
    f: &Funcs,
    k: &Consts,
    fits: &Judge<'_>,
    counts: &dyn Fn(Id, Id) -> bool,
) -> Solved {
    let (o, m) = (k.o, k.m);
    // The member a call names: the queried one, or its own when the receiver types are asked for.
    let name_of_call = |c: Id| inp.call_name.get(&c).copied().unwrap_or(m);
    let e_at: HashMap<Id, (Id, usize)> = inp.e_at.iter().map(|&(e, s, at)| (e, (s, at))).collect();
    let sym_owner = Relation::from_iter(inp.sym_owner.iter().copied());
    let owner_of = |s: Id| get(&sym_owner, s);
    // Java, C#: whether method `s` can take `n` arguments (JLS 15.12.2.1); one of unknown arity can.
    let takes = |s: Id, n: Option<&usize>| match (inp.arity.get(&s), n) {
        (Some(&(lo, hi)), Some(&n)) => lo <= n && n <= hi,
        _ => true,
    };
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
    // Defines(o, m) <- Method(o, m, _, s), !ExtSym(s), !(Flag(dart), Static(s)).    (an
    //     extension's member is no override; a Dart static one no instance member)
    let defines: Relation<(Id, Id)> = Relation::from_iter(
        (inp.method.iter())
            .filter(|&&(_, _, _, s)| {
                !inp.ext_sym.contains(&s) && !(k.dart && inp.static_sym.contains(&s))
            })
            .map(|&(o, m, _, _)| (o, m)),
    );
    let trait_def: Relation<Id> = Relation::from_iter(inp.trait_def.iter().copied());
    let mut supers: Vec<(Id, Id)> = Vec::new();
    // Super(t, s) <- Implements(t, s), t != s.    (`IRepo<T> : IRepo` are of one name)
    supers.extend(inp.implements.iter().filter(|(t, s)| t != s).copied());
    if k.structural {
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
    // Java, C#: a field hides the same-named fields of the supertypes (JLS 8.3); a Dart field or
    // getter of a written type overrides theirs.
    // FieldT(o, f, t) <- Flag(nominal | dart), Sub(o, s), Field(s, f, t), !Own(o, f),
    //     !(Sub(o, x), Sub(x, s), Own(x, f)).
    let own_field: HashSet<(Id, Id)> = (inp.field_init.iter().map(|&(o, fl, _)| (o, fl)))
        .filter(|_| !k.dart)
        .chain(inp.field.iter().map(|&(o, fl, _)| (o, fl)))
        .chain(
            (inp.method.iter())
                .filter(|x| k.dart && x.2 != k.empty)
                .map(|x| (x.0, x.1)),
        )
        .collect();
    let hidden_field = |o: Id, s: Id, fl: Id| {
        (k.nominal || k.dart)
            && (own_field.contains(&(o, fl))
                || get(&sub, o)
                    .any(|x| x != s && set(&sub, (x, s)) && own_field.contains(&(x, fl))))
    };
    let field_t: ByPair<Id> = Relation::from_iter(
        field_by_o.iter().map(|&(o, (fl, t))| ((o, fl), t)).chain(
            Relation::from_join(&sub_by_s, &field_by_o, |&s, &o, &(fl, t)| (s, (o, fl), t))
                .iter()
                .filter(|&&(s, (o, fl), _)| !hidden_field(o, s, fl))
                .map(|&(_, of, t)| (of, t)),
        ),
    );
    // FieldV(o, f, v) <- FieldInit(o, f, v).
    // FieldV(o, f, v) <- Sub(o, s), FieldInit(s, f, v).
    let init_by_o: Relation<(Id, (Id, Id))> =
        Relation::from_iter(inp.field_init.iter().map(|&(o, fl, v)| (o, (fl, v))));
    let field_v: ByPair<Id> = Relation::from_iter(
        init_by_o.iter().map(|&(o, (fl, v))| ((o, fl), v)).chain(
            Relation::from_join(&sub_by_s, &init_by_o, |&s, &o, &(fl, v)| (s, (o, fl), v))
                .iter()
                .filter(|&&(s, (o, fl), _)| !hidden_field(o, s, fl))
                .map(|&(_, of, v)| (of, v)),
        ),
    );
    // Java, C#: a class nested in another reads the outer class's fields by their bare names, the
    // nearest class's first (`!FieldT` and `!FieldV` hold for each outer class in turn).
    // FieldT(t, f, ft) <- Flag(nominal), Outer(t, o), FieldT(o, f, ft), !FieldT(t, f, _).
    // FieldV(t, f, v) <- Flag(nominal), Outer(t, o), FieldV(o, f, v), !FieldV(t, f, _).
    // shortcut: `inner.f` of a value of the nested type reads the outer field too.
    let (field_t, field_v) = match k.nominal && !inp.type_outer.is_empty() {
        true => {
            let depth = |o: Id| inp.type_outer.iter().filter(|x| x.0 == o).count();
            let mut outers: Vec<(Id, usize, Id)> =
                (inp.type_outer.iter().map(|&(t, o)| (t, depth(o), o))).collect();
            outers.sort_unstable_by_key(|&(t, d, o)| (t, std::cmp::Reverse(d), o));
            let of_type = |r: &ByPair<Id>| {
                let mut by: HashMap<Id, Vec<(Id, Id)>> = HashMap::new();
                for &((o, fl), v) in r.iter() {
                    by.entry(o).or_default().push((fl, v));
                }
                by
            };
            let (ts, vs) = (of_type(&field_t), of_type(&field_v));
            let mut seen: HashSet<(Id, Id)> =
                (field_t.iter().chain(field_v.iter()).map(|x| x.0)).collect();
            let (mut t2, mut v2) = (field_t.elements.clone(), field_v.elements.clone());
            for (t, _, o) in outers {
                let mut names = Vec::new();
                for (by, out) in [(&ts, &mut t2), (&vs, &mut v2)] {
                    for &(fl, v) in by.get(&o).into_iter().flatten() {
                        if !seen.contains(&(t, fl)) {
                            out.push(((t, fl), v));
                            names.push((t, fl));
                        }
                    }
                }
                seen.extend(names);
            }
            (Relation::from_vec(t2), Relation::from_vec(v2))
        }
        false => (field_t, field_v),
    };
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
    let has_field: Relation<Id> = if k.implicit_this {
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
    // Java, C#: an inherited overload of another number of parameters stays beside the type's own
    // (JLS 8.4.9): `load()` beside `load(String)`.
    // MethodOf(t, m, r, s) <- Flag(nominal), Sub(t, tr), Method(tr, m, r, s), Arity(s, n, _),
    //     !(Method(t, m, _, s2), Takes(s2, n)).
    let own_syms: Relation<((Id, Id), Id)> = Relation::from_iter(
        (inp.method.iter().filter(|_| k.nominal)).map(|&(o, mm, _, s)| ((o, mm), s)),
    );
    let beside = |t: Id, mm: Id, s: Id| {
        (inp.arity.get(&s).filter(|_| k.nominal))
            .is_some_and(|(n, _)| !get(&own_syms, (t, mm)).any(|s2| takes(s2, Some(n))))
    };
    let method_of: Relation<(Id, Id, Id, Id)> = Relation::from_iter(
        inp.method.iter().copied().chain(
            Relation::from_join(&sub_by_s, &method_by_o, |_, &t, &(mm, r, s)| (t, mm, r, s))
                .iter()
                .copied()
                .filter(|&(t, mm, _, s)| !k.only || !set(&defines, (t, mm)) || beside(t, mm, s)),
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
    // Rust: a constant or static of the file, else the one file's that declares the name.
    // PkgVal(e, v) <- ConstRef(e, n, fi), !HasLocal(e), !ParamHit(e), PkgVar(fi, n, v).
    // PkgVal(e, v) <- ConstRef(e, n, fi), !HasLocal(e), !ParamHit(e), !PkgVar(fi, n, _),
    //     PkgVar(d, n, v), !(PkgVar(d2, n, _), d2 != d).
    // OwnConst(e) <- ConstRef(e, n, _), PkgVar(_, n, _): the repository's, of whatever file.
    let mut const_open: Vec<(Id, Id)> = Vec::new();
    let mut own_const: HashSet<Id> = HashSet::new();
    if !inp.const_ref.is_empty() {
        let vars: Relation<(Id, (Id, Id))> =
            Relation::from_iter(inp.pkg_var.iter().map(|&(d, n, v)| (n, (d, v))));
        for &(e, n, fi) in inp.const_ref.iter().filter(|r| bare_name(r.0)) {
            let own = get(&vars, n).any(|(d, _)| d == fi);
            if get(&vars, n).next().is_some() {
                own_const.insert(e);
            }
            let from = if own {
                Some(fi)
            } else {
                get(&vars, n).map(|(d, _)| d).next()
            };
            if own || get(&vars, n).all(|(d, _)| Some(d) == from) {
                pkg_val.extend(
                    get(&vars, n)
                        .filter(|v| Some(v.0) == from)
                        .map(|(_, v)| (e, v)),
                );
            }
            // Another file may declare the name too, whatever the loaded ones do.
            if !own {
                const_open.push((e, n));
            }
        }
    }
    // The rest are named as types are (`URL`), or declared where no rule reads (a macro).
    let not_type: HashSet<Id> = (inp.const_ref.iter())
        .filter(|r| bare_name(r.0) && !set(&type_decl, r.1))
        .map(|r| r.0)
        .collect();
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
            .chain(inp.ufcs.iter().copied())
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
        // Need(a) <- Flag(csharp), CallExpr(_, x), EArg(x, _, a).    (they choose the overload)
        let sites: HashSet<Id> = inp.call_expr.iter().map(|x| x.1).collect();
        let args = inp.e_arg.iter().filter(|a| sites.contains(&a.0));
        need.extend(args.map(|a| (a.2, ())));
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
    let mut proj_arg: Vec<(Id, (Id, Id))> = Vec::new();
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
    // Java, C#: `this` in a field initializer or an initializer block is in no symbol.
    // ExprType(e, t) <- Flag(nominal), Need(e), ESelf(e), EAt(e, s, _), !SymOwner(s, _),
    //     CallRecv(c, e), CallIn(c, t).
    for &e in inp.e_self.iter().filter(|e| needed(e)) {
        if let Some(&(s, _)) = e_at.get(&e) {
            let before = seeds.len();
            seeds.extend(owner_of(s).map(|t| (e, t)));
            if k.nominal && seeds.len() == before {
                let calls = inp.call_recv.iter().filter(|&&(_, r)| r == e);
                let ins = calls.flat_map(|&(c, _)| inp.call_in.iter().filter(move |x| x.0 == c));
                seeds.extend(ins.map(|&(_, t)| (e, t)));
            }
        }
    }
    // ExprType(e, t) <- Need(e), ESuper(e), !ETy(e, _), EAt(e, s, _), SymOwner(s, o),
    //     Super(o, t), !(Flag(nominal), TraitDef(t)), (Dart: t is not an `implements` of o).
    // (Java's `Iface.super` is typed by its `ETy`; plain `super` is the superclass, JLS 15.11.2.)
    let typed: HashSet<Id> = inp.e_ty.iter().map(|&(e, _)| e).collect();
    for &e in (inp.e_super.iter()).filter(|e| needed(e) && !typed.contains(*e)) {
        if let Some(&(s, _)) = e_at.get(&e) {
            for ow in owner_of(s) {
                let class = |t: &Id| match inp.heritage.get(&ow) {
                    Some((bases, mixins)) => bases.contains(t) || mixins.contains(t),
                    None => !(k.nominal && set(&trait_def, *t)),
                };
                seeds.extend(get(&supers, ow).filter(class).map(|t| (e, t)));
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
        // Java, C#: a field or enum member imported by `import static` / `using static`.
        // ExprType(e, t) <- Flag(nominal), Need(e), EName(e, n), !HasLocal(e), !ParamHit(e),
        //     !HasField(e), !TypeDecl(n), EFile(e, fi), ImportStatic(fi, n or "", x), FieldT(x, n, t).
        let t = ty_name(e, n);
        let before = seeds.len();
        if k.nominal
            && bare_name(e)
            && !set(&type_decl, t)
            && let Some(&fi) = inp.e_file.get(e as usize)
        {
            let of = (inp.static_imp.iter())
                .filter(|&&(f2, m2, _)| f2 == fi && (m2 == n || m2 == k.empty));
            seeds.extend(of.flat_map(|&(.., x)| get(&field_t, (x, n)).map(|t| (e, t))));
        }
        if seeds.len() == before && bare_name(e) && is_type_name(t) && !not_type.contains(&e) {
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
        //     FnIn(d, m, r), (!r.is_empty()), !(EAt(e, s, _), SymOwner(s, o), Method(o, m, _, _)).
        let ext = |s: Id| inp.ext_sym.contains(&s);
        let on_this = |&&(t, m2, ..): &&(Id, Id, Id, Id)| {
            m2 == mm && (e_at.get(&e)).is_some_and(|&(s, _)| owner_of(s).any(|o| o == t))
        };
        let own = |x: &&(Id, Id, Id, Id)| {
            on_this(x) && (!ext(x.3) || e_at.get(&e).is_some_and(|&(s, _)| ext(s)))
        };
        if k.dart && inp.method.iter().find(own).is_none() {
            let fi = inp.e_file.get(e as usize).copied();
            let rs: Vec<Id> = (fi.into_iter().flat_map(|fi| get(&sees, fi)))
                .flat_map(|d| fn_in_ret(d, mm))
                .collect();
            if !rs.is_empty() {
                seeds.extend(rs.into_iter().map(|r| (e, r)));
                continue;
            }
        }
        // ExprType(e, r) <- Need(e), ECallFree(e, m), FnDef(m, r), (!r.is_empty()),
        //     !(Flag(dart), EAt(e, s, _), SymOwner(s, o), MethodOf(o, m, _, _)).
        if !k.dart || method_of.iter().find(on_this).is_none() {
            seeds.extend(fn_ret(mm).map(|r| (e, r)));
        }
        // Rust: `f::<A>()` returning its `i`-th type parameter is an `A`.
        // ExprType(e, a) <- Flag(4), Need(e), ECallFree(e, m), FnRetParam(m, i), ETyArg(e, i, a).
        for &(_, i) in inp.fn_ret_param.iter().filter(|p| p.0 == mm) {
            let hits = inp.e_targ.iter().filter(|x| x.0 == e && x.1 == i);
            seeds.extend(hits.map(|x| (e, x.2)));
        }
        // Rust: `f(a)` returning `P::N` with `P` bound by argument `i` is `a`'s type's `N`; an
        // `Option<P::N>` too (shortcut: `.unwrap()` passes it through, a bare use is typed as well).
        // ExprType(e, x) <- Flag(4), Need(e), ECallFree(e, m), RustProj(m, i, n), EArg(e, i, a),
        //     ExprType(a, t), AssocTy(head(t), _, n, x).
        for &(_, i, n) in inp.rust_proj.iter().filter(|p| p.0 == mm && k.trait_supers) {
            proj_arg.extend(get(&e_arg, (e, i)).map(|a| (a, (e, n))));
        }
        // `Foo()` constructs in Python, Kotlin, Swift, Scala.
        // ExprType(e, m) <- Need(e), ECallFree(e, m), TypeDecl(m).
        if set(&type_decl, mm) {
            seeds.push((e, mm));
        }
        // C++, Dart: a bare call in a method is `this->m()`, the class's own or inherited method.
        // ExprType(e, r) <- Flag(5 | dart), Need(e), ECallFree(e, m), EAt(e, s, _), SymOwner(s, o),
        //     MethodOf(o, m, r, _), (!r.is_empty()).
        // Java, C#: the same; with none, a method of a type of the file (an outer class's).
        // ExprType(e, r) <- Flag(nominal), Need(e), ECallFree(e, m), EAt(e, s, _), SymOwner(s, o),
        //     !MethodOf(o, m, _, _), EFile(e, fi), TypeIn(fi, t), Method(t, m, r, _), (!r.is_empty()).
        if (k.cxx || k.nominal || k.dart)
            && let Some(&(s, _)) = e_at.get(&e)
        {
            let before = seeds.len();
            let argc = inp.e_argc.get(&e);
            for ow in owner_of(s) {
                let rs = (method_of.iter()).filter(|&&(t, m2, r, s2)| {
                    t == ow && m2 == mm && r != k.empty && takes(s2, argc)
                });
                seeds.extend(rs.map(|&(_, _, r, _)| (e, r)));
            }
            if k.nominal
                && seeds.len() == before
                && let Some(&fi) = inp.e_file.get(e as usize)
            {
                let here = |t: Id| inp.type_in.contains(&(fi, t));
                let rs = (inp.method.iter()).filter(|&&(t, m2, r, s2)| {
                    m2 == mm && r != k.empty && here(t) && takes(s2, argc)
                });
                seeds.extend(rs.map(|&(_, _, r, _)| (e, r)));
            }
            // ... with none there, a static member the file imports (`import static p.T.m;`).
            // ExprType(e, r) <- Flag(nominal), Need(e), ECallFree(e, m), (none above), EFile(e, fi),
            //     ImportStatic(fi, m or "", t), Method(t, m, r, _), (!r.is_empty()).
            if k.nominal
                && seeds.len() == before
                && let Some(&fi) = inp.e_file.get(e as usize)
            {
                let imported = |t: Id| {
                    (inp.static_imp.iter())
                        .any(|&(f2, m2, t2)| f2 == fi && t2 == t && (m2 == mm || m2 == k.empty))
                };
                let rs = (inp.method.iter())
                    .filter(|&&(t, m2, r, _)| m2 == mm && r != k.empty && imported(t));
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
    let need_index: Relation<(Id, (Id, Id))> = Relation::from_iter(
        (need_call.iter())
            .filter(|(_, (_, mm))| k.index_methods.contains(mm))
            .copied(),
    );
    let need_made: Relation<(Id, Id)> = Relation::from_iter(
        (need_call.iter())
            .filter(|(b, (_, mm))| *mm == k.create && typed.contains(b))
            .map(|&(b, (e, _))| (b, e)),
    );
    let with_args: Relation<Id> = Relation::from_iter(
        (f.targ.iter())
            .filter(|((_, i), _)| *i == 0)
            .map(|((t, _), _)| *t),
    );
    let need_second: Relation<(Id, Id)> = Relation::from_iter(
        (need_field.iter())
            .filter(|(_, (_, fl))| *fl == k.second)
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
    // Java, C#: a type's arguments for an ancestor further up, through each supertype's own
    // (`Impl extends Mid<Post, Impl>`, `Mid<C, B> extends Top<C, B>`: `Top`'s `B` is `Impl`).
    // SuperArg(h, d2, i2, a) <- Flag(nominal), SuperArg(h, d, i, a), SuperArg(d, d2, i2, p),
    //     TypeParam(d, i, p).
    // SuperArg(h, d2, i2, x) <- Flag(nominal), SuperArg(h, d, _, _), SuperArg(d, d2, i2, x),
    //     !TypeParam(d, _, x).
    let mut super_args: Vec<(Id, Id, usize, Id)> = inp.super_arg.clone();
    if k.nominal {
        for _ in 0..8 {
            let mut more = Vec::new();
            for &(h, d, i, a) in &super_args {
                for &(_, d2, i2, x) in inp.super_arg.iter().filter(|t| t.0 == d) {
                    let param = inp.type_param.iter().find(|t| t.0 == d && t.2 == x);
                    let new = match param {
                        Some(&(_, j, _)) if j == i => Some((h, d2, i2, a)),
                        Some(_) => None,
                        None => Some((h, d2, i2, x)),
                    };
                    more.extend(new.filter(|n| !super_args.contains(n)));
                }
            }
            more.sort_unstable();
            more.dedup();
            if more.is_empty() {
                break;
            }
            super_args.extend(more);
        }
        // SuperArg(h, d2, i2, x) <- Flag(nominal), Sub(h, d), SuperArg(d, d2, i2, x),
        //     !TypeParam(d, _, x).    (`Low extends Mid`, `Mid extends Top<Post>`)
        let below: Vec<_> = (inp.super_arg.iter())
            .filter(|&&(d, _, _, x)| !inp.type_param.iter().any(|t| t.0 == d && t.2 == x))
            .flat_map(|&(d, d2, i2, x)| get(&sub_by_s, d).map(move |h| (h, d2, i2, x)))
            .collect();
        super_args.extend(below);
        // SuperArg(h, d, i, b) instead of SuperArg(h, d, i, p) <- ParamBound(h, p, b).
        let bounds: HashMap<(Id, Id), Id> = inp
            .param_bound
            .iter()
            .map(|&(h, p, b)| ((h, p), b))
            .collect();
        for (h, _, _, a) in &mut super_args {
            *a = bounds.get(&(*h, *a)).copied().unwrap_or(*a);
        }
        super_args.sort_unstable();
        super_args.dedup();
    }
    let super_arg: Relation<((Id, Id, usize), Id)> =
        Relation::from_iter(super_args.iter().map(|&(t, s, i, a)| ((t, s, i), a)));
    let alias: Relation<(Id, Id)> = Relation::from_iter(inp.alias.iter().copied());

    let need_cb: Relation<(Id, (Id, Id, usize, usize))> = Relation::from_iter(
        (inp.e_cb.iter())
            .filter(|(e, ..)| needed(e))
            .map(|&(e, b, mm, i, j)| (b, (e, mm, i, j))),
    );
    let method_sym: ByPair<Id> =
        Relation::from_iter(method_of.iter().map(|&(h, mm, _, s)| ((h, mm), s)));
    // Rust: `Self::N` is no type of its own (`head` would read a repository type named `N`).
    let self_heads: Relation<Id> = Relation::from_iter(
        (f.self_head.iter().map(|&(t, ())| t)).chain(f.self_proj.iter().map(|&(t, _)| t)),
    );
    // Rust: a type's `Iterator::Item`, else its `IntoIterator::Item`.
    let item_of: Relation<(Id, Id)> = Relation::from_iter(
        (inp.item_ty.iter())
            .filter(|&&(x, _, iter)| iter || !inp.item_ty.iter().any(|&(y, _, i2)| y == x && i2))
            .map(|&(x, t, _)| (x, t)),
    );
    let index_of: Relation<(Id, Id)> = Relation::from_iter(inp.index_ty.iter().copied());
    let elem_keys: Relation<Id> = Relation::from_iter(f.elem.iter().map(|&(t, _)| t));
    let pass_m: Relation<(Id, ())> = Relation::from_iter(k.passthrough.iter().map(|&m| (m, ())));
    // Rust: what a repository type collects is not a list of that type.
    let ret_keys: Relation<(Id, Id)> =
        Relation::from_iter((method_ret.iter().map(|&(key, _)| key)).chain(
            (inp.type_decl.iter().filter(|_| k.trait_supers)).map(|&h| (h, k.collect_elems)),
        ));
    let assoc_ty: Relation<((Id, Id), Id)> =
        Relation::from_iter(inp.assoc_ty.iter().map(|&(x, _, n, t)| ((x, n), t)));
    // Dart: types of a declared type, whose members are its own; outside ones of two type
    // arguments (a map's key and value).
    let declared_t: Relation<Id> = Relation::from_iter(
        (f.head.iter())
            .filter(|&&(_, h)| set(&type_decl, h))
            .map(|&(t, _)| t),
    );
    // C++: `a[i]` of an array or pointer, whose declared type is written without `[]` and `*`, and
    // `it.value()` of an iterator, which reads as its element, give the type itself, unless the
    // type or an outside one above it may have that member.
    // OwnElem((t, m)) <- Flag(cxx), IndexMethod(m), TypeDecl(head(t)), !Elem(t, _),
    //     !Method(head(t), m, _, _), !(SubOf(head(t), s), (Method(s, m, _, _) or !TypeDecl(s))).
    let own_elem: Relation<((Id, Id), ())> = Relation::from_iter(
        (f.head.iter().filter(|_| k.cxx))
            .filter(|&&(t, h)| set(&type_decl, h) && !set(&elem_keys, t))
            .flat_map(|&(t, h)| {
                let mut up = vec![h];
                let mut i = 0;
                while let Some(&x) = up.get(i) {
                    i += 1;
                    let more: Vec<Id> = get(&supers, x).filter(|s| !up.contains(s)).collect();
                    up.extend(more);
                }
                let own = |mm| {
                    let mm = if mm == k.index_pointer { k.index } else { mm };
                    (up.iter()).all(|&s| set(&type_decl, s) && !set(&defines, (s, mm)))
                };
                let ms = k.index_methods.iter().copied().filter(|&mm| own(mm));
                ms.map(|mm| ((t, mm), ())).collect::<Vec<_>>()
            }),
    );
    let own_second: Relation<Id> = Relation::from_iter(
        (f.head.iter())
            .filter(|&&(_, h)| k.cxx && get(&field_t, (h, k.second)).next().is_some())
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
    // Java, C#: a generic method's own type parameter is what its argument is (JLS 18.5.1, by the
    // first argument typed by it), or the type argument the call writes.
    // TpArg(x, e, p) <- Flag(nominal), Need(e), (ECall(e, _, m) or ECallFree(e, m) or ECb(e, _, m, ..)
    //     or ECbFree(e, m, ..)), MethTp(m, p, j, _), EArg(e, j, x).
    // Env(e, p, t) <- Flag(nominal), Need(e), (the call e of m), MethTp(m, p, _, i), ETyArg(e, i, t).
    // shortcut: the method is found by name; a same-named method without the type parameter
    // gets the binding too (it types nothing unless a type of the parameter's name shows up).
    let mut tp_arg: Vec<(Id, (Id, Id))> = Vec::new();
    let mut env_seed: Vec<((Id, Id), Id)> = Vec::new();
    if k.nominal && !inp.meth_tp.is_empty() {
        let named = (inp.e_call.iter().map(|&(e, _, mm)| (e, mm)))
            .chain(inp.e_call_free.iter().copied())
            .chain(inp.e_cb.iter().map(|&(e, _, mm, ..)| (e, mm)))
            .chain(inp.e_cb_free.iter().map(|&(e, mm, ..)| (e, mm)));
        for (e, mm) in named.filter(|(e, _)| needed(e)) {
            for &(_, p, j, i) in inp.meth_tp.iter().filter(|t| t.0 == mm) {
                tp_arg.extend(get(&e_arg, (e, j)).map(|x| (x, (e, p))));
                let written = inp.e_targ.iter().filter(|t| t.0 == e && t.1 == i);
                env_seed.extend(written.filter(|_| j == usize::MAX).map(|t| ((e, p), t.2)));
            }
        }
    }
    // An inherited member's type names its declaring type's parameters: they are the arguments the
    // reading type gives that supertype (`fld`, `get()` of `Base<T>` in a `Sub extends Base<Item>`).
    // FieldEnv(h, f, p, a) <- Flag(nominal), Own(d, f), Sub(h, d), !HiddenField(h, d, f),
    //     TypeParam(d, i, p), SuperArg(h, d, i, a).
    // FieldTp(d, f, i, p) <- Flag(nominal), Own(d, f), TypeParam(d, i, p).
    // Env(e, p, a) <- Need(e), HasField(e), EName(e, f), EAt(e, s, _), SymOwner(s, h),
    //     FieldEnv(h, f, p, a).
    // Env(e, p, a) <- Flag(nominal), Need(e), ECallFree(e, m), EAt(e, s, _), SymOwner(s, h),
    //     MethodOf(h, m, _, s2), SymOwner(s2, d), TypeParam(d, i, p), SuperArg(h, d, i, a).
    // Java, C#: the types around a nested one, the nearest first.
    let mut outers: HashMap<Id, Vec<Id>> = HashMap::new();
    for &(t, o) in &inp.type_outer {
        outers.entry(t).or_default().push(o);
    }
    for os in outers.values_mut() {
        os.sort_unstable_by_key(|o| {
            std::cmp::Reverse(inp.type_outer.iter().filter(|x| x.0 == *o).count())
        });
    }
    let (mut field_env, mut field_own_tp) = (Vec::new(), Vec::new());
    if k.nominal {
        for &(d, fl) in &own_field {
            for (i, p) in get(&type_param_by_t, d) {
                field_own_tp.push(((d, fl), (i, p)));
                for h in get(&sub_by_s, d).filter(|&h| !hidden_field(h, d, fl)) {
                    field_env.extend(get(&super_arg, (h, d, i)).map(|a| ((h, fl), (p, a))));
                }
            }
        }
    }
    let field_env: ByPair<(Id, Id)> = Relation::from_vec(field_env);
    let field_own_tp: ByPair<(usize, Id)> = Relation::from_vec(field_own_tp);
    if k.nominal {
        // The class around the read that has the member: its own, else the nearest outer one.
        let holder = |e: Id, has: &dyn Fn(Id) -> bool| {
            let own = (e_at.get(&e).into_iter()).flat_map(|&(s, _)| owner_of(s));
            own.filter_map(|h| {
                let around = outers.get(&h).into_iter().flatten().copied();
                std::iter::once(h).chain(around).find(|&o| has(o))
            })
            .collect::<Vec<_>>()
        };
        let has_fl = |o: Id, fl: Id| {
            own_field.contains(&(o, fl)) || get(&sub, o).any(|s| own_field.contains(&(s, fl)))
        };
        for &(e, n) in (inp.e_name.iter()).filter(|(e, _)| needed(e) && set(&has_field, *e)) {
            for h in holder(e, &|o| has_fl(o, n)) {
                env_seed.extend(get(&field_env, (h, n)).map(|(p, a)| ((e, p), a)));
            }
        }
        for &(e, mm) in inp.e_call_free.iter().filter(|(e, _)| needed(e)) {
            for h in holder(e, &|o| get(&method_sym, (o, mm)).next().is_some()) {
                for d in get(&method_sym, (h, mm)).flat_map(owner_of) {
                    for (i, p) in get(&type_param_by_t, d) {
                        env_seed.extend(get(&super_arg, (h, d, i)).map(|a| ((e, p), a)));
                    }
                }
            }
        }
    }
    let tp_arg = Relation::from_vec(tp_arg);
    // What reads a value through `b`: a call on it, a field of it, a name bound to it.
    let need_up: Relation<(Id, Id)> = Relation::from_iter(
        (need_call_e.iter().copied())
            .chain(need_field.iter().map(|&(b, (e, _))| (b, e)))
            .chain(need_bound.iter().copied())
            .chain(inp.e_cb.iter().map(|&(e, b, ..)| (b, e)))
            .chain(need_elem.iter().copied())
            .filter(|_| k.nominal),
    );
    let mut it = Iteration::new();
    let et = it.variable::<(Id, Id)>("expr_type");
    let env = it.variable::<((Id, Id), Id)>("type_param_binding");
    // Each method's owner's type parameters, by the method's `(r, s)`.
    let ret_tp_all: ByPair<(Id, usize, Id)> = Relation::from_iter(
        Relation::from_join(&rs_d, &type_param_by_t, |&d, &(r, s), &(i, p)| {
            ((r, s), (d, i, p))
        })
        .iter()
        .filter(|_| k.nominal)
        .copied(),
    );
    let env_tp_at = it.variable::<((Id, Id), (Id, usize, Id))>("owner_type_param_at");
    let env_tp_own = it.variable::<((Id, usize), (Id, Id))>("owner_type_param_own");
    let env_tp_t = it.variable::<(Id, (Id, Id, usize, Id))>("owner_type_param_by_type");
    let env_tp_sup = it.variable::<((Id, Id, usize), (Id, Id))>("owner_type_param_super");
    let wrapped_keys: Relation<Id> = Relation::from_iter(f.wrapped.iter().map(|&(t, _)| t));
    let need_cb0: Relation<(Id, Id)> = Relation::from_iter(
        (inp.e_cb.iter())
            .filter(|&&(e, _, _, _, j)| k.nominal && j == 0 && needed(&e))
            .map(|&(e, b, ..)| (b, e)),
    );
    let cb0_at = it.variable::<(Id, Id)>("lambda_on_type");
    let cb0_plain = it.variable::<(Id, Id)>("lambda_on_unwrapped_type");
    let cb0_lib = it.variable::<(Id, Id)>("lambda_on_library_type");
    let env_by_e = it.variable::<(Id, (Id, Id))>("type_param_binding_by_expr");
    let env_up = it.variable::<((Id, Id), Id)>("type_param_binding_read_through");
    // MayBeOn(e, o): the call e may be on a value of `o`. No, when it is read from a field, and
    // every field of the name is of an outside type or of one that is not `o`'s
    // (`all.get(0)` of a `List<T> all` beside a `T get()` of the repository's).
    let read_field: HashMap<Id, Id> = (inp.e_field.iter().map(|&(e, _, fl)| (e, fl)))
        .chain(
            inp.e_name
                .iter()
                .copied()
                .filter(|(e, _)| set(&has_field, *e)),
        )
        .filter(|_| k.nominal)
        .collect();
    let mut field_heads: HashMap<Id, HashSet<Id>> = HashMap::new();
    for &(_, fl, ft) in inp.field.iter().filter(|_| k.nominal) {
        field_heads.entry(fl).or_default().extend(get(&f.head, ft));
    }
    let any_param: HashSet<Id> = inp.type_param.iter().map(|&(.., p)| p).collect();
    let call_base: HashMap<Id, Id> = (inp.e_call.iter().filter(|_| k.nominal))
        .map(|&(e, b, _)| (e, b))
        .collect();
    let may_be_on = |e: Id, o: Id| {
        let heads = (call_base.get(&e).and_then(|b| read_field.get(b)))
            .and_then(|fl| field_heads.get(fl))
            .filter(|hs| !hs.is_empty());
        heads.is_none_or(|hs| {
            (hs.iter()).any(|&h| h == o || any_param.contains(&h) || set(&sub, (h, o)))
        })
    };
    let rebinds: Relation<(Id, Id)> = {
        let mut v: Vec<(Id, Id)> = Vec::new();
        if k.nominal {
            let calls = (inp.e_call.iter().map(|&(e, _, mm)| (e, mm)))
                .chain(inp.e_call_free.iter().copied())
                .filter(|(e, _)| needed(e));
            for (e, mm) in calls {
                v.extend(inp.meth_tp.iter().filter(|t| t.0 == mm).map(|t| (e, t.1)));
                for &(o, ..) in inp.method.iter().filter(|x| x.1 == mm) {
                    if get(&type_param_by_t, o).next().is_some() && may_be_on(e, o) {
                        v.extend(get(&type_param_by_t, o).map(|(_, p)| (e, p)));
                    }
                }
            }
        }
        Relation::from_vec(v)
    };
    let et_pair = it.variable::<((Id, Id), ())>("expr_type_pair");
    env.extend(env_seed);
    let et_by_t = it.variable::<(Id, Id)>("expr_type_by_type");
    let field_at = it.variable::<(Id, (Id, Id))>("field_of_type");
    let field_at_h = it.variable::<((Id, Id), (Id, Id))>("field_of_head");
    let field_tp_at = it.variable::<((Id, usize), Id)>("field_type_param");
    let field_v_at = it.variable::<(Id, Id)>("field_value");
    let tuple_by_t = it.variable::<((Id, Id), Id)>("field_of_tuple");
    // A declared wrapper's own `Field` rows say what its `0` is.
    let declared: HashSet<Id> = inp.type_decl.iter().copied().collect();
    let tuple: Relation<((Id, Id), Id)> = Relation::from_iter(
        (f.tuple.iter().copied())
            .filter(|&((t, _), _)| !get(&f.head, t).any(|h| declared.contains(&h))),
    );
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
    let ret_of_raw = it.variable::<((Id, Id), (Id, Id))>("ret_of_any_arity");
    let mut syms_of: HashMap<Id, Vec<Id>> = HashMap::new();
    for &(_, mm, _, s) in inp.method.iter().filter(|_| k.nominal) {
        syms_of.entry(mm).or_default().push(s);
    }
    let arity_bad: Relation<(Id, Id)> = Relation::from_iter(
        (inp.e_call.iter())
            .filter(|x| k.nominal && needed(&x.0))
            .flat_map(|&(e, _, mm)| {
                let argc = inp.e_argc.get(&e);
                (syms_of.get(&mm).into_iter().flatten())
                    .filter(move |&&s| !takes(s, argc))
                    .map(move |&s| (e, s))
            }),
    );
    let ret_of_r = it.variable::<(Id, (Id, Id))>("ret_of_by_return");
    let proj_arg = Relation::from_vec(proj_arg);
    let proj_arg_t = it.variable::<(Id, (Id, Id))>("rust_proj_arg_type");
    let proj_arg_h = it.variable::<((Id, Id), Id)>("rust_proj_arg_head");
    let no_elem_at = it.variable::<(Id, Id)>("item_of_type");
    let item_h = it.variable::<(Id, Id)>("item_of_head");
    let pass_own = it.variable::<(Id, (Id, Id))>("passthrough_without_own_method");
    let pass_at = it.variable::<(Id, Id)>("passthrough_on_type");
    let proj_at = it.variable::<(Id, (Id, Id))>("self_proj_receiver");
    let proj_t = it.variable::<((Id, Id), Id)>("self_proj_by_type");
    let proj_h = it.variable::<((Id, Id), Id)>("self_proj_by_head");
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
    let made_at = it.variable::<(Id, Id)>("create_at_type");
    let index_at = it.variable::<((Id, Id), Id)>("index_at_type");
    let second_at = it.variable::<(Id, Id)>("second_of_type");
    let bare_ret = it.variable::<(Id, (Id, Id))>("returns_a_bare_type");
    let same_at = it.variable::<((Id, Id), Id)>("returns_its_template");
    let pair_at = it.variable::<(Id, (Id, usize))>("pair_callback_on_type");
    let pair_arg = it.variable::<((Id, usize), Id)>("pair_callback_type_arg");
    // (C# is typed after the loop, by `terms`.)
    et.extend(seeds.into_iter().filter(|_| !k.csharp));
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
        // Rust: `t.i` of a tuple type `(T0, .., Tn)` is `Ti`.
        // ExprType(e, ti) <- Flag(trait_supers), Need(e), EField(e, b, i), ExprType(b, t), Tuple(t, i, ti).
        if k.trait_supers {
            tuple_by_t.from_map(&field_at, |&(t, (e, fl))| ((t, fl), e));
            et.from_join(&tuple_by_t, &tuple, |_, &e, &ti| (e, ti));
        }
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
        // Java, C#: a lambda of a wrapper takes the value it holds, itself generic or not.
        // ExprType(e, v) <- Flag(nominal), Need(e), EElem(e, b), ExprType(b, t), Wrapped(t, v).
        if k.nominal {
            et.from_join(&elem_at, &f.wrapped, |_, &e, &v| (e, v));
        }
        // Java, C#: the facts write a lambda's parameter as an element of what the lambda is
        // mapped over; of a wrapper's value (`Optional<User>` reads as `User`) it is the value.
        // ExprType(e, t) <- Flag(nominal), Need(e), EElem(e, b), ExprType(b, t), !Elem(t, _).
        // shortcut: a repository type that is `Iterable` gives itself, not its element.
        if k.nominal {
            et.from_antijoin(&elem_at, &elem_keys, |&t, &e| (e, t));
        }
        // Rust: an element of a type with an `Iterator` / `IntoIterator` impl is its `Item`.
        // ExprType(e, it) <- Flag(4), Need(e), EElem(e, b), ExprType(b, t), !Elem(t, _),
        //     AssocTy(head(t), "Iterator", "Item", it).
        // ExprType(e, it) <- Flag(4), Need(e), EElem(e, b), ExprType(b, t), !Elem(t, _),
        //     !AssocTy(head(t), "Iterator", "Item", _), AssocTy(head(t), "IntoIterator", "Item", it).
        if k.trait_supers {
            no_elem_at.from_antijoin(&elem_at, &elem_keys, |&t, &e| (t, e));
            item_h.from_join(&no_elem_at, &f.head, |_, &e, &h| (h, e));
            et.from_join(&item_h, &item_of, |_, &e, &it| (e, it));
            // Rust: `l[i]` of a type with an `Index` impl is its `Output`.
            // ExprType(e, o) <- Flag(4), Need(e), EElem(e, b), ExprType(b, t), !Elem(t, _),
            //     AssocTy(head(t), "Index", "Output", o).
            et.from_join(&item_h, &index_of, |_, &e, &o| (e, o));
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
        // A type's own method wins over the passthrough guess (Rust: `Orders.into_iter`).
        // ExprType(e, t) <- Need(e), ECall(e, b, m), Passthrough(m), ExprType(b, t),
        //     !(Flag(4), MethodOf(head(t), m, r, _), (!r.is_empty())).
        // Java, C#: the session's table of library methods that keep the element type, on a
        // wrapper (`Optional<User>`) or a type the repository does not declare; a repository
        // type has only its own methods.
        // ExprType(e, t) <- Flag(nominal), Need(e), ECall(e, b, m), Passthrough(m), ExprType(b, t),
        //     !MethodOf(head(t), m, r, _), (Wrapped(t, _) or !TypeDecl(head(t))).
        match (k.trait_supers, k.nominal) {
            (true, _) => {
                pass_own.from_antijoin(&call_at_h, &ret_keys, |&(_, mm), &(e, t)| (mm, (e, t)));
                et.from_join(&pass_own, &pass_m, |_, &(e, t), _| (e, t));
            }
            (_, true) => {
                pass_own.from_antijoin(&call_at_h, &ret_keys, |&(_, mm), &(e, t)| (mm, (e, t)));
                pass_at.from_join(&pass_own, &pass_m, |_, &(e, t), _| (t, e));
                et.from_join(&pass_at, &f.wrapped, |&t, &e, _| (e, t));
                et.from_antijoin(&pass_at, &declared_t, |&t, &e| (e, t));
            }
            _ => et.from_join(&et, &need_pass, |_, &t, &e| (e, t)),
        }
        // ExprType(e, t) <- Need(e), ECallFree(e, m), RetVal(m, s, v), !SymOwner(s, _),
        //     ExprType(v, t).
        et.from_join(&et, &need_free_ret, |_, &t, &e| (e, t));
        // Method returns: `Self` is the receiver, a type parameter the receiver's argument for it
        // (or the subtype's argument for an inherited method), else the parameter's bound.
        // RetOf(e, t, r, s) <- Need(e), ECall(e, b, m), ExprType(b, t), let h = head(t),
        //     MethodOf(h, m, r, s), (!r.is_empty()).
        call_at.from_join(&et, &need_call, |_, &t, &(e, mm)| (t, (e, mm)));
        call_at_h.from_join(&call_at, &f.head, |&t, &(e, mm), &h| ((h, mm), (e, t)));
        // Java, C#: only a method that can take the call's arguments (an inherited overload of
        // another arity is another method).
        // RetOf(e, t, r, s) additionally needs !(Flag(nominal), EArgc(e, n), Arity(s, ..), !Takes(s, n)).
        ret_of_raw.from_join(&call_at_h, &method_ret, |_, &(e, t), &(r, s)| {
            ((e, s), (r, t))
        });
        ret_of.from_antijoin(&ret_of_raw, &arity_bad, |&(e, s), &(r, t)| ((r, s), (e, t)));
        ret_of_r.from_map(&ret_of, |&((r, _), (e, t))| (r, (e, t)));
        // ExprType(e, r) <- RetOf(e, _, r, _), (head(r) != "Self").
        et.from_antijoin(&ret_of_r, &self_heads, |&r, &(e, _)| (e, r));
        // ExprType(e, t) <- RetOf(e, t, r, _), (head(r) == "Self").
        et.from_join(&ret_of_r, &f.self_head, |_, &(e, t), _| (e, t));
        // Rust: `Self::N` is the receiver's `N`: a bound's `Tr<N = X>`, else its impl's `type N`.
        // ExprType(e, x) <- Flag(trait_supers), RetOf(e, t, r, _), SelfProj(r, n), Assoc(t, n, x).
        // ExprType(e, x) <- Flag(trait_supers), RetOf(e, t, r, _), SelfProj(r, n),
        //     AssocTy(head(t), _, n, x).
        if k.trait_supers {
            proj_arg_t.from_join(&et, &proj_arg, |_, &t, &(e, n)| (t, (e, n)));
            proj_arg_h.from_join(&proj_arg_t, &f.head, |_, &(e, n), &h| ((h, n), e));
            et.from_join(&proj_arg_h, &assoc_ty, |_, &e, &x| (e, x));
            proj_at.from_join(&ret_of_r, &f.self_proj, |_, &(e, t), &n| (t, (e, n)));
            proj_t.from_map(&proj_at, |&(t, (e, n))| ((t, n), e));
            et.from_join(&proj_t, &f.assoc, |_, &e, &x| (e, x));
            proj_h.from_join(&proj_at, &f.head, |_, &(e, n), &h| ((h, n), e));
            et.from_join(&proj_h, &assoc_ty, |_, &e, &x| (e, x));
        }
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
        // C++: `QSharedPointer<Db>::create()` of an outside template is one; `it->second` of a
        // map's iterator or a pair, which has the map's or the pair's type here, is its value.
        // ExprType(e, t) <- Flag(5), Need(e), ECall(e, b, "create"), ExprType(b, t),
        //     (!TypeDecl(head(t)) or Wrapper(t, _)).
        // ExprType(e, t) <- Flag(5), Need(e), EField(e, b, "second"), ExprType(b, t),
        //     !FieldT(head(t), "second", _).
        // A template's method that gives the template (`static Ptr<T> create()`, whose result
        // the extractor writes as a bare `Ptr`) keeps the receiver's arguments.
        // ExprType(e, t) <- Flag(5), RetOf(e, t, r, _), (head(r) == head(t)), !Targ(r, 0, _).
        if k.cxx {
            bare_ret.from_antijoin(&ret_of_r, &with_args, |&r, &p| (r, p));
            same_at.from_join(&bare_ret, &f.head, |_, &(e, t), &h| ((t, h), e));
            et.from_join(&same_at, &f.head_pair, |&(t, _), &e, _| (e, t));
            index_at.from_join(&et, &need_index, |_, &t, &(e, mm)| ((t, mm), e));
            et.from_join(&index_at, &own_elem, |&(t, _), &e, _| (e, t));
            made_at.from_join(&et, &need_made, |_, &t, &e| (t, e));
            et.from_antijoin(&made_at, &declared_t, |&t, &e| (e, t));
            et.from_join(&made_at, &f.wrapper, |&t, &e, _| (e, t));
            second_at.from_join(&et, &need_second, |_, &t, &e| (t, e));
            et.from_antijoin(&second_at, &own_second, |&t, &e| (e, t));
        }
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
        // Java, C#: a value typed by a method's type parameter is of the type the call binds it
        // to, also read through the call's result (`b.map(new C2()).get()`).
        // Env(e, p, a) <- TpArg(x, e, p), ExprType(x, a).
        // Env(e2, p, a) <- Env(e, p, a), (e2 reads through e), !Rebinds(e2, p).
        // Rebinds(e, p) <- (the call e of m), (MethTp(m, p, _, _) or (Method(o, m, _, _),
        //     TypeParam(o, _, p))).    (a call binds its own method's and owner's parameters)
        // ExprType(e, a) <- ExprType(e, p), Env(e, p, a).
        if k.nominal {
            // A method's owner's type parameters are the receiver's arguments for them
            // (`List<T>` of `findAll()` on a `JpaRepository<User, Long>`: `T` is `User`).
            // Env(e, p, a) <- RetOf(e, t, _, s), SymOwner(s, d), TypeParam(d, i, p),
            //     (head(t) == d), let Some(a) = targ(t, i).
            // Env(e, p, a) <- RetOf(e, t, _, s), SymOwner(s, d), TypeParam(d, i, p),
            //     let h = head(t), SuperArg(h, d, i, a).
            env_tp_at.from_join(&ret_of, &ret_tp_all, |_, &(e, t), &(d, i, p)| {
                ((t, d), (e, i, p))
            });
            env_tp_own.from_join(&env_tp_at, &f.head_pair, |&(t, _), &(e, i, p), _| {
                ((t, i), (e, p))
            });
            // Env(e, p, a) <- Need(e), EField(e, b, f), ExprType(b, t), let h = head(t),
            //     FieldEnv(h, f, p, a).
            // Env(e, p, a) <- Need(e), EField(e, b, f), ExprType(b, t), let h = head(t),
            //     FieldTp(h, f, i, p), let Some(a) = targ(t, i).
            env.from_join(&field_at_h, &field_env, |_, &(e, _), &(p, a)| ((e, p), a));
            env_tp_own.from_join(&field_at_h, &field_own_tp, |_, &(e, t), &(i, p)| {
                ((t, i), (e, p))
            });
            env.from_join(&env_tp_own, &f.targ, |_, &ep, &a| (ep, a));
            env_tp_t.from_map(&env_tp_at, |&((t, d), (e, i, p))| (t, (e, d, i, p)));
            env_tp_sup.from_join(&env_tp_t, &f.head, |_, &(e, d, i, p), &h| {
                ((h, d, i), (e, p))
            });
            env.from_join(&env_tp_sup, &super_arg, |_, &ep, &a| (ep, a));
            // A lambda passed to a library method takes what the receiver holds: a wrapper's
            // value (`Optional<User>`), an outside collection's element.
            // ExprType(e, x) <- ECb(e, b, _, _, 0), ExprType(b, t), Wrapped(t, x).
            // ExprType(e, el) <- ECb(e, b, _, _, 0), ExprType(b, t), !Wrapped(t, _),
            //     !TypeDecl(head(t)), let Some(el) = elem(t).
            cb0_at.from_join(&et, &need_cb0, |_, &t, &e| (t, e));
            et.from_join(&cb0_at, &f.wrapped, |_, &e, &x| (e, x));
            cb0_plain.from_antijoin(&cb0_at, &wrapped_keys, |&t, &e| (t, e));
            cb0_lib.from_antijoin(&cb0_plain, &declared_t, |&t, &e| (t, e));
            et.from_join(&cb0_lib, &f.elem, |_, &e, &el| (e, el));
            env.from_join(&et, &tp_arg, |_, &a, &(e, p)| ((e, p), a));
            env_by_e.from_map(&env, |&((e, p), a)| (e, (p, a)));
            env_up.from_join(&env_by_e, &need_up, |_, &(p, a), &e2| ((e2, p), a));
            env.from_antijoin(&env_up, &rebinds, |&ep, &a| (ep, a));
            // ... by the type's head: `Optional<T>` (a wrapper `head` sees through) too.
            // ExprType(e, a) <- ExprType(e, t), let p = head(t), Env(e, p, a).
            et_pair.from_join(&et_by_t, &f.head, |_, &e, &h| ((e, h), ()));
            et.from_join(&et_pair, &env, |&(e, _), _, &a| (e, a));
        }
        // Java, C#: the facts drop an index (`grid[0][0].m()` has the receiver `grid`): a value of
        // an array type is read as its element too.
        // ExprType(e, el) <- Flag(nominal), ExprType(e, t), Array(t, el).
        if k.nominal {
            et.from_join(&et_by_t, &f.array, |_, &e, &el| (e, el));
        }
        alias_at.from_join(&et_by_t, &f.head, |_, &e, &h| (h, e));
        et.from_join(&alias_at, &alias, |_, &e, &a| (e, a));
    }
    let expr_type: Relation<(Id, Id)> = et.complete();
    // C#: typed expression by expression instead (`terms`).
    let fresh;
    // C#: the types of a call's arguments; the rows only `terms` can tell, and what binds them.
    let mut arg_types: HashMap<Id, Vec<Option<String>>> = HashMap::new();
    let mut bound_rows: Vec<(Id, u8, Id)> = Vec::new();
    let mut by: HashMap<Id, By> = HashMap::new();
    let mut objects: HashSet<Id> = HashSet::new();
    let mut unsure: HashSet<Id> = HashSet::new();
    let mut elements: HashSet<Id> = HashSet::new();
    let operator = (strs.strs.get(m as usize))
        .is_some_and(|n| matches!(n.as_ref(), "op_Implicit" | "op_Explicit"));
    let (expr_type, f) = match k.csharp {
        true => {
            let (typed, open, els) = {
                let scope = Scope {
                    bound: &bound,
                    has_local: &|e| set(&has_local, e),
                    params: &|s, n| {
                        let ts = || get(&param_by_sn, (s, n)).collect();
                        set(&param_name, ((s, n), ())).then(ts)
                    },
                    type_name: &|e, n| {
                        Some(ty_name(e, n)).filter(|&t| bare_name(e) && is_type_name(t))
                    },
                };
                let mut terms = Terms::new(strs, inp, scope);
                let exprs: HashMap<Id, Id> = inp.call_expr.iter().copied().collect();
                for (&c, &x) in &exprs {
                    arg_types.insert(c, terms.arg_texts(x));
                }
                for (c, e, x) in
                    (inp.call_recv.iter()).filter_map(|&(c, e)| Some((c, e, *exprs.get(&c)?)))
                {
                    let judge = |s: Id| fits(c, s, arg_types.get(&c).map_or(&[], Vec::as_slice));
                    let space = inp.call_space.get(&c).map_or("", String::as_str);
                    if let Some((l, t, b)) = terms.bind((x, e, m), k, space, &judge) {
                        bound_rows.push((c, l, t));
                        by.insert(c, b);
                    }
                }
                let named: HashMap<Id, Id> = (inp.call_recv.iter())
                    .map(|&(c, e)| (e, name_of_call(c)))
                    .collect();
                let typed = (need.iter())
                    .flat_map(|&e| terms.shown(e, named.get(&e).copied().unwrap_or(m)))
                    .collect::<Vec<_>>();
                (typed, terms.unsure, terms.elements)
            };
            objects = (strs.ids.iter())
                .filter(|(t, _)| {
                    let n = t.split('@').next().unwrap_or(t);
                    matches!(n, "object" | "Object")
                })
                .map(|(_, &i)| i)
                .collect();
            unsure = open;
            elements = els;
            fresh = Funcs::new(strs, false, k.trait_supers);
            (Relation::from_vec(typed), &fresh)
        }
        false => (expr_type, f),
    };
    let fits = |c: Id, s: Id| fits(c, s, arg_types.get(&c).map_or(&[], Vec::as_slice));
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
    // C++: what an outside template gives may be its argument (`v.begin()` of `vector<Db>`): not
    // so for one of no repository type.
    // Rust: what a `Vec<_>` gives is not told either.
    // OutsideOnly(t) <- !(Flag(5), Targ(t, _, a), TypeDecl(head(a))),
    //     !(Flag(4), Targ(t, _, a), (head(a) == "_")).
    let untold = |h: Id| k.trait_supers && strs.strs.get(h as usize).is_some_and(|s| s == "_");
    let own = |h: Id| untold(h) || k.cxx && set(&type_decl, h);
    let holds_own = |b: Id| {
        (k.cxx || k.trait_supers)
            && get(&expr_type, b)
                .any(|t| (0..4).any(|i| get(&f.targ, (t, i)).any(|a| get(&f.head, a).any(own))))
    };
    let undeclared_head = |b: Id| get(&expr_head, b).any(|h| !set(&type_decl, h)) && !holds_own(b);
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
    // Java, C#: a type no loaded file declares may be the package's own (its result stays a
    // receiver of unknown type, counted as the matcher counts it); it is an outside type
    // when the file imports its name, the homes pin it outside, or it is `java.lang`'s.
    // Outside(b) <- Flag(nominal), ExprType(b, t), let h = head(t), !TypeDecl(h),
    //     (Builtin(h) or LibPin(h) or (EAt(b, s, _), SymTop(s, top), ImportIn(top, h))).
    let nominal_outside = |b: Id| {
        let top = e_at
            .get(&b)
            .map(|&(s, _)| get(&sym_top, s).next().unwrap_or(s));
        get(&expr_head, b).any(|h| {
            !set(&type_decl, h)
                && (k.builtin.contains(&h)
                    || k.lib_heads.contains(&h)
                    || top.is_some_and(|t| import_in.contains(&(t, h))))
        })
    };
    let outside_base = |b: Id| match k.nominal {
        true => nominal_outside(b),
        false => undeclared_head(b),
    };
    // Ext(e) <- Need(e), ECall(e, b, _), ExprType(b, t), let h = head(t), !TypeDecl(h).
    for &(e, b, _) in inp.e_call.iter().filter(|(e, _, _)| needed(e)) {
        if outside_base(b) {
            ext_seed.push((e, ()));
        }
    }
    // Java, C#: a bare call of a static member the file imports from an outside type
    // (`assertThat(x)` of `import static com.google.common.truth.Truth.assertThat;`).
    // Ext(e) <- Flag(nominal), Need(e), ECallFree(e, m), EFile(e, fi), ImportStatic(fi, m or "", t),
    //     !TypeDecl(t), !(TypeIn(fi, x), Method(x, m, _, _)).
    for &(e, mm) in (inp.e_call_free.iter()).filter(|(e, _)| k.nominal && needed(e)) {
        let Some(&fi) = inp.e_file.get(e as usize) else {
            continue;
        };
        let from_outside = (inp.static_imp.iter())
            .any(|&(f2, m2, t)| f2 == fi && (m2 == mm || m2 == k.empty) && !set(&type_decl, t));
        let own =
            (inp.method.iter()).any(|&(x, m2, _, _)| m2 == mm && inp.type_in.contains(&(fi, x)));
        if from_outside && !own {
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
            // Rust: a module's name is no value, so a receiver written like it is a local.
            false if k.trait_supers && !is_type_name(ty_name(e, n)) => false,
            false => imported(e, n) && !set(&type_decl, n) && !own_const.contains(&e),
        };
        if bare_name(e) && outside {
            ext_seed.push((e, ()));
        }
    }
    // Java, C#: a bare name that is no local, parameter, field or type, in a class with a
    // supertype no loaded file declares, may be a field that supertype gives it.
    // Ext(e) <- Flag(nominal), Need(e), EName(e, n), !HasLocal(e), !ParamHit(e), !HasField(e),
    //     (!is_type_name(n)), EAt(e, s, _), SymOwner(s, o), Sub(o, t), !TypeDecl(t).
    for &(e, n) in (inp.e_name.iter()).filter(|(e, _)| k.nominal && needed(e)) {
        if bare_name(e)
            && !is_type_name(ty_name(e, n))
            && let Some(&(s, _)) = e_at.get(&e)
            && owner_of(s).any(|ow| get(&sub, ow).any(|t| !set(&type_decl, t)))
        {
            ext_seed.push((e, ()));
        }
    }
    // Ext(e) <- Need(e), EField(e, b, _), ExprType(b, t), let h = head(t), !TypeDecl(h).
    for &(e, b, _) in inp.e_field.iter().filter(|(e, _, _)| needed(e)) {
        if outside_base(b) {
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
    // C++: `it.key()` is the iterator's own method; `it->run()` is its element's.
    // no RecvTy(c, _) <- DotCall(c), CallRecv(c, e), Bound(e, v), ECall(v, b, i), IterMethod(i),
    //     !(ExprType(b, t), Defines(head(t), i)).
    let iters: HashSet<Id> = (inp.e_call.iter())
        .filter(|(_, b, i)| {
            let mut heads = get(&expr_type, *b).flat_map(|t| get(&f.head, t));
            k.iter_methods.contains(i) && !heads.any(|h| set(&defines, (h, *i)))
        })
        .map(|&(v, ..)| v)
        .collect();
    let on_iter = |c, e| k.dot_calls.contains(&c) && get(&bound, e).any(|v| iters.contains(&v));
    let recv_by_e: Relation<(Id, Id)> = Relation::from_iter(
        (inp.call_recv.iter().filter(|&&(c, e)| !on_iter(c, e))).map(|&(c, e)| (e, c)),
    );
    let recv_t = Relation::from_join(&recv_by_e, &expr_type, |_, &c, &t| (t, c));
    let mut recv_ty: Vec<(Id, Id)> = Vec::new();
    // C++: `p->m()` on a repository's own smart pointer (a template with an `operator->`) calls
    // what it points to, read as its element. Without arguments (`this`, a plain class) it stays.
    // no RecvTy(c, h) <- !DotCall(c), CallRecv(c, e), ExprType(e, t), (h == head(t)),
    //     Targ(t, 0, _), Defines(h, "operator->").
    let recv_of: HashMap<Id, Id> = inp.call_recv.iter().copied().collect();
    let arrow = |c: Id, h: Id| {
        k.cxx
            && !k.dot_calls.contains(&c)
            && set(&defines, (h, k.arrow))
            && !set(&defines, (h, m))
            && recv_of.get(&c).is_some_and(|&e| {
                get(&expr_type, e).any(|t| set(&with_args, t) && get(&f.head, t).any(|x| x == h))
            })
    };
    for &(t, c) in recv_t.iter() {
        match get(&f.wrapper, t)
            .next()
            .filter(|_| k.own_clone || k.dot_calls.contains(&c))
        {
            Some(w) => recv_ty.push((c, w)),
            None => recv_ty.extend(
                get(&f.head, t)
                    .filter(|&h| h != k.empty && !arrow(c, h))
                    .map(|h| (c, h)),
            ),
        }
    }
    // Rust facts drop `v[i]` (`let g = &self.globs[i]`): a receiver typed as a collection may
    // be its element; a repository type's (`Match<&Glob>`) has its own methods.
    // RecvTy(c, h) <- Flag(only), CallRecv(c, e), ExprType(e, t), !TypeDecl(head(t)),
    //     let Some(el) = elem(t), let h = head(el), (!h.is_empty()).
    // Dart writes an element as one (`xs[i]`, `await f`, for-in): not so. Rust: a type name
    // (`Vec::<Order>::new()`) is no value to index.
    // RecvTy(c, h) <- Flag(only), CallRecv(c, e), !(Flag(4), TypeRef(e)), ExprType(e, t), ...
    let name_of: HashMap<Id, Id> = inp.e_name.iter().copied().collect();
    let type_ref =
        |e: Id| (name_of.get(&e)).is_some_and(|&n| bare_name(e) && is_type_name(ty_name(e, n)));
    let mut elem_guess: HashSet<(Id, Id)> = HashSet::new();
    // Java: a library collection read as its element (`queue.take().getLogo()` keeps the
    // queue's type), but for the collection's own methods (`orders.size()`).
    if k.only && !k.dart && !k.csharp {
        let rt = Relation::from_iter(
            (recv_t.iter().copied())
                .filter(|&(t, c)| !get(&f.head, t).any(|h| set(&type_decl, h) && !arrow(c, h)))
                .filter(|&(_, c)| !k.own_coll.contains(&name_of_call(c)))
                // C++: `v.value()` is the collection's own; only a variable filled from one
                // (`for (auto& x : v)`) may be its element.
                .filter(|&(_, c)| {
                    !k.dot_calls.contains(&c)
                        || recv_of
                            .get(&c)
                            .is_some_and(|&e| get(&bound, e).next().is_some())
                })
                // Rust: an implied site's receiver is written out.
                .filter(|&(_, c)| !k.trait_supers || !inp.implied.contains_key(&c))
                .filter(|&(_, c)| {
                    !k.trait_supers || !recv_of.get(&c).is_some_and(|&e| type_ref(e))
                }),
        );
        let re = Relation::from_join(&rt, &f.elem, |_, &c, &el| (el, c));
        let rh = Relation::from_join(&re, &f.head, |_, &c, &h| (c, h));
        let added: Vec<(Id, Id)> = rh.iter().copied().filter(|&(_, h)| h != k.empty).collect();
        if k.coll_own {
            let had: HashSet<(Id, Id)> = recv_ty.iter().copied().collect();
            elem_guess.extend(added.iter().copied().filter(|p| !had.contains(p)));
        }
        recv_ty.extend(added);
    }
    let call_in: Relation<(Id, Id)> = Relation::from_iter(inp.call_in.iter().copied());
    let defines_m = |t: Id| set(&defines, (t, m));
    // Dart: the extractor writes the implicit `this`; a bare call left is a function's.
    if k.implicit_this && o != k.empty && !k.dart {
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
    for &c in inp.crtp_call.iter().filter(|_| k.cxx) {
        let ds: Vec<Id> = get(&call_in, c).flat_map(|b| get(&crtp_of, b)).collect();
        if ds.is_empty() {
            crtp_open.push(c);
        }
        recv_ty.extend(ds.into_iter().map(|d| (c, d)));
    }
    // Rust: `Tr::m(x, ..)` with `Tr` a trait NAME (not a value: `s.name(o)` with `s: &dyn Tr`
    // passes `o` as an argument) runs `x.m(..)` through `Tr`: x's type REPLACES the trait as
    // receiver type (beside it, `Multi` would make every hit `probable`).
    // RecvTy(c, h) <- Flag(4), CallRecv(c, e), Ufcs(e, a), TypeRef(e), RecvTy(c, tr), TraitDef(tr),
    //     ExprType(a, t), let h = head(t), (!h.is_empty()).
    // !RecvTy(c, tr) <- (same body), !AssocFn(tr).
    // AssocFn(tr) <- (o == tr or Sub(tr, o)), Defines(o, m), !SelfStep(_, m, _) for every such o:
    //     `Parse::parse(&i)` has no receiver, so the trait stays the receiver type.
    // The trait is named, so no inherent method or overriding impl hides it: !Hidden(c).
    let mut ufcs_call: HashSet<Id> = HashSet::new();
    if k.trait_supers {
        let assoc_fn = |tr: Id| {
            let owners: Vec<Id> = std::iter::once(tr).chain(get(&sub, tr)).collect();
            owners.iter().any(|&o| set(&defines, (o, m)))
                && !inp
                    .self_step
                    .iter()
                    .any(|&(o, mm, _)| mm == m && owners.contains(&o))
        };
        // The traits to replace and the calls through them, found once: most sites here are plain
        // `Foo::new(x)`, tens of thousands of them.
        let traits: HashSet<Id> = (recv_ty.iter().map(|&(_, t)| t))
            .filter(|&t| set(&trait_def, t))
            .collect();
        let replaced: HashSet<Id> = traits.into_iter().filter(|&t| !assoc_fn(t)).collect();
        let through: HashSet<Id> = (recv_ty.iter())
            .filter(|(_, t)| replaced.contains(t))
            .map(|&(c, _)| c)
            .collect();
        let mut own: BTreeMap<Id, Vec<Id>> = BTreeMap::new();
        let names: HashMap<Id, Id> = inp.e_name.iter().copied().collect();
        for &(e, a) in inp.ufcs.iter() {
            let is_path = names
                .get(&e)
                .is_some_and(|&n| bare_name(e) && is_type_name(ty_name(e, n)));
            let heads: Vec<Id> = get(&expr_type, a)
                .flat_map(|t| get(&f.head, t))
                .filter(|&h| h != k.empty)
                .collect();
            if !is_path || heads.is_empty() {
                continue;
            }
            for c in get(&recv_by_e, e).filter(|c| through.contains(c)) {
                own.entry(c).or_default().extend(&heads);
            }
        }
        recv_ty.retain(|(c, t)| !(replaced.contains(t) && own.contains_key(c)));
        recv_ty.extend((own.iter()).flat_map(|(&c, hs)| hs.iter().map(move |&h| (c, h))));
        ufcs_call.extend(own.into_keys());
    }
    // Rust: user `Deref`. `Steps(x0, mem, call)`: the types noted on the way from `x0` to the
    // first that has `mem` (a method, or a field when `call` is false), and that owner (none:
    // the next type is not the repository's, so `mem` is probably std's).
    // shortcut: a method the outer type has from a derive or a std blanket impl is not seen
    // (`w.eq(..)`, `w.to_string()`): the passthrough names are kept out; one the Deref target
    // also has may be a wrong `exact`, otherwise it is a miss.
    let deref_to: HashMap<Id, Id> = inp.deref_to.iter().copied().collect();
    let fields: HashSet<(Id, Id)> = inp.field.iter().map(|&(t, fl, _)| (t, fl)).collect();
    let has = |t: Id, mem: Id, call: bool| match call {
        true => set(&defines, (t, mem)) || get(&sub, t).any(|s| set(&defines, (s, mem))),
        false => fields.contains(&(t, mem)),
    };
    let file_of: HashMap<Id, Id> = inp.call_file.iter().copied().collect();
    // The last flag: a blanket impl whose trait the call's file does not name was passed over.
    let deref_steps = |c: Id, x0: Id, mem: Id, call: bool| {
        if k.passthrough.contains(&mem) {
            return None;
        }
        let (mut noted, mut cur, mut passed) = (Vec::new(), x0, false);
        for _ in 0..8 {
            if has(cur, mem, call) {
                return Some((noted, Some(cur), passed));
            }
            // An unbounded blanket impl gives `cur` the method: no further `Deref` step, when the
            // call's file declares or imports its trait.
            // shortcut: a glob import brings no trait into scope here; the row stays probable.
            if call {
                for &(_, tr) in inp.for_every.iter().filter(|&&(mm, _)| mm == mem) {
                    let fi = file_of.get(&c);
                    if fi.is_some_and(|&fi| inp.trait_in.contains(&(fi, tr))) {
                        return None;
                    }
                    passed = true;
                }
            }
            noted.push(cur);
            let y = *deref_to.get(&cur)?;
            match get(&f.head, y).find(|&h| h != k.empty && set(&type_decl, h)) {
                Some(h) if !noted.contains(&h) => cur = h,
                Some(_) => return None,
                None => return Some((noted, None, passed)),
            }
        }
        None
    };
    // Rust: a receiver type without `m` is dereferenced (user `Deref`) to the first that has it.
    // RecvTy(c, y) <- Flag(4), CallRecv(c, _), !Implied(c, _), RecvTy'(c, x), !Has(x, m, call),
    //     Steps(x, m, call) = (_, y).      (and RecvTy'(c, x) is dropped)
    if k.trait_supers {
        let with_recv: HashSet<Id> = inp.call_recv.iter().map(|&(c, _)| c).collect();
        let mut kept = Vec::new();
        for e in recv_ty.iter_mut() {
            let (c, x) = *e;
            if !with_recv.contains(&c) || inp.implied.contains_key(&c) || has(x, m, true) {
                continue;
            }
            if let Some((_, Some(owner), passed)) = deref_steps(c, x, m, true) {
                e.1 = owner;
                // `impl<T: B> Tr for T` may give `x` its own `m` (`B` is not checked): both.
                let open = inp.for_all.iter().any(|&(_, mm)| mm == m);
                if open {
                    kept.push((c, x));
                }
                if open || passed || elem_guess.contains(&(c, x)) {
                    elem_guess.extend([(c, x), (c, owner)]);
                }
            }
        }
        recv_ty.extend(kept);
    }
    // Java, C# (JLS 15.12.1): a bare `m()` is a method of the innermost enclosing type that has a
    // member `m`, its own or inherited; else of a type whose static members the file imports;
    // with neither, `this.m()`.
    // RecvTy(c, t) <- Flag(nominal), Lex(c, ts, _), (t the first of ts with MethodOf(t, m, _, _)).
    // RecvTy(c, t) <- Flag(nominal), Lex(c, ts, is), !(t in ts, MethodOf(t, m, _, _)), (t in is),
    //     Method(t, m, _, _).
    // (A private method is a member of its own type only, JLS 8.4.8.)
    let named: HashSet<Id> = (inp.call_name.values().copied()).chain([m]).collect();
    let has_m: HashSet<(Id, Id)> = (method_of.iter())
        .filter(|&&(t, mm, _, s)| {
            named.contains(&mm) && (!inp.private_sym.contains(&s) || set(&defines, (t, mm)))
        })
        .map(|&(t, mm, ..)| (t, mm))
        .collect();
    let has_m = |c: Id, t: Id| has_m.contains(&(t, name_of_call(c)));
    for (c, encl, stat) in &inp.lex_bare {
        // A field asked for by its bare name is a member too.
        let field = |t: &&Id| k.types && get(&field_name, (**t, name_of_call(*c))).next().is_some();
        let own = (encl.iter().find(|&&t| has_m(*c, t))).or_else(|| encl.iter().find(field));
        let pick: Vec<Id> = match own {
            Some(&t) => vec![t],
            None => (stat.iter().copied()).filter(|&t| has_m(*c, t)).collect(),
        };
        if !pick.is_empty() {
            recv_ty.retain(|&(rc, _)| rc != *c);
            recv_ty.extend(pick.into_iter().map(|t| (*c, t)));
        }
    }
    // Java, C#: a type parameter nothing binds (`List<V>` in `Box<V>`, a raw `Map`) is no type.
    // Drop RecvTy(c, p) <- Flag(nominal), TypeParam(_, _, p), !TypeDecl(p).
    // Java: a parameter of the method or class around the call is at least its bound (`xs.get(0)`
    // of a `List<T>` in `<T extends Svc> void f(..)`); only probable, as `T` may be another's.
    // RecvTy(c, b), BlindCall(c) <- RecvTy(c, p), CallRecv(c, e), EAt(e, s, _), !(a type of c),
    //     (MethodBound(s, p, b) or SymOwner(s, t), (o in t + Outer(t)), ParamBound(o, p, b)).
    let mut blind_calls: HashSet<Id> = HashSet::new();
    if k.nominal {
        let mut params: HashSet<Id> = inp.type_param.iter().map(|&(.., p)| p).collect();
        params.extend(inp.method_bound.iter().map(|b| b.1));
        let is_param = |h: Id| params.contains(&h) && !set(&type_decl, h);
        let known = recv_ty.iter().filter(|r| set(&type_decl, r.1));
        let sure: HashSet<Id> = known.map(|r| r.0).collect();
        for (c, h) in recv_ty
            .iter_mut()
            .filter(|r| is_param(r.1) && !sure.contains(&r.0))
        {
            let Some(&(s, _)) = recv_of.get(c).and_then(|e| e_at.get(e)) else {
                continue;
            };
            let own = inp.method_bound.iter().find(|b| b.0 == s && b.1 == *h);
            let of_class = || {
                let around = owner_of(s).flat_map(|t| {
                    std::iter::once(t).chain(outers.get(&t).into_iter().flatten().copied())
                });
                let declares = |o: &Id| get(&type_param_by_t, *o).any(|(_, p)| p == *h);
                let o = around.into_iter().find(declares)?;
                (inp.param_bound.iter()).find(|b| b.0 == o && b.1 == *h)
            };
            if let Some(b) = own.or_else(of_class) {
                blind_calls.insert(*c);
                *h = get(&f.head, b.2).next().unwrap_or(b.2);
            }
        }
        // Another method's parameter stays: `client.get(..).map(..)` of a `<E> Mono<E> get(..)`.
        let of_class: HashSet<Id> = inp.type_param.iter().map(|&(.., p)| p).collect();
        recv_ty.retain(|(_, h)| !of_class.contains(h) || set(&type_decl, *h));
    }
    // Java, C#: a call on a receiver of unknown type, in a chain: when every method of the name in
    // the loaded files returns the one type, the next call is probably on it.
    // Blind(e, h) <- Flag(nominal), ECall(e, b, m), !ExprType(e, _), !ExprType(b, _),
    //     (Blind(b, x), MethodOf(x, m, r, _) or !Blind(b, _), Method(_, m, r, _)), let h = head(r),
    //     TypeDecl(h), (one such h).
    // RecvTy(c, h), BlindCall(c) <- Flag(nominal), CallRecv(c, e), !RecvTy(c, _), Blind(e, h).
    // (An exact row of such a call is only probable; one through the hierarchy stays.)
    if k.nominal {
        let untyped = |e: Id| get(&expr_type, e).next().is_none();
        let one_head = |rets: Vec<Id>| -> Option<Id> {
            let mut hs: Vec<Id> = (rets.into_iter().flat_map(|r| get(&f.head, r)))
                .filter(|&h| h != k.empty)
                .collect();
            hs.sort_unstable();
            hs.dedup();
            match hs.as_slice() {
                [h] if set(&type_decl, *h) => Some(*h),
                _ => None,
            }
        };
        let blind = |e0: Id| -> Option<Id> {
            // A name reads as the value it is bound to (`var op = index.prepare(x); op.m()`).
            let mut e0 = e0;
            while let Some(v) = get(&bound, e0).next().filter(|_| untyped(e0)) {
                e0 = v;
            }
            // The chain of calls below `e0` with no type, innermost last.
            let (mut chain, mut e) = (Vec::new(), e0);
            while let Some(&(_, b, mm)) =
                (inp.e_call.iter()).find(|x| x.0 == e && untyped(e) && chain.len() < 4)
            {
                chain.push(mm);
                e = b;
            }
            if chain.is_empty() || !untyped(e) {
                return None;
            }
            let mut on: Option<Id> = None;
            for &mm in chain.iter().rev() {
                let rets: Vec<Id> = match on {
                    Some(x) => (method_of.iter())
                        .filter(|&&(t, m2, r, _)| t == x && m2 == mm && r != k.empty)
                        .map(|&(_, _, r, _)| r)
                        .collect(),
                    None => (inp.method.iter())
                        .filter(|&&(_, m2, r, _)| m2 == mm && r != k.empty)
                        .map(|&(_, _, r, _)| r)
                        .collect(),
                };
                on = Some(one_head(rets)?);
            }
            on
        };
        let had: HashSet<Id> = recv_ty.iter().map(|&(c, _)| c).collect();
        for &(c, e) in inp.call_recv.iter().filter(|(c, _)| !had.contains(c)) {
            if let Some(h) = blind(e) {
                recv_ty.push((c, h));
                blind_calls.insert(c);
            }
        }
    }
    // Java, C#: of a receiver's several types (an intersection's bounds, a conditional's operands)
    // those without a member `m` are not the call's; a conditional has its operands' common
    // supertype (JLS 15.25: one operand's type, when the other's is its subtype).
    // Drop RecvTy(c, x) <- Flag(nominal), RecvTy(c, y), MethodOf(y, m, _, _), !MethodOf(x, m, _, _).
    // Drop RecvTy(c, x) <- Flag(nominal), CallRecv(c, e), Either(e), RecvTy(c, y), Sub(x, y).
    // Of a bound and the type argument within it, the argument is the receiver's type.
    // Drop RecvTy(c, x) <- Flag(nominal), CallRecv(c, e), !Either(e), RecvTy(c, y), Sub(y, x).
    if k.nominal {
        recv_ty.sort_unstable();
        recv_ty.dedup();
        let all = recv_ty.clone();
        let of = |c: Id| all.iter().filter(move |p| p.0 == c).map(|p| p.1);
        recv_ty.retain(|&(c, x)| {
            let either = recv_of.get(&c).is_some_and(|e| inp.either.contains(e));
            (has_m(c, x) || !of(c).any(|y| has_m(c, y)))
                && !of(c).any(|y| set(&sub, if either { (x, y) } else { (y, x) }))
        });
    }
    let recv_ty = Relation::from_vec(recv_ty);
    // Typed(c) <- RecvTy(c, _).
    let typed: HashSet<Id> = recv_ty.iter().map(|&(c, _)| c).collect();

    // ---- Hits: 0 exact, 1 hierarchy, 2 unresolved, 3 probable; each with the receiver's head.
    // `Query(o, m)` holds for every name of the queried owner (`k.os`: pinned in the rules-only
    // mode); `Undecided(u)` for the owner's name a file leaves undecided among its twins.
    let mut hits: Vec<(Id, u8, Id)> = Vec::new();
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
    // C#: an extension method is no member of the type it extends (`Terms::bind`).
    let extended = |x: Id| {
        let of = |r: &&(Id, Id, Id, Id)| r.0 == x && r.1 == m;
        !defines_m(x) && (inp.method.iter().filter(of)).any(|r| inp.ext_sym.contains(&r.3))
    };
    let os: Vec<Id> = (k.os.iter().copied())
        .filter(|&x| !(k.csharp && extended(x)))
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
    let cxx_like = k.cxx || k.dart;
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
        .filter(|&&(_, y)| k.cxx && ov.contains(&y) && !is_o(y))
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
    // Multi(c) <- Flag(csharp), CallRecv(c, e), (e is `a ?? b`, the type of one not known).
    multi.extend((inp.call_recv.iter().filter(|r| unsure.contains(&r.1))).map(|r| r.0));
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
        // Rust: several fns m under #[cfg]: the build picks one.
        // Hit(c, 3) <- Flag(4), Query("", m), CallBare(c), FnDef(m, _), CfgFn(m) twice or more.
        // shortcut: only bare calls; a module path to a cfg'd fn keeps its label.
        let cfg_many = k.trait_supers && inp.cfg_fn.iter().filter(|&&n| n == m).count() >= 2;
        for &c in &inp.call_bare {
            if !get(&call_file, c).any(|fi| k.elsewhere.contains(&fi)) {
                hits.push((c, if cfg_many { 3 } else { 0 }, k.empty));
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
            let implicit = k.implicit_this && inp.e_self.binary_search(&e).is_ok();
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
    // SuperCall(c) <- (Flag(dart) or Flag(nominal)), CallRecv(c, e), ESuper(e).
    let on_super = |c: Id| {
        (k.dart || k.nominal)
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
    // Rust: an inherent method at the trait method's autoref step, or any inherent one for a
    // type path `X::m(..)`, wins; an impl overriding a default body hides that body.
    // Hidden(c) <- Flag(4), Query(o, m), TraitDef(o), RecvTy(c, x), !TraitDef(x),
    //     SelfStep(x, m, k), (SelfStep(o, m, k) or PathCall(c)).
    // Hidden(c) <- Flag(4), Query(o, m), TraitDef(o), RecvTy(c, x), ExtOf(o, m, x, _),
    //     !NoBody(o, m).
    let steps: HashSet<(Id, Id, u8)> = (inp.self_step.iter().copied())
        .filter(|&(_, mm, _)| mm == m)
        .collect();
    // Rust: an inherent method of a specialised impl (`impl Wrap<u8>`) serves only some `Wrap<_>`:
    // it neither hides the trait's method nor is the only candidate.
    // Hidden(c) additionally needs !Spec(x, m); Hit(c, 3) <- Spec(x, m), and for the owner `x`
    // itself when a supertrait of `x` declares `m`.
    // shortcut: the receiver's written argument is not compared; both rows are `probable`.
    let spec = |x: Id| k.trait_supers && inp.spec_method.contains(&(x, m));
    let hidden = |c: Id, x: Id| {
        k.trait_supers
            && !ufcs_call.contains(&c)
            && os.iter().any(|&o| {
                set(&trait_def, o)
                    && (!set(&trait_def, x)
                        && !spec(x)
                        && (0..3u8).any(|st| {
                            steps.contains(&(x, m, st))
                                && (steps.contains(&(o, m, st)) || k.qual_calls.contains(&c))
                        })
                        || x != o
                            && !inp.no_body.contains(&(o, m))
                            && !inp.blanket.contains(&(o, m, x))
                            && inp
                                .ext_of
                                .iter()
                                .any(|&(tr, mm, t, _)| (tr, mm, t) == (o, m, x)))
            })
    };
    // Java, C# (JLS 15.12): a call on the static type `x` names the `m` of `First(x)`: `x`'s own,
    // else the nearest superclass's, else a superinterface's (one no other of them overrides).
    // A static or private `m` is bound there (`NonVirt`); a virtual one also runs the overrides
    // below `x`, and overrides those above its declaration.
    // Hit(c, 0) <- Flag(nominal), Query(o, m), RecvTy(c, x), First(x, o).
    // Hit(c, 1) <- Flag(nominal), Query(o, m), RecvTy(c, x), First(x, f), !NonVirt(f), !NonVirt(o),
    //     !SuperCall(c), (Sub(o, x) or Sub(f, o) or TraitDef(f), InheritedFor(o, x)).
    // An owner declaring no `m` means the one it inherits: a call on a type above it that binds
    // to that same declaration is listed too, static or through the owner's (or a subtype's)
    // `super`.
    // Hit(c, 1) <- Flag(nominal), Query(o, m), !Method(o, m, _, _), RecvTy(c, x), Sub(o, x),
    //     First(x, f), First(o, f), !(SuperCall(c), !(CallIn(c, t), (t == o or Sub(t, o)))).
    let mut m_syms: HashMap<Id, Vec<Id>> = HashMap::new();
    let own_m = |x: &&(Id, Id, Id, Id)| k.nominal && x.1 == m && !inp.ext_sym.contains(&x.3);
    for &(ow, _, _, s) in inp.method.iter().filter(own_m) {
        m_syms.entry(ow).or_default().push(s);
    }
    let of_m = |t: Id| m_syms.get(&t).map_or(&[][..], Vec::as_slice);
    // Whether `t` declares an `m` the call can have; `below`: seen from a subtype, which
    // inherits no private one.
    // C#: one the arguments may fit, found by its name (§12.8.7 sees no explicit interface member).
    // Declares(c, t) <- Flag(csharp), Method(t, m, _, s), !Explicit(s), Fits(c, s) (or open).
    let candidate = |c: Id, s: Id, below: bool| {
        takes(s, inp.call_argc.get(&c))
            && !(below && inp.private_sym.contains(&s))
            && !inp.explicit_of.contains_key(&s)
            && fits(c, s) != Some(false)
    };
    let declares_for = |c: Id, t: Id, below: bool| of_m(t).iter().any(|&s| candidate(c, s, below));
    // NonVirt(t) <- Method(t, m, _, _), !(Method(t, m, _, s), !StaticSym(s), !PrivateSym(s)).
    // C#: a method is virtual only where it is written so, or an interface's.
    // NonVirt(t) <- Flag(csharp), Method(t, m, _, _), !(Method(t, m, _, s), Virtual(s)).
    let non_virt = |t: Id| {
        let bound = |s: Id| {
            // C# §19.4.4: `static abstract` is virtual.
            inp.static_sym.contains(&s) && !(k.csharp && inp.virtual_sym.contains(&s))
                || inp.private_sym.contains(&s) && !inp.explicit_of.contains_key(&s)
                || k.csharp && !inp.virtual_sym.contains(&s)
        };
        defines_m(t) && of_m(t).iter().all(|&s| bound(s))
    };
    let first_decls = |c: Id, x: Id| -> Vec<Id> {
        let declares = |t: Id| declares_for(c, t, t != x);
        let (mut cur, mut seen) = (x, vec![x]);
        loop {
            if declares(cur) {
                return vec![cur];
            }
            // The declared superclass: of the undeclared supertypes any may be an interface.
            let up = get(&supers, cur)
                .find(|s| set(&type_decl, *s) && !set(&trait_def, *s) && !seen.contains(s));
            match up {
                Some(s) => {
                    seen.push(s);
                    cur = s;
                }
                None => break,
            }
        }
        let ifaces: Vec<Id> = (get(&sub, x))
            .filter(|&t| set(&trait_def, t) && declares(t))
            .collect();
        (ifaces.iter().copied())
            .filter(|&t| !ifaces.iter().any(|&u| u != t && is_sub(u, t)))
            .collect()
    };
    let names =
        |t: Id, f: Id| (get(&supers, t)).any(|i| set(&trait_def, i) && (i == f || is_sub(i, f)));
    // C#: whether another member implements `f`'s method in place of the `m` of `ow` found by its
    // name: `ow`'s own explicit one (§19.6.2), or, on a local that holds a `new d(..)` all its
    // life, that of a class from `d` up to `ow` which names the interface again (§19.6.7). Any
    // doubt (a generic type, other parameters or result) leaves the row.
    // Yields(c, o, f) <- Flag(csharp), !Flag(explicit_too), Method(o, m, _, s), !Explicit(s, _),
    //     Explicit(t, f), Method(o, m, _, t), Shape(s, _, ps), Shape(t, _, ps).
    // Yields(c, o, f) <- Flag(csharp), Method(o, m, r, s), !Explicit(s, _), CallRecv(c, e),
    //     Bound(e, v), OnlyNew(v, d), (d == b or Sub(d, b)), Sub(b, o), Super(b, i), (i == f or
    //     Sub(i, f)), Method(b, m, r, t), Shape(s, r, ps), Shape(t, r, ps),
    //     (Explicit(t, f) or Public(t), !StaticSym(t), !Override(t)).
    let yields = |c: Id, ow: Id, f: Id| {
        let able = |s: Id| takes(s, inp.call_argc.get(&c)) && fits(c, s) != Some(false);
        let own: Vec<Id> = (of_m(ow).iter().copied())
            .filter(|s| !inp.explicit_of.contains_key(s))
            .collect();
        let generic = |t: Id| get(&type_param_by_t, t).next().is_some();
        if own.is_empty() || generic(f) {
            return false;
        }
        let explicit = |t: Id| inp.explicit_of.get(&t) == Some(&f);
        let shape = |s: Id| inp.shape.get(&s);
        // One of `by`'s methods implements what the call names, with the parameters of each of
        // `own` the call may have.
        let taken = |by: Id, implements: &dyn Fn(Id, Id) -> bool| {
            let with = |s: Id, t: Id| {
                able(t)
                    && implements(s, t)
                    && (shape(s).zip(shape(t))).is_some_and(|(a, b)| a.same_params(b))
            };
            of_m(by).iter().any(|&t| with(t, t))
                && (own.iter().filter(|&&s| able(s))).all(|&s| of_m(by).iter().any(|&t| with(s, t)))
        };
        let anew = |s: Id, t: Id| {
            let slot = inp.public_sym.contains(&t)
                && !inp.static_sym.contains(&t)
                && !inp.override_sym.contains(&t);
            explicit(t) || slot && shape(s).map(|a| a.result) == shape(t).map(|b| b.result)
        };
        let made = (recv_of.get(&c))
            .and_then(|&e| get(&bound, e).next())
            .and_then(|v| inp.only_new.get(&v).copied());
        !k.explicit_too && taken(ow, &|_, t| explicit(t))
            || made.is_some_and(|d| {
                (std::iter::once(d).chain(get(&sub, d))).any(|b| {
                    is_sub(b, ow) && names(b, f) && !generic(b) && !generic(ow) && taken(b, &anew)
                })
            })
    };
    // Whether a class below both `o` and the type `x` of the call inherits its `m` from `o`:
    // `class ADao extends BaseDao implements IADao` (JLS 8.4.8, C# §19.6.5).
    // InheritedFor(o, x) <- !TraitDef(o), Sub(d, o), Sub(d, x), !TraitDef(d), First(d, o).
    // Java: ... and it can be `f`'s: the erased parameter types are the same (JLS 8.4.2). Types
    // not read, and a type parameter on either side, leave the row.
    let erased_param = |t: Id| {
        let t = strs.strs.get(t as usize).map_or("", |t| t.as_ref());
        let head = t.split('<').next().unwrap_or(t);
        let name = head.rsplit('.').find(|s| !s.is_empty()).unwrap_or(head);
        let name = name.trim_end_matches(['[', ']']);
        (
            name.to_string(),
            t.matches("[]").count() + t.matches("...").count(),
        )
    };
    let implements_params = |c: Id, ow: Id, f: Id| {
        let open = |y: Id, p: Id| {
            get(&type_param_by_t, y).any(|(_, q)| q == p)
                || inp.meth_tp.iter().any(|t| t.0 == m && t.1 == p)
        };
        let same = |a: &Vec<Id>, b: &Vec<Id>| {
            a.len() == b.len()
                && a.iter().zip(b).all(|(&a, &b)| {
                    a == b || open(ow, a) || open(f, b) || erased_param(a) == erased_param(b)
                })
        };
        let read = |t: Id| of_m(t).iter().filter(move |&&s| candidate(c, s, false));
        read(ow).any(|s| {
            read(f).any(|t| (inp.sig.get(s).zip(inp.sig.get(t))).is_none_or(|(a, b)| same(a, b)))
        })
    };
    let inherited_for = |c: Id, ow: Id, x: Id| {
        !set(&trait_def, ow)
            && get(&sub_by_s, ow)
                .any(|d| is_sub(d, x) && !set(&trait_def, d) && first_decls(c, d).contains(&ow))
    };
    // C#: whether `o`'s `m` runs for a call on `x` bound at `f`: an `override`, or for an
    // interface's method the class's own, unless a base class already implements the interface and
    // `o` does not name it again (§19.6.7).
    // Runs(o, x, f) <- Flag(csharp), Sub(o, x), Method(o, m, _, s), Override(s).
    // Runs(o, x, f) <- Flag(csharp), TraitDef(f), Sub(o, x), Method(o, m, _, s), !StaticSym(s),
    //     !(Sub(o, b), !TraitDef(b), Sub(b, f), Defines(b, m), !(Super(o, i), (i == f or
    //     Sub(i, f)))).
    // A class inherits its implementation too (§19.6.5):
    // Runs(o, x, f) <- Flag(csharp), TraitDef(f), InheritedFor(o, x).
    let runs_cs = |c: Id, ow: Id, x: Id, f: Id| {
        if set(&trait_def, f) && yields(c, ow, f) {
            return false;
        }
        if is_sub(ow, x) && of_m(ow).iter().any(|s| inp.override_sym.contains(s)) {
            return true;
        }
        let fixed = |t: Id| of_m(t).iter().all(|s| inp.static_sym.contains(s));
        let own = defines_m(ow) && fixed(ow) == fixed(f);
        if !own || !set(&trait_def, f) {
            return false;
        }
        let base = |b: Id| !set(&trait_def, b) && is_sub(b, f) && defines_m(b);
        if is_sub(ow, x) {
            return names(ow, f) || !get(&sub, ow).any(base);
        }
        inherited_for(c, ow, x)
    };
    let nominal_hit = |c: Id, x: Id, first: &[Id]| -> Option<u8> {
        if first.iter().any(|&t| is_o(t)) {
            // C#: a class takes no implementation from an interface, so a call on one that
            // reaches the interface's member is `hierarchy`.
            let via = k.csharp
                && set(&type_decl, x)
                && !set(&trait_def, x)
                && first.iter().all(|&t| set(&trait_def, t));
            return Some(u8::from(via));
        }
        let virt = |t: &Id| !non_virt(*t);
        let related = o_sub(x)
            || first.iter().any(|&t| os.iter().any(|&o| is_sub(t, o)))
            || !k.csharp
                && (first.iter().filter(|&&f| set(&trait_def, f))).any(|&f| {
                    os.iter()
                        .any(|&o| implements_params(c, o, f) && inherited_for(c, o, x))
                });
        let runs = match k.csharp {
            true => {
                first.iter().all(virt)
                    && !on_super(c)
                    && (os.iter()).any(|&o| first.iter().any(|&f| runs_cs(c, o, x, f)))
            }
            false => related && first.iter().all(virt) && os.iter().any(virt) && !on_super(c),
        };
        let elsewhere = on_super(c) && !get(&call_in, c).any(|t| is_o(t) || sub_o(t));
        let inherits = |o: Id| {
            !(defines_m(o) || elsewhere)
                && (is_sub(o, x) || is_sub(x, o))
                && first_decls(c, o).iter().any(|t| first.contains(t))
        };
        // C#: the class's method is its implementation of the interface's.
        // Hit(c, 1) <- Flag(csharp), Query(o, m), TraitDef(o), RecvTy(c, x), Sub(x, o), First(x, f),
        //     !TraitDef(f), Method(f, m, _, s), !StaticSym(s), !(Method(f, m, _, s2), Explicit(s2)).
        let implements = |o: Id| {
            let own = |s: &Id| !inp.static_sym.contains(s) && !inp.explicit_of.contains_key(s);
            k.csharp
                && set(&trait_def, o)
                && is_sub(x, o)
                && (first.iter()).all(|&f| !set(&trait_def, f) && of_m(f).iter().all(own))
        };
        (runs || os.iter().any(|&o| inherits(o) || implements(o))).then_some(1)
    };
    // Java, C#: an overload of the same arity that a supertype of the receiver's type declares,
    // written with other parameter types than the type's own: the arguments' types pick one
    // (JLS 15.12.2), which the rules do not read, so the owner's is only probably the call's
    // (a query naming its parameter types has the overload choice decide).
    // Rival(c, x) <- Flag(nominal), CallArgc(c, n), Method(x, m, _, s), Takes(s, n), Sig(s, g),
    //     Sub(x, y), Method(y, m, _, s2), Takes(s2, n), Sig(s2, g2), !(Method(x, m, _, s3),
    //     Sig(s3, g2)).
    // (A supertype's parameter written as a type parameter, its own or its method's, is the
    // same one: `permalink(T)` of `Policy<T>` is what `permalink(Tag)` overrides.)
    // C#: an applicable method of the type leaves the inherited ones out (§12.8.10.2), so only a
    // call whose own fit is open has a rival.
    let rival = |c: Id, x: Id, above: &dyn Fn(Id) -> bool| {
        if k.csharp && of_m(x).iter().any(|&s| fits(c, s) == Some(true)) {
            return false;
        }
        let sigs = |t: Id| -> Vec<&Vec<Id>> {
            (of_m(t).iter())
                .filter(|&&s| candidate(c, s, t != x))
                .filter_map(|s| inp.sig.get(s))
                .collect()
        };
        let own = sigs(x);
        let open = |y: Id, p: Id| {
            get(&type_param_by_t, y).any(|(_, q)| q == p)
                || inp.meth_tp.iter().any(|t| t.0 == m && t.1 == p)
        };
        let same = |y: Id, theirs: &Vec<Id>| {
            own.iter().any(|mine| {
                mine.len() == theirs.len()
                    && mine
                        .iter()
                        .zip(theirs.iter())
                        .all(|(a, b)| a == b || open(y, *b))
            })
        };
        !own.is_empty()
            && (get(&sub, x).filter(|&y| above(y))).any(|y| sigs(y).iter().any(|g| !same(y, g)))
    };
    for &(c, x) in recv_ty.iter().filter(|_| k.bare.is_none()) {
        // C# §8.2.3: `o.ToString()` of an `object` binds its virtual; any override may run.
        // Hit(c, 1) <- Flag(csharp), Query(o, m), RecvTy(c, object), (m a virtual of `object`),
        //     Method(o, m, _, s), Override(s), Takes(s, n), CallArgc(c, n).
        if objects.contains(&x)
            && k.object_virtual
            && (os.iter().flat_map(|&o| of_m(o)))
                .any(|s| inp.override_sym.contains(s) && takes(*s, inp.call_argc.get(&c)))
        {
            hits.push((c, 1, x));
            continue;
        }
        if k.nominal && !k.signed && is_o(x) && rival(c, x, &|_| true) {
            hits.push((c, 3, x));
            continue;
        }
        // The owner declares `m`, but none the call's number of arguments fits, and a supertype
        // does: the call is the supertype's. (With no such supertype it stays the owner's, for
        // `impact` to list the callers a new signature breaks.)
        let others = is_o(x) && defines_m(x) && !declares_for(c, x, false);
        if k.nominal && (!is_o(x) || others) && k.any != Some(x) {
            let first = first_decls(c, x);
            if !first.is_empty() {
                let hit = nominal_hit(c, x, &first).or_else(|| {
                    // Bound at `First(x)` by name and number only: the owner's overload, above
                    // it with other parameter types, may be the one the arguments fit.
                    // Hit(c, 3) <- Flag(nominal), Query(o, m), RecvTy(c, x), First(x, f), Sub(f, o),
                    //     Rival(c, f), (the rival declared by o).
                    let rival = |&t: &Id| rival(c, t, &is_o);
                    (first.iter().any(rival)).then_some(match k.signed {
                        true => 0,
                        false if k.csharp => 1,
                        false => 3,
                    })
                });
                hits.extend(hit.map(|l| (c, l, x)));
                continue;
            }
            // A repository supertype of the owner with no loaded declaration of `m` has it from
            // outside (`Object`'s `toString`, a library interface's method): the call compiles,
            // so it runs the owner's override through the hierarchy. (A receiver of a library
            // type the owner implements is not listed: any implementor may run.)
            // Hit(c, 1) <- Flag(nominal), Query(o, m), !NonVirt(o), RecvTy(c, x), TypeDecl(x),
            //     Sub(o, x), !First(x, _), !SuperCall(c).
            // (C#: a call that compiles has no such receiver: its type was read wrong.)
            let virt = k.csharp || os.iter().any(|&o| !non_virt(o));
            if set(&type_decl, x) && o_sub(x) && virt && !on_super(c) {
                hits.push((c, 1, x));
                continue;
            }
        }
        if is_o(x) {
            // Hit(c, 0) <- Query(o, m), Call(c, m), RecvTy(c, o), CallRecv(c, e), !Erased(e),
            //     !MixSuper(c).
            // Hit(c, 1) <- Query(o, m), Call(c, m), RecvTy(c, o), CallRecv(c, e),
            //     (Erased(e) or MixSuper(c)).
            // Rust: a value typed by a trait (a bound, impl Trait, dyn, Self in the trait)
            // dispatches.
            // Hit(c, 1) <- Flag(4), Query(o, m), Call(c, m), RecvTy(c, o), TraitDef(o).
            if let Some(&e) = recv_of.get(&c) {
                let dispatch = k.trait_supers && set(&trait_def, x);
                // Rust: `X::m(t)`, `t` of a type parameter, `X` declaring `m` in several trait
                // impls (`From<A>`, `From<B>`): the argument's type picks the impl.
                // Hit(c, 3) <- Flag(4), Query(o, m), Call(c, m), RecvTy(c, o), OpenArg(c),
                //     ExtOf(_, m, o, _) twice or more.
                let open = k.trait_supers
                    && inp.open_arg.contains(&c)
                    && inp
                        .ext_of
                        .iter()
                        .filter(|&&(tr, mm, t, _)| mm == m && t == x && tr != x)
                        .count()
                        >= 2;
                let spec_open = spec(x) && get(&sub, x).any(|t| set(&trait_def, t) && defines_m(t));
                let label = match open || spec_open {
                    true => 3,
                    false => u8::from(set(&erased, e) || mix_super(c) || dispatch),
                };
                hits.push((c, label, x));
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
        let qual = k.cxx && k.qual_calls.contains(&c);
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
                // Rust: a value typed by a trait dispatches: Hit(c, 1) <- Flag(4), Query(o, m),
                // Call(c, m), RecvTy(c, x), Sub(x, o), TraitDef(x).
                false => defines_m(x) || k.cxx && middle() || k.trait_supers && set(&trait_def, x),
            };
            // Rust: a trait's method on a concrete type needs the trait in scope.
            // no Hit(c, _, x) <- Unseen(c), RecvTy(c, x), !TraitDef(x), Sub(x, o).
            let unseen = k.trait_supers && inp.trait_unseen.contains(&c) && !set(&trait_def, x);
            match qual {
                _ if unseen || hidden(c, x) => {}
                true if shadowed => {}
                true => hits.push((c, 0, x)),
                false if spec(x) => hits.push((c, 3, x)),
                false => hits.push((c, u8::from(shadowed || cxx_like && below()), x)),
            }
        }
        // Rust: `impl<T: B> o for T` gives `x` the method unless `B` keeps it out (not checked).
        // Hit(c, 3) <- Flag(4), Query(o, m), Call(c, m), RecvTy(c, x), ForAll(o, m),
        //     TypeDecl(x), !TraitDef(x), !Sub(x, o), !Defines(x, m).
        if k.trait_supers
            && inp.for_all.iter().any(|&(tr, mm)| mm == m && is_o(tr))
            && set(&type_decl, x)
            && !set(&trait_def, x)
            && !sub_o(x)
            && !defines_m(x)
        {
            hits.push((c, 3, x));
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
            && (!k.trait_supers || set(&trait_def, x))
            && (!on_super(c) || mix_super(c) && !get(&call_in, c).any(is_o))
            && !qual
        {
            hits.push((c, 1, x));
        }
        // A value known only by its bound (`S: Store`) may be the queried implementor.
        // Hit(c, 3) <- Query(o, m), Call(c, m), RecvTy(c, tr), TraitDef(tr), Sub(o, tr),
        //     Defines(o, m), !Defines(tr, m).
        // Rust: or an implementor of a supertrait of `x` (`T: Named` has all of `Shape`'s methods).
        // Hit(c, 3) <- Flag(4), Query(o, m), Call(c, m), RecvTy(c, x), TraitDef(x), Sub(x, s),
        //     Sub(o, s), Defines(o, m), !Defines(x, m).
        let o_sub_x = o_sub(x) || k.trait_supers && get(&sub, x).any(o_sub);
        if set(&trait_def, x) && o_sub_x && o_defines && !defines_m(x) {
            hits.push((c, 3, x));
        }
        // Rust: a value or `T::f()` typed by a trait the repository does not declare is any of
        // its implementors: only probably.
        // A value typed by it dispatches through it (label 1); a call written after `::` keeps 3.
        // Hit(c, 1) <- Flag(4), Query(o, m), Call(c, m), RecvTy(c, x), !TypeDecl(x), Sub(o, x),
        //     Defines(o, m), !QualCall(c).
        if k.trait_supers && !set(&type_decl, x) && o_sub(x) && o_defines {
            hits.push((c, if k.qual_calls.contains(&c) { 3 } else { 1 }, x));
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
    // Hit(c, l) <- Flag(csharp), (an extension method, a conversion or a `dynamic` receiver, `terms`).
    if k.csharp {
        // An operator's call is bound as a conversion or not at all.
        hits.retain(|h| !operator && !by.contains_key(&h.0));
        hits.append(&mut bound_rows);
    }
    if k.extensions && !k.csharp {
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
    // An untyped receiver: listed only when no unrelated repository type defines the name. (One
    // that takes another number of arguments counts too: on real code the call is a library's.)
    // Related(o, x) <- Query(o, _), Sub(o, x).
    // Related(o, x) <- Query(o, _), Sub(x, o).
    // Rival(s) <- Query(o, m), Method(x, m, _, s), (x != o), !Related(o, x).
    // Own(s) <- Query(o, m), Method(x, m, _, s), !Rival(s).
    // Alien(c) <- Own(_), !(Own(s), Counts(c, s)).
    // Ambiguous(m) <- Rival(_).
    // Ambiguous(m) <- Flag(csharp), CsObjectMethod(m).    (every type has them, §8.2.3)
    // Hit(c, 2) <- Query(o, m), (!o.is_empty()), Call(c, m), CallRecv(c, e), !Typed(c),
    //     !Ambiguous(m), Open(e).
    // A value from outside is no repository type's, but may be an outside owner's (`Path`).
    // Foreign <- Flag(only), Query(o, _), !TypeDecl(o).
    // Open(e) <- !Ext(e).
    // Open(e) <- Foreign.
    let of_object = |m: Id| {
        (strs.strs.get(m as usize))
            .is_some_and(|n| crate::resolve::tables::CS_OBJECT_METHODS.contains(&n.as_ref()))
    };
    let (rivals, own): (Vec<_>, Vec<_>) = (inp.method.iter())
        .filter(|&&(x, mm, _, _)| mm == m && Some(x) != k.any)
        .partition(|&&(x, ..)| {
            let related = match k.go {
                true => go_related(x),
                false => o_sub(x) || sub_o(x),
            };
            !is_o(x) && !related
        });
    let alien = |c: Id| !own.is_empty() && !own.iter().any(|&&(.., s)| counts(c, s));
    let ambiguous = k.csharp && of_object(m) || !rivals.is_empty();
    let foreign = k.only && !os.iter().any(|&x| set(&type_decl, x));
    let open = |e: Id| (foreign || !set(&ext, e)) && !go_pkg(e);
    if o != k.empty && !ambiguous {
        // no Hit(c, 2) <- Flag(4), Implied(c, _).
        let untyped = (inp.call_recv.iter())
            .filter(|(c, e)| !typed.contains(c) && open(*e) && !inp.implied.contains_key(c));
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
    // Rust: an implied `deref` is called only where a member is reached through it.
    // Drop Hit(c, _) <- Flag(4), DerefSite(c).
    if k.trait_supers {
        hits.retain(|h| !inp.deref_site.contains(&h.0));
    }
    // Rust: a member reached through `Deref` calls the impl of each type on the way; `*x` x's own.
    // Hit(c, 0, x) <- Flag(4), Query(o, m), DerefUse(c, mem, call), RecvTy(c, x0),
    //     Steps(x0, mem, call) = (xs, t), (x in xs), (x == o), Mut(c, mem, call, t).
    // Hit(c, 0, x0) <- Flag(4), Query(o, m), DerefStar(c), RecvTy(c, x0), (x0 == o).
    // Mut: a field use is named by the extractor; a method use by the method's self mode, and a
    // method with no known self mode (std's) or no owner is a guess (label 3).
    if k.trait_supers {
        let self_step = |t: Id, mem: Id| {
            inp.self_step
                .iter()
                .find(|&&(x, mm, _)| mm == mem && (x == t || is_sub(t, x)))
                .map(|&(.., st)| st)
        };
        for &(c, mem, call, mutable) in &inp.deref_use {
            for x0 in get(&recv_ty, c) {
                let Some((xs, owner, passed)) = deref_steps(c, x0, mem, call) else {
                    continue;
                };
                if xs.is_empty() {
                    continue;
                }
                let step = owner.filter(|_| call).and_then(|t| self_step(t, mem));
                // A bounded blanket impl may give an outer type the method (bound not checked).
                let open = call && inp.for_all.iter().any(|&(_, mm)| mm == mem);
                let label = match (call, owner, step) {
                    (false, ..) => 0,
                    (true, Some(_), Some(st)) if (st == 2) == mutable && open => 3,
                    (true, Some(_), Some(st)) if (st == 2) == mutable => 0,
                    (true, Some(_), Some(_)) => continue,
                    _ => 3,
                };
                let label = if passed { 3 } else { label };
                hits.extend(xs.iter().filter(|&&x| is_o(x)).map(|&x| (c, label, x)));
            }
        }
        // Rust: `f(&x)` with `x: X` and `f`'s parameter typed `P != X` derefs x through user
        // `Deref` up to `P`: each type before `P` calls its `deref`.
        // Hit(c, 0, x) <- Flag(4), Query(o, m), Coerce(c, f, i), FnParam(f, i, p), RecvTy(c, x0),
        //     (x0 != head(p)), DerefTo*(x0, .., x, .., head(p)), (x == o).
        // shortcut: free functions are matched by name; two with different parameter heads: none.
        for &(c, fnc, i) in &inp.coerce {
            let heads: HashSet<Id> = (inp.fn_param.iter())
                .filter(|&&(g, j, _)| (g, j) == (fnc, i))
                .flat_map(|&(.., p)| get(&f.head, p))
                .filter(|&h| h != k.empty)
                .collect();
            let [p] = heads.iter().copied().collect::<Vec<_>>()[..] else {
                continue;
            };
            for x0 in get(&recv_ty, c).filter(|&x| x != p) {
                let (mut noted, mut cur) = (Vec::new(), x0);
                for _ in 0..8 {
                    noted.push(cur);
                    let next = deref_to.get(&cur).and_then(|&y| get(&f.head, y).next());
                    match next {
                        Some(h) if h == p => {
                            hits.extend(noted.iter().filter(|&&x| is_o(x)).map(|&x| (c, 0, x)));
                            break;
                        }
                        Some(h) if !noted.contains(&h) => cur = h,
                        _ => break,
                    }
                }
            }
        }
        for &c in &inp.deref_star {
            hits.extend(get(&recv_ty, c).filter(|&x| is_o(x)).map(|x| (c, 0, x)));
        }
    }
    // Rust: an implied call runs a trait impl's method only (`a + b`: `Add::add`).
    // Drop Hit(c, _) <- Flag(4), Implied(c, g), (g != ""), Query(o, m), !ExtOf(g, m, o, _).
    let impls: HashSet<Id> = (inp.ext_of.iter())
        .filter(|&&(_, mm, t, _)| mm == m && is_o(t))
        .map(|&(tr, ..)| tr)
        .collect();
    hits.retain(|h| {
        inp.implied
            .get(&h.0)
            .is_none_or(|g| *g == k.empty || impls.contains(g))
    });
    // `Option<Money> == None` runs no `Money::eq`: a held type's implied site is a guess.
    let held_site: HashSet<Id> = (recv_t.iter())
        .filter(|&&(t, c)| inp.implied.contains_key(&c) && get(&f.held, t).next().is_some())
        .map(|&(_, c)| c)
        .collect();
    // Hit(c, 3) <- Hit(c, 0), Multi(c).    (the exact label needs one receiver type)
    // Hit(c, 3) <- Flag(4), Hit(c, l), (l < 2), Weak(c).
    // Hit(c, 3) <- Flag(4), Hit(c, l), (l < 2), Implied(c, _), CallRecv(c, e), ExprType(e, t), Held(t).
    // Hit(c, 3) <- Flag(4), Hit(c, l), (l < 2), ElemGuess(c, x).
    // Hit(c, 3) <- Hit(c, 0), CallRecv(c, e), AliasTyped(e).
    // Hit(c, 3) <- Hit(c, l), (l < 2), LexOpen(c).
    for h in hits.iter_mut() {
        let aliased = || recv_of.get(&h.0).is_some_and(|e| alias_typed.contains(e));
        let guess = || {
            k.trait_supers
                && (inp.weak.contains(&h.0)
                    || held_site.contains(&h.0)
                    || elem_guess.contains(&(h.0, h.2)))
        };
        if h.1 == 0 && (multi.contains(&h.0) || aliased() || blind_calls.contains(&h.0))
            || h.1 < 2 && (k.lex_open.contains(&h.0) || guess())
        {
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
    // Unlisted(c) <- CallRecv(c, e), !ERef(c), !Typed(c), Open(e), !Hit(c, _), !Alien(c).
    let listed: HashSet<Id> = best.iter().map(|b| b.0).collect();
    let unresolved = (inp.call_recv.iter())
        .filter(|(c, e)| !typed.contains(c) && open(*e) && !listed.contains(c))
        .filter(|(c, _)| !inp.ref_site.contains(c) && !inp.implied.contains_key(c))
        .filter(|(c, _)| !alien(*c))
        .map(|&(c, _)| c)
        .collect();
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
        if inp.either.contains(&e) {
            return How::Either;
        }
        let e_name = |e: Id| inp.e_name.iter().find(|(x, _)| *x == e).map(|x| x.1);
        if let Some(mut n) = e_name(e) {
            // A local as the hand-written matcher labels it, by the value it is bound to: the
            // callee's callback parameter, an element, a call's result, a field read.
            let of_call = |m: Id, j: usize| match j {
                usize::MAX => How::Out(m),
                _ => How::Callback(m),
            };
            let of_value = |v: Id| {
                if elements.contains(&v) {
                    return Some(How::Element);
                }
                let cb = (inp
                    .e_cb
                    .iter()
                    .find(|x| x.0 == v)
                    .map(|x| of_call(x.2, x.4)))
                .or_else(|| (inp.e_cb_free.iter().find(|x| x.0 == v)).map(|x| of_call(x.1, x.3)));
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
        if inp.e_elem.iter().chain(&inp.e_key).any(|(x, _)| *x == e) {
            return How::Element;
        }
        if let Some(&(_, _, mm)) = inp.e_call.iter().find(|(x, _, _)| *x == e) {
            return How::Via(mm);
        }
        if let Some(&(_, mm)) = inp.e_call_free.iter().find(|(x, _)| *x == e) {
            return How::Via(mm);
        }
        if inp.e_ty.iter().any(|(x, _)| *x == e) {
            return How::Ty(e);
        }
        How::Other
    };
    let best: Vec<Ruled> = match k.only {
        // Type(c, x) <- CallName(c, m), (!m.is_empty()), RecvTy(c, x).
        // Type(c, t) <- CallName(c, ""), CallRecv(c, e), ExprType(e, t), !TypeParam(_, _, head(t)).
        _ if k.types => {
            let params: HashSet<Id> = inp.type_param.iter().map(|&(.., p)| p).collect();
            let named = recv_ty.iter().copied();
            let whole = (recv_t.iter().map(|&(t, c)| (c, t))).filter(|&(_, t)| {
                !get(&f.head, t).any(|h| params.contains(&h) && !set(&type_decl, h))
            });
            (named.filter(|&(c, _)| name_of_call(c) != k.empty))
                .chain(whole.filter(|&(c, _)| name_of_call(c) == k.empty))
                .map(|(c, x)| (c, 0, x, how(c)))
                .collect()
        }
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
    // Want(n) <- Need(e), ConstRef(e, n, _), !PkgVar(_, n, _).
    // Want(m) <- !Flag(csharp), Need(e), ECallFree(e, m).    (C# has no free functions)
    // Want(m) <- !Flag(csharp), Query(_, m), Hit(_, 2).    (an untyped call counts while no other type has `m`)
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
    // C++, Java, C#: a bare name nothing here declares may be a field a type further up declares.
    // Ask(o, n) <- Flag(5 | nominal), Need(e), EName(e, n), !HasLocal(e), !ParamHit(e), !HasField(e),
    //     EAt(e, s, _), (SymOwner(s, o) or SymOwner(s, t), Outer(t, o)).
    let unknown = (inp.e_name.iter())
        .filter(|&&(e, n)| (k.cxx || k.nominal) && needed(&e) && bare_name(e) && !is_type_name(n));
    for &(e, n) in unknown {
        let at = e_at.get(&e).into_iter();
        let own = at.flat_map(|&(s, _)| owner_of(s));
        ask.extend(own.flat_map(|o| {
            let around = outers.get(&o).into_iter().flatten().copied();
            std::iter::once(o).chain(around).map(|o| (o, n))
        }));
    }
    // Java: the types a bare call may be on, until one of them is seen to have the member.
    // Ask(t, m) <- Flag(types), Lex(c, ts, is), CallName(c, m), !(x in ts + is, HasM(x, m)),
    //     (t in ts + is).
    if k.types {
        for (c, encl, stat) in &inp.lex_bare {
            let around = || encl.iter().chain(stat).copied();
            if !around().any(|t| has_m(*c, t)) {
                ask.extend(around().map(|t| (t, name_of_call(*c))));
            }
        }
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
            .chain((const_open.iter().filter(|(e, _)| needed(e))).map(|&(_, n)| n))
            .chain(best.iter().any(|&(_, l, _, _)| l == 2).then_some(m))
            .filter(|_| !k.csharp);
        Relation::from_iter(ask_v.complete().iter().map(|&(h, _)| h).chain(free))
    };
    let aliases = (inp.call_recv.iter())
        .flat_map(|&(_, e)| get(&expr_head, e))
        .filter(|&h| !set(&type_decl, h))
        .collect();
    Solved {
        hits: best,
        by,
        arg_types,
        wants: wants.iter().copied().collect(),
        aliases,
        unresolved,
    }
}
