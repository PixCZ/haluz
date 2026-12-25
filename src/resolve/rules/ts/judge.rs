//! Which calls of a name are calls of the queried definitions, and how surely.

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

use super::{At, Binds, Decl, Home, Need, Sig, Ts, Ty, Typed, import_of};
use crate::ir::{
    CallSite, FileFacts, LangId, LocalBinding, MOD_NO_BODY, MOD_RETURNED, ReceiverExpr, Span,
    SymbolDef, SymbolKind, TypeDef, TypeKind, TypeSource,
};
use crate::lang::web::{defines_component, is_component};
use crate::resolve::Confidence;
use crate::resolve::rules::{Hit, Only, bare_written, decided};
use crate::resolve::tables::BUILTIN_RECEIVER_TYPES;

/// The verdicts of earlier rounds that lacked nothing, for the same queried definitions.
#[derive(Default)]
pub(in crate::resolve) struct Settled {
    of: (usize, usize, usize),
    calls: HashMap<(PathBuf, usize), Verdict>,
}

/// What a round found.
pub(in crate::resolve) struct Judged {
    pub(in crate::resolve) hits: Vec<Hit>,
    /// File and call index.
    pub(in crate::resolve) unresolved: Vec<(usize, usize)>,
    pub(in crate::resolve) needs: HashSet<Need>,
}

/// The queried definitions.
struct Query<'q> {
    symbol: &'q str,
    owner: Option<&'q str>,
    /// The queried functions and methods.
    syms: HashSet<(usize, usize)>,
    /// The queried locals their functions return by name: their uses elsewhere come by
    /// destructuring or as members, which the rules do not follow to them.
    returned: Vec<(usize, usize)>,
    /// The declarations of the owner's name that have the member, and those declaring it.
    owners: HashSet<usize>,
    declaring: HashSet<usize>,
    /// Some queried definition is a function no type owns.
    free: bool,
    /// The file whose function is meant: none is called on a value of unknown type.
    pinned: bool,
}

#[derive(Clone)]
enum Verdict {
    Hit(Confidence, String),
    /// Another declaration's, or none's.
    No,
    /// The receiver's type is not known.
    Unknown,
}

/// How a bare name is bound where it is called.
pub(super) enum Bind {
    Local,
    External,
    Import,
    None,
}

pub(in crate::resolve) fn callers<'a>(
    files: &'a [(&'a FileFacts, &'a str)],
    binds: &'a Binds,
    asked: &'a HashSet<String>,
    owner: Option<&'a str>,
    symbol: &'a str,
    only: &Only<'_>,
    settled: &mut Settled,
) -> Judged {
    let mut ts = Ts::new(files, binds, asked, symbol);
    let q = ts.query_of(owner, symbol, only);
    // Beside other definitions of the name, the returned locals are asked for apart.
    let unnamed = (!q.returned.is_empty() && !q.syms.is_empty()).then(|| Query {
        syms: HashSet::new(),
        returned: q.returned.clone(),
        owners: HashSet::new(),
        declaring: HashSet::new(),
        free: false,
        ..q
    });
    let of = (q.syms.len(), q.owners.len(), q.declaring.len());
    if settled.of != of || ts.lacked > 0 {
        settled.calls.clear();
        settled.of = of;
    }
    let sure = ts.lacked == 0;
    let also = aliases(files, symbol);
    let mut hits = Vec::new();
    let mut unresolved = Vec::new();
    for (fi, (f, src)) in files.iter().enumerate() {
        if !decided(only.langs, only.headers, f) {
            continue;
        }
        for (ci, c) in f.calls.iter().enumerate() {
            if c.callee_name != symbol
                && !(if q.free || q.syms.is_empty() {
                    may_alias(f, c, symbol)
                } else {
                    c.receiver.is_none() && super::bound_name(f, c, symbol)
                })
                && !(c.receiver.is_none() && also.contains(c.callee_name.as_str()))
            {
                continue;
            }
            let key = (f.path.clone(), ci);
            let v = match settled.calls.get(&key) {
                Some(v) => v.clone(),
                None => {
                    let before = ts.lacked;
                    let v = match (ts.judge(&q, fi, c, src), &unnamed) {
                        (Verdict::No, Some(q)) => {
                            let v = ts.judge(q, fi, c, src);
                            ts.of_returned(q, fi, c, v)
                        }
                        (v, None) => ts.of_returned(&q, fi, c, v),
                        (v, _) => v,
                    };
                    if sure && ts.lacked == before {
                        settled.calls.insert(key, v.clone());
                    }
                    v
                }
            };
            match v {
                Verdict::Hit(conf, how) => hits.push((fi, ci, conf, how)),
                Verdict::Unknown => unresolved.push((fi, ci)),
                Verdict::No => {}
            }
        }
    }
    Judged {
        hits,
        unresolved,
        needs: ts.needs,
    }
}

/// The names modules pass a queried one on under: `export { named as renamed }`.
fn aliases<'a>(files: &'a [(&'a FileFacts, &'a str)], symbol: &str) -> HashSet<&'a str> {
    let mut out: HashSet<&str> = HashSet::new();
    loop {
        let before = out.len();
        for (f, _) in files {
            let pairs = (f.generics.ts_exports.iter())
                .map(|(e, l)| (e.as_str(), l.as_str()))
                .chain((f.imports.iter()).map(|i| (&*i.local_name, &*i.original_name)));
            for (new, old) in pairs {
                if new != symbol && new != old && (old == symbol || out.contains(old)) {
                    out.insert(new);
                }
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// A bare call of a name an import or a `.bind()` may give the queried function.
pub(in crate::resolve) fn may_alias(f: &FileFacts, c: &CallSite, symbol: &str) -> bool {
    c.receiver.is_none()
        && c.callee_name != symbol
        && (import_of(f, &c.callee_name)
            .is_some_and(|(_, o)| o == symbol || matches!(o, "default" | "*"))
            || super::bound_name(f, c, symbol))
}

impl<'a> Ts<'a> {
    fn query_of<'q>(
        &mut self,
        owner: Option<&'a str>,
        symbol: &'q str,
        only: &Only<'_>,
    ) -> Query<'q>
    where
        'a: 'q,
    {
        let mut syms: HashSet<(usize, usize)> = HashSet::new();
        for (path, start) in only.def_files {
            let Some(&f) = self.index.get(path.as_path()) else {
                continue;
            };
            let own = (self.facts(f).symbols.iter().enumerate())
                .filter(|(_, s)| s.span.start_byte == *start && s.name == symbol)
                .map(|(i, _)| (f, i));
            syms.extend(own);
        }
        // `src/print.ts print`: the file's own function.
        if let Some(h) = only.home.and_then(|h| self.index.get(h)) {
            syms.retain(|(f, _)| f == h);
        }
        let mut returned: Vec<_> = syms.iter().copied().collect();
        returned.retain(|(f, s)| self.facts(*f).symbols[*s].decl.has(MOD_RETURNED));
        syms.retain(|s| !returned.contains(s));
        // `N.f` is no function inside one of `N`'s.
        syms.retain(|(f, s)| {
            let s = &self.facts(*f).symbols[*s];
            owner.is_none()
                || s.owner_type.is_some()
                || self.around(*f, s.span.start_byte).is_empty()
        });
        if let Some(o) = owner
            && syms.is_empty()
            && self.decls.iter().all(|d| d.name != o)
        {
            let home = self.home(Home::Global);
            self.decls.push(Decl {
                name: o,
                home,
                chain: "".into(),
                parts: Vec::new(),
                kind: TypeKind::Class,
                inside: None,
            });
            self.ghost = Some((self.decls.len() - 1, o));
        }
        let mut declaring: HashSet<usize> = HashSet::new();
        for ((d, name), v) in &self.methods {
            if *name == symbol && v.iter().any(|s| syms.contains(s)) {
                declaring.insert(*d);
            }
        }
        let mut owners = HashSet::new();
        // An owner that overrides the member is asked about its own, not the ones overridden.
        let mut own = HashSet::new();
        if let Some(o) = owner {
            let named: Vec<usize> = (0..self.decls.len())
                .filter(|d| {
                    let d = &self.decls[*d];
                    let meant = |(f, t): &(usize, usize)| {
                        let f = self.facts(*f);
                        let at = f.types[*t].span.start_byte;
                        only.named
                            .is_none_or(|v| v.iter().any(|(p, b)| *p == f.path && *b == at))
                    };
                    d.name == o && (d.parts.is_empty() || d.parts.iter().any(meant))
                })
                .collect();
            for d in named {
                let t = match self.decls[d].kind {
                    // `type A = B`: what it names has the member.
                    TypeKind::TypeAlias => self.norm(&Ty::Inst(d, Vec::new())),
                    _ => Ty::Inst(d, Vec::new()),
                };
                let has = self.member(&t, symbol).and_then(|m| m.decl);
                let hit = match has {
                    Some(b) => declaring.contains(&b) || declaring.is_empty(),
                    None => false,
                };
                if hit || declaring.contains(&d) || (declaring.is_empty() && syms.is_empty()) {
                    owners.insert(d);
                    if let Ty::Inst(a, _) = t {
                        owners.insert(a);
                    }
                    own.extend(has);
                }
            }
        }
        if !own.is_empty() {
            declaring = own;
        }
        let free = (syms.iter()).any(|(f, s)| {
            let s = &self.facts(*f).symbols[*s];
            s.owner_type.is_none() && s.kind != SymbolKind::Variable
        });
        Query {
            symbol,
            owner,
            syms,
            returned,
            owners,
            declaring,
            free,
            pinned: only.home.is_some(),
        }
    }

    /// A verdict on a returned local's use: sure inside its own function only.
    fn of_returned(&self, q: &Query<'_>, fi: usize, c: &CallSite, v: Verdict) -> Verdict {
        let Verdict::Hit(conf, reason) = v else {
            return v;
        };
        if q.returned.is_empty() {
            return Verdict::Hit(conf, reason);
        }
        let at = At::new(fi, c.byte_offset);
        let around = self.around(fi, at.byte);
        let spans = (q.returned.iter())
            .filter(|(f, _)| *f == fi)
            .map(|(f, s)| self.facts(*f).symbols[*s].span);
        let inside = spans.clone().any(|d| {
            let home = self.around(fi, d.start_byte);
            home.first().is_none_or(|h| around.contains(h))
        });
        let bare = c.receiver.is_none();
        let held = self.held(&c.callee_name, at).map(|b| b.decl_byte);
        let own = held.is_some_and(|b| spans.clone().any(|d| d.start_byte <= b && b < d.end_byte));
        // A parameter of a function nearer than the local.
        let given = (around.iter().map(|s| &self.facts(fi).symbols[*s]))
            .take_while(|s| {
                !spans
                    .clone()
                    .any(|d| s.span.start_byte <= d.start_byte && d.end_byte <= s.span.end_byte)
            })
            .any(|s| s.params.iter().any(|p| p.name == c.callee_name));
        match inside && bare {
            true if given => Verdict::No,
            true if own => Verdict::Hit(conf, reason),
            // `const { run } = useCart()` beside it may be the queried one.
            true if self.literal(&c.callee_name, at) => Verdict::No,
            _ => Verdict::Hit(conf.max(Confidence::Probable), reason),
        }
    }

    /// Where a call stands; remembers the type it belongs to when it is written outside of one.
    pub(super) fn stands(&mut self, fi: usize, c: &'a CallSite) -> At {
        let at = At::new(fi, c.byte_offset);
        let f = self.facts(fi);
        let around = |t: &TypeDef| t.span.start_byte <= at.byte && at.byte < t.span.end_byte;
        self.outside = (c.enclosing_type.as_deref())
            .filter(|_| {
                // A template's symbols are its ids and test hooks.
                (c.enclosing_symbol.is_none() || f.lang == LangId::Html)
                    && !f.types.iter().any(around)
            })
            .map(|t| (at, t));
        at
    }

    fn judge(&mut self, q: &Query<'_>, fi: usize, c: &'a CallSite, src: &str) -> Verdict {
        let at = self.stands(fi, c);
        let f = self.facts(fi);
        let Some(recv) = &c.receiver else {
            let made = src.get(c.byte_offset..).unwrap_or("");
            let word =
                |w: &str| (made.strip_prefix(w)).is_some_and(|r| !r.starts_with(super::ident));
            if word("new") || word("super") {
                return self.judge_new(q, c, at);
            }
            // A template's reads and tags; else a receiver the extractor cannot read
            // (`(a, b).f()`) leaves none.
            let template =
                f.lang == LangId::Html && !made.starts_with('(') || self.outside.is_some();
            let bare = bare_written(src, c, &c.callee_name) || made.starts_with(['<', '@']);
            return match bare || template {
                true => self.judge_bare(q, c, at),
                false => self.unknown(q),
            };
        };
        if let ReceiverExpr::Constructed(tag) = recv
            && tag.starts_with('<')
        {
            return self.judge_tag(q, tag, at);
        }
        let Some((ty, how)) = self.expr(recv, at) else {
            let root = match recv {
                ReceiverExpr::Ident(n) => Some(n),
                ReceiverExpr::FieldChain(v) => v.first(),
                _ => None,
            };
            let imported =
                root.is_some_and(|n| matches!(self.bound(n, at), Bind::External | Bind::Import));
            return match imported && q.owner.is_none() && !q.pinned {
                true => probable("unresolved receiver"),
                false if root.is_some_and(|n| self.outside_value(n, at)) => match q.owner {
                    Some(_) => Verdict::No,
                    None => self.unknown(q),
                },
                false => self.unknown(q),
            };
        };
        let how = match (recv, how.as_str()) {
            (ReceiverExpr::Ident(n), "local" | "global")
                if q.owner.is_some() && self.made(n, at).is_some() =>
            {
                if !self.may_hold(q, n, at, &ty) {
                    return Verdict::No;
                }
                how
            }
            _ => how,
        };
        // `obj[key]()`: the key is a value of the running program, its constant's string likely.
        let computed =
            (f.generics.ts_computed.iter()).any(|(b, n)| *b == at.byte && *n == c.callee_name);
        let v = match self.judge_type(q, &ty, &how) {
            Verdict::No => self.judge_structure(q, &ty, &how),
            v => v,
        };
        match (v, recv) {
            (Verdict::Hit(l, r), _) if computed => Verdict::Hit(l.max(Confidence::Probable), r),
            // `util.save()` of `import * as util`.
            (Verdict::Hit(l, r), ReceiverExpr::Ident(n)) if r.starts_with("module (") => {
                Verdict::Hit(l, r.replacen("module", n, 1))
            }
            (v, _) => v,
        }
    }

    /// Whether a name is a package's export or a global of the runtime no file declares
    /// (`localStorage`): its members are not the repository's.
    fn outside_value(&mut self, name: &str, at: At) -> bool {
        match self.bound(name, at) {
            Bind::External => (self.import(at.f, name))
                .is_some_and(|(spec, orig)| self.bind(at.f, spec, orig).foreign),
            Bind::None => super::lib::is_global(name) && self.value(name, at).is_none(),
            _ => false,
        }
    }

    /// `const x: Base = new X()`: what `x` holds, `X`.
    fn made(&mut self, name: &str, at: At) -> Option<Ty> {
        let f = self.facts(at.f);
        let b = (self.around(at.f, at.byte).into_iter())
            .find_map(|s| super::local_with_branches(&f.symbols[s].locals, name, at.byte, false))
            .and_then(|(b, _)| b)
            .or_else(|| self.top_binding(at.f, name, usize::MAX, false))?;
        let (_, class) = (f.generics.ts_const_new.iter()).find(|(d, _)| *d == b.decl_byte)?;
        let at = At::new(at.f, b.decl_byte);
        Some(self.construct(class, at)?.0)
    }

    /// Whether the constant's own class can run the queried member.
    fn may_hold(&mut self, q: &Query<'_>, name: &str, at: At, declared: &Ty) -> bool {
        let Some(Ty::Inst(x, _)) = self.made(name, at) else {
            return true;
        };
        let Ty::Inst(d, _) = self.norm(declared) else {
            return true;
        };
        q.owners.contains(&d)
            || q.owners.contains(&x)
            || (self.ancestors(x).iter()).any(|a| q.owners.contains(a))
            || q.owners.iter().any(|o| self.ancestors(*o).contains(&x))
    }

    /// `Subtype(d, b)`: the declarations up from one.
    pub(super) fn ancestors(&mut self, d: usize) -> HashSet<usize> {
        let mut out = HashSet::new();
        let mut todo = vec![d];
        while let Some(d) = todo.pop() {
            for s in self.supers(d).iter() {
                let parts = match self.norm(s) {
                    Ty::Inter(v) | Ty::Computed(v) | Ty::Union(v) => v,
                    t => vec![t],
                };
                for p in parts {
                    if let Ty::Inst(b, _) = self.norm(&p)
                        && b != d
                        && out.insert(b)
                    {
                        todo.push(b);
                    }
                }
            }
        }
        out
    }

    fn judge_type(&mut self, q: &Query<'_>, ty: &Ty, how: &str) -> Verdict {
        let ty = self.norm(ty);
        let (parts, computed) = match &ty {
            Ty::Union(v) => (v.clone(), false),
            Ty::Computed(v) => (v.clone(), true),
            Ty::Inter(v) => {
                // Every part's members are the value's own.
                let mut unknown = false;
                for p in v.clone() {
                    match self.judge_type(q, &p, how) {
                        Verdict::Hit(c, r) => return Verdict::Hit(c, r),
                        Verdict::Unknown => unknown = true,
                        Verdict::No => {}
                    }
                }
                return match unknown {
                    true => self.unknown(q),
                    false => Verdict::No,
                };
            }
            t => return self.judge_part(q, t, how),
        };
        let mut hits = Vec::new();
        let (mut others, mut unknown, mut outside) = (0, false, false);
        for p in &parts {
            match self.judge_type(q, p, how) {
                Verdict::Hit(c, r) => hits.push((c, r)),
                Verdict::Unknown => unknown = true,
                Verdict::No if matches!(self.norm(p), Ty::Foreign(_)) => outside = true,
                Verdict::No => {
                    others += usize::from(self.member(p, q.symbol).is_some());
                }
            }
        }
        if hits.is_empty() {
            return match unknown || outside && q.owner.is_none() {
                true => self.unknown(q),
                false => Verdict::No,
            };
        }
        // `Context<A> | Context<B>` is one class.
        hits.dedup();
        let unknown = unknown || outside;
        let one = hits.len() == 1 && others == 0 && !unknown;
        let (conf, reason) = hits.swap_remove(0);
        if computed {
            let ty = reason.split(" (").next().unwrap_or(&reason);
            return probable(&format!("{ty} (computed type)"));
        }
        match one || q.owner.is_none() && !unknown {
            true => Verdict::Hit(conf, reason),
            false => Verdict::Hit(conf.max(Confidence::Probable), reason),
        }
    }

    fn unknown(&self, q: &Query<'_>) -> Verdict {
        match q.owner {
            Some(_) => Verdict::Unknown,
            None if q.pinned => Verdict::No,
            None => Verdict::Hit(Confidence::Unresolved, "unresolved receiver".to_string()),
        }
    }

    /// A receiver of one type.
    fn judge_part(&mut self, q: &Query<'_>, t: &Ty, how: &str) -> Verdict {
        let d = match t {
            Ty::Inst(d, _) | Ty::Static(d) => Some(*d),
            Ty::Any | Ty::Var(..) => return self.unknown(q),
            // A type from outside: a repository method of the name is a guess.
            Ty::Foreign(n) => {
                let known = BUILTIN_RECEIVER_TYPES.contains(&&**n);
                return match q.owner.is_none() && !q.pinned && !known {
                    true => probable(&format!("{n} ({how})")),
                    false => Verdict::No,
                };
            }
            Ty::Module(f, spec) if !spec.is_empty() => {
                let b = self.bind(*f, spec, q.symbol);
                if b.external && q.owner.is_none() && !q.pinned {
                    return probable("unresolved receiver");
                }
                None
            }
            _ => None,
        };
        let Some(m) = self.member(t, q.symbol) else {
            // `var app = function () {}; mixin(app, proto)`: JavaScript's functions take members.
            if let Ty::Fun(f, ..) = t
                && self.facts(*f).lang == LangId::JavaScript
                && !matches!(q.symbol, "bind" | "call" | "apply")
            {
                return self.unknown(q);
            }
            return match (d, q.owner) {
                // No declaration in sight has it: the type may be extended out of sight.
                (Some(d), None) => probable(&format!("{} ({how})", self.decls[d].name)),
                _ => Verdict::No,
            };
        };
        if let (Ty::Obj(_), Ty::Sig(sig)) = (t, &m.ty)
            && let Some(o) = self.in_field(q, sig)
        {
            return Verdict::Hit(Confidence::Exact, format!("{o} ({how})"));
        }
        // `return { save: any }`.
        if matches!(t, Ty::Obj(_)) && m.ty == Ty::Any {
            return self.unknown(q);
        }
        let hit = m.syms.iter().any(|s| q.syms.contains(s))
            // `translate = translate;`: a field that holds the queried function.
            || matches!(self.norm(&m.ty), Ty::Fun(f, s, _) if q.free && self.same(q, (f, s)));
        let name = |s: &Self, d: usize| s.decls[d].name.to_string();
        let Some(d) = d else {
            let label = match (t, m.decl) {
                (_, Some(d)) => name(self, d),
                (Ty::Space(_, c), _) => c.to_string(),
                _ => "module".to_string(),
            };
            let label = match (label.as_str(), q.owner) {
                ("module", Some(o)) => o.to_string(),
                _ => label,
            };
            // `d: { save(): void }` takes any object with a `save`.
            let any =
                matches!((t, &m.ty), (Ty::Obj(_), Ty::Sig(_))) && q.owner.is_none() && !q.pinned;
            return match hit {
                true => Verdict::Hit(Confidence::Exact, format!("{label} ({how})")),
                false if any => probable(&format!("object type ({how})")),
                false => Verdict::No,
            };
        };
        let me = name(self, d);
        if q.owner.is_none() {
            return match hit {
                true => Verdict::Hit(Confidence::Exact, format!("{me} ({how})")),
                false => Verdict::No,
            };
        }
        // A namespace merged with a class or function.
        let Some(b) = m.decl else {
            return match hit {
                true => Verdict::Hit(Confidence::Exact, format!("{me} ({how})")),
                false => Verdict::No,
            };
        };
        let up = self.ancestors(d);
        let base = name(self, b);
        let via = || Verdict::Hit(Confidence::Hierarchy, format!("{me} via hierarchy ({how})"));
        if q.owners.contains(&d) {
            return match (q.declaring.contains(&b), b == d) {
                (true, true) => Verdict::Hit(Confidence::Exact, format!("{me} ({how})")),
                (true, false) => Verdict::Hit(
                    Confidence::Hierarchy,
                    format!("{me} ({how}), inherited from {base}"),
                ),
                _ => Verdict::No,
            };
        }
        let below = up.iter().find(|a| q.owners.contains(a)).copied();
        if q.declaring.contains(&b) {
            return match below {
                // The receiver's type is the one whose member the owner inherits.
                None if b == d => via(),
                None => Verdict::No,
                Some(o)
                    if (self.decls[d].kind == TypeKind::Interface)
                        == (self.decls[o].kind == TypeKind::Interface) =>
                {
                    Verdict::Hit(Confidence::Exact, format!("inherited by {me} ({how})"))
                }
                Some(_) => via(),
            };
        }
        // `super.m()` runs the superclass's own.
        if how == "super" {
            return Verdict::No;
        }
        let above = (q.owners.iter()).any(|o| self.ancestors(*o).contains(&d));
        match below {
            _ if above => via(),
            Some(o) if self.decls[o].kind == TypeKind::Interface => via(),
            _ => Verdict::No,
        }
    }

    /// `x: HasM` takes an instance of any class that has all of `HasM`, named or not.
    fn judge_structure(&mut self, q: &Query<'_>, ty: &Ty, how: &str) -> Verdict {
        if q.owner.is_none() {
            return Verdict::No;
        }
        let (parts, conf) = match self.norm(ty) {
            Ty::Union(v) | Ty::Computed(v) => (v, Confidence::Probable),
            t => (vec![t], Confidence::Hierarchy),
        };
        let class = |o: &usize| {
            let d = &self.decls[*o];
            d.kind == TypeKind::Class && !d.parts.is_empty()
        };
        let owners: Vec<usize> = q.owners.iter().copied().filter(class).collect();
        for p in parts {
            let p = self.norm(&p);
            let Some(m) = self.member(&p, q.symbol) else {
                continue;
            };
            let all_optional = |t: &Ty| matches!(t, Ty::Obj(m) if m.iter().all(|m| m.optional));
            let weak = match &p {
                Ty::Inter(v) => v.iter().all(|t| all_optional(&self.norm(t))),
                t => all_optional(t),
            };
            let (name, conf) = match (&m.decl, &p) {
                (Some(_), Ty::Inst(d, _)) | (Some(d), _) => (self.decls[*d].name, conf),
                // One of optional members only fits next to any class.
                (None, _) if weak => continue,
                // `{ m(): void }` written in place names no type: a step weaker than an
                // interface. An object literal's function is its own.
                (None, Ty::Obj(_) | Ty::Inter(_)) if matches!(self.norm(&m.ty), Ty::Sig(s) if s.params[..] != [Ty::Any] || !s.rest) => {
                    ("object type", Confidence::Probable)
                }
                (None, _) => continue,
            };
            if owners.iter().any(|o| self.conforms(*o, &p)) {
                return Verdict::Hit(conf, format!("{name} by structure ({how})"));
            }
        }
        Verdict::No
    }

    /// `interface Host { label: { grab(x: number): boolean } }`: the owner of a queried method an
    /// object type written in a field declares.
    /// shortcut: the type was read as text, so the method is known by its parameters; two fields
    /// with the same method are not told apart until object types keep their place.
    fn in_field(&mut self, q: &Query<'_>, sig: &Sig) -> Option<&'a str> {
        let mut syms: Vec<_> = q.syms.iter().copied().collect();
        syms.sort_unstable();
        for (f, s) in syms {
            let facts = self.facts(f);
            let sym = &facts.symbols[s];
            let within =
                |x: &Span| x.start_byte < sym.span.start_byte && sym.span.end_byte <= x.end_byte;
            let nested = (facts.types.iter())
                .any(|t| within(&t.span) && t.fields.iter().any(|x| within(&x.span)));
            if nested
                && sym.decl.has(MOD_NO_BODY)
                && sym.params.len() == sig.params.len()
                && (0..sig.params.len()).all(|i| self.param(f, s, i) == sig.params[i])
            {
                return sym.owner_type.as_deref();
            }
        }
        None
    }

    /// `<user-card :count>`: a member of the component the tag names.
    fn judge_tag(&mut self, q: &Query<'_>, tag: &str, at: At) -> Verdict {
        let name = tag.trim_matches(['<', '>']);
        if name.starts_with('#') {
            return self.judge_id(q, at);
        }
        // `*ifAdmin` is listed as a use of the name already.
        let star = |src: &str| src.as_bytes().get(at.byte) == Some(&b'*');
        if q.owner.is_none() && name == q.symbol && star(self.files[at.f].1) {
            return Verdict::No;
        }
        // A later round may load its component.
        self.lacked += 1;
        let mut homes = Vec::new();
        if let Some((spec, orig)) = self.import(at.f, name) {
            homes = self.bind(at.f, spec, orig).homes;
        }
        for (fi, (f, _)) in self.files.iter().enumerate() {
            if !homes.is_empty() && homes.iter().all(|h| h.0 != f.path) {
                continue;
            }
            let component = (f.symbols.iter())
                .find(|s| {
                    s.name == name && s.kind == SymbolKind::Function && s.owner_type.is_none()
                })
                .and_then(|s| s.return_type.as_ref());
            let Some(t) = component else {
                continue;
            };
            if let Some(t) = self.type_of(self.file_home[fi], &"".into(), &t.base)
                && let v @ Verdict::Hit(..) = self.judge_part(q, &t, tag)
            {
                return v;
            }
            // Svelte 4: `export let label`.
            let own = |(g, s): &(usize, usize)| {
                *g == fi && f.lang == LangId::Html && f.symbols[*s].owner_type.is_none()
            };
            if q.syms.iter().any(own) {
                return Verdict::Hit(Confidence::Exact, format!("{} ({tag})", t.base));
            }
        }
        // An outside component: a kebab `(gov-click)` is a DOM event, any other name a prop of its.
        match q.owner.is_none() && q.symbol.contains('-') {
            true => Verdict::Hit(Confidence::Exact, "direct call".to_string()),
            false => Verdict::No,
        }
    }

    /// `href="#menu"`, `for="email"`: an element of the page has the id, or one of a page this
    /// one is a part of.
    fn judge_id(&self, q: &Query<'_>, at: At) -> Verdict {
        let is_id = |(f, s): &&(usize, usize)| {
            let f = self.facts(*f);
            f.lang == LangId::Html && f.symbols[*s].signature.contains(" id=\"")
        };
        let ids: Vec<_> = q.syms.iter().filter(is_id).collect();
        if q.owner.is_some() || ids.is_empty() && !q.syms.is_empty() {
            return Verdict::No;
        }
        let conf = match ids.iter().any(|(f, _)| *f == at.f) {
            true => Confidence::Exact,
            false => Confidence::Probable,
        };
        Verdict::Hit(conf, "id reference".to_string())
    }

    fn judge_new(&mut self, q: &Query<'_>, c: &'a CallSite, at: At) -> Verdict {
        let new = || Verdict::Hit(Confidence::Exact, "new".to_string());
        let t = self.made_class(c, at);
        match (t, q.owner) {
            (Some(Ty::Inst(d, _)), None) => match self.decls[d].name == q.symbol {
                true => new(),
                false => Verdict::No,
            },
            (Some(Ty::Inst(d, _)), Some(_)) => match q.owners.contains(&d) {
                true => new(),
                false => Verdict::No,
            },
            // A constructor function.
            (_, None) if c.callee_name == q.symbol => match self.made_name(c, at) {
                Some(n) if n == q.symbol => match self.judge_bare(q, c, at) {
                    Verdict::Hit(conf, _) => Verdict::Hit(conf, "new".to_string()),
                    // `var View = this.get('view')`.
                    _ if matches!(self.value(n, at), Some((Ty::Any, _)))
                        && matches!(self.bound(n, at), Bind::Local) =>
                    {
                        probable("new")
                    }
                    v => v,
                },
                _ => probable("new"),
            },
            _ => Verdict::No,
        }
    }

    /// `a.B` of `new a.B(..)`; none for `super(..)`.
    fn made_name(&self, c: &'a CallSite, at: At) -> Option<&'a str> {
        let src = self.files[at.f].1.get(at.byte..)?.strip_prefix("new")?;
        let text = (src.trim_start())
            .split(['(', '<', ';', ')', ',', '\n'])
            .next()?;
        Some(match text.trim() {
            "" => c.callee_name.as_str(),
            t => t,
        })
    }

    /// The class of `new a.B(..)`, `super(..)`.
    fn made_class(&mut self, c: &'a CallSite, at: At) -> Option<Ty> {
        let Some(text) = self.made_name(c, at) else {
            let (t, _) = self.this(at)?;
            return self.base(&t);
        };
        let t = self.construct(text, at)?.0;
        Some(self.norm(&t))
    }

    fn judge_bare(&mut self, q: &Query<'_>, c: &'a CallSite, at: At) -> Verdict {
        let name = c.callee_name.as_str();
        let renamed = name != q.symbol;
        let v = self.value(name, at);
        let ty = v.map(|(t, h): Typed| (self.norm(&t), h));
        let theirs = matches!(&ty, Some((Ty::Fun(f, s, _), _)) if self.same(q, (*f, *s)));
        if !renamed
            && !q.syms.is_empty()
            && let Some(v) = self.template_own(q, name, at)
        {
            return v;
        }
        if !renamed && !theirs {
            match self.component_own(q, name, at) {
                Some(true) => {
                    let reason = (q.owner).map_or("direct call".into(), |o| format!("{o} (own)"));
                    return Verdict::Hit(Confidence::Exact, reason);
                }
                Some(false) => return Verdict::No,
                None => {}
            }
        }
        match ty {
            Some((Ty::Fun(f, s, _), how)) => {
                if !self.same(q, (f, s)) {
                    return Verdict::No;
                }
                if renamed && super::bound_name(self.facts(at.f), c, q.symbol) {
                    return probable("bound by .bind()");
                }
                // `const match = f as Router['match']; match()` calls the local's value: a
                // written type gives a member's signature, not the member.
                let typed = match self.held(name, at) {
                    Some(b) => matches!(b.source, TypeSource::Explicit(_)),
                    None => self.given_to(name, at),
                };
                if typed && self.facts(f).symbols[s].owner_type.is_some() {
                    return probable("value of the member's type");
                }
                // `const { save } = derived`: the base's member.
                let of = self.facts(f).symbols[s].owner_type.as_deref();
                if let (Some(o), Some(base)) = (q.owner, of)
                    && o != base
                    && !q.free
                {
                    let reason = format!("{base} via hierarchy ({how})");
                    return Verdict::Hit(Confidence::Hierarchy, reason);
                }
                let reason = match (q.owner, renamed) {
                    (Some(_), _) if q.free && how == "import" => "import".to_string(),
                    (Some(_), _) if q.free => "namespace member".to_string(),
                    (Some(o), _) => format!("{o} ({how})"),
                    (None, true) => "import alias".to_string(),
                    (None, false) => "direct call".to_string(),
                };
                Verdict::Hit(Confidence::Exact, reason)
            }
            Some((Ty::Any, _)) | None => match self.bound(name, at) {
                _ if renamed || q.owner.is_some() => Verdict::No,
                // `extends: Login` and `mixins: [Login]` give a component another's methods.
                Bind::None if self.closed(q, at) && self.imports_home(q, at) => {
                    probable("direct call")
                }
                Bind::Local | Bind::None if self.closed(q, at) => Verdict::No,
                // The name of no declaration in sight: a package's, or a function in a function.
                Bind::Local | Bind::External if q.syms.is_empty() && !q.pinned => {
                    match self.given_to(name, at) {
                        true => Verdict::No,
                        false => Verdict::Hit(Confidence::Exact, "direct call".to_string()),
                    }
                }
                // `const { save } = useCart()` may be the queried one.
                Bind::Local if !self.given_to(name, at) && !self.literal(name, at) => {
                    probable("direct call")
                }
                Bind::Local | Bind::External => Verdict::No,
                Bind::Import => probable("direct call"),
                Bind::None => {
                    let f = self.facts(at.f);
                    let global = matches!(self.homes[self.file_home[at.f]], Home::Global);
                    let template = f.lang == LangId::Html || self.outside.is_some();
                    match global || template || !super::is_ts(f) || q.syms.is_empty() {
                        true => Verdict::Hit(Confidence::Exact, "direct call".to_string()),
                        false => probable("direct call"),
                    }
                }
            },
            Some(_) if q.syms.is_empty() && !renamed && q.owner.is_none() => {
                Verdict::Hit(Confidence::Exact, "direct call".to_string())
            }
            Some(_) => Verdict::No,
        }
    }

    /// What a use of the innermost `v-for` variable or slot prop around it is.
    fn template_own(&self, q: &Query<'_>, name: &str, at: At) -> Option<Verdict> {
        let f = self.facts(at.f);
        let (_, decl, _) = (f.generics.ts_template.iter())
            .filter(|(n, _, s)| n == name && s.start_byte <= at.byte && at.byte < s.end_byte)
            .min_by_key(|(_, _, s)| s.end_byte - s.start_byte)?;
        let here =
            |s: &SymbolDef| s.name == name && s.owner_type.is_none() && s.span.start_byte == *decl;
        if f.symbols.iter().any(here) {
            let ours = (q.syms.iter()).any(|(g, s)| *g == at.f && here(&f.symbols[*s]));
            return Some(match ours {
                true => Verdict::Hit(Confidence::Exact, "direct call".to_string()),
                false => Verdict::No,
            });
        }
        // `<slot :toggle="toggle" />`: another component may hand its function on by its name.
        let handed = q.owner.is_none()
            && (q.syms.iter()).any(|(g, s)| {
                let (d, s) = (self.facts(*g), &self.facts(*g).symbols[*s]);
                // Not a style's `.item` or the element of an id.
                let script = !s.signature.starts_with(['.', '#', '<']);
                *g != at.f
                    && is_component(&d.path)
                    && match &s.owner_type {
                        Some(o) => s.kind == SymbolKind::Method && defines_component(&d.path, o),
                        None => s.kind == SymbolKind::Function && script,
                    }
            });
        Some(match handed {
            true => probable("slot prop"),
            false => Verdict::No,
        })
    }

    /// A variable, prop or template variable a component file declares itself, read where no
    /// nearer binding hides it: whether it is a queried one. `None`: the file has none.
    fn component_own(&self, q: &Query<'_>, name: &str, at: At) -> Option<bool> {
        let f = self.facts(at.f);
        if !is_component(&f.path) {
            return None;
        }
        let near = self.around(at.f, at.byte).iter().any(|s| {
            let s = &f.symbols[*s];
            super::local_with_branches(&s.locals, name, at.byte, false).is_some()
                || s.params.iter().any(|p| p.name == name)
        });
        if near || self.top_binding(at.f, name, at.byte, true).is_some() {
            return None;
        }
        // `const { status } = useStatus()` hides the prop `status`; the names a script takes from
        // `defineProps()` are the props.
        let hidden = self
            .top_binding(at.f, name, usize::MAX, false)
            .is_some_and(|b| {
                let calls = f.calls.iter().filter(|c| c.byte_offset > b.decl_byte);
                (calls.min_by_key(|c| c.byte_offset)).is_none_or(|c| {
                    !matches!(c.callee_name.as_str(), "defineProps" | "withDefaults")
                })
            });
        let mut own: Vec<usize> = (0..f.symbols.len())
            .filter(|i| {
                let s = &f.symbols[*i];
                s.name == name
                    && (s.kind == SymbolKind::Variable
                        || s.kind == SymbolKind::Method
                            && (s.owner_type.as_ref())
                                .is_some_and(|o| defines_component(&f.path, o)))
                    // One of an element the use is not in.
                    && !(f.generics.ts_template.iter())
                        .any(|(n, d, _)| n == name && *d == s.span.start_byte)
                    && match s.owner_type {
                        Some(_) => !hidden,
                        None => self.around(at.f, s.span.start_byte).is_empty(),
                    }
            })
            .collect();
        if own.iter().any(|i| f.symbols[*i].owner_type.is_none()) {
            own.retain(|i| f.symbols[*i].owner_type.is_none());
        }
        (!own.is_empty()).then(|| own.iter().any(|i| q.syms.contains(&(at.f, *i))))
    }

    /// Whether every queried definition is private to another component: what a single-file
    /// component declares is in sight in that file only, unless imported. The component itself,
    /// the file's first line, is not.
    fn closed(&self, q: &Query<'_>, at: At) -> bool {
        !q.syms.is_empty()
            && (q.syms.iter()).all(|(f, s)| {
                let d = self.facts(*f);
                *f != at.f && is_component(&d.path) && d.symbols[*s].span.start_byte > 0
            })
    }

    /// Whether the file imports a component that declares a queried definition.
    fn imports_home(&self, q: &Query<'_>, at: At) -> bool {
        (q.syms.iter())
            .filter_map(|(f, _)| self.facts(*f).path.file_name()?.to_str())
            .any(|n| (self.facts(at.f).imports.iter()).any(|i| i.module_path.ends_with(n)))
    }

    /// Whether a function is one of the queried ones or an overload beside one.
    fn same(&self, q: &Query<'_>, (f, s): (usize, usize)) -> bool {
        let me = &self.facts(f).symbols[s];
        q.syms.contains(&(f, s))
            || q.syms.iter().any(|(g, t)| {
                let x = &self.facts(*g).symbols[*t];
                *g == f
                    && x.name == me.name
                    && x.owner_type == me.owner_type
                    && self.around(f, x.span.start_byte) == self.around(f, me.span.start_byte)
                    && self.spaces(f, x.span.start_byte) == self.spaces(f, me.span.start_byte)
            })
    }

    /// The binding a name has in the functions around it.
    fn held(&self, name: &str, at: At) -> Option<&'a LocalBinding> {
        let f = self.facts(at.f);
        (self.around(at.f, at.byte).into_iter())
            .find_map(|s| super::local_with_branches(&f.symbols[s].locals, name, at.byte, false))
            .and_then(|(b, _)| b)
            .or_else(|| self.top_binding(at.f, name, at.byte, true))
    }

    /// Whether a name is a parameter of a function around it.
    fn given_to(&self, name: &str, at: At) -> bool {
        match self.held(name, at) {
            Some(b) => matches!(
                b.source,
                TypeSource::CallbackParam { .. } | TypeSource::Within { .. }
            ),
            None => (self.around(at.f, at.byte).iter()).any(|s| {
                self.facts(at.f).symbols[*s]
                    .params
                    .iter()
                    .any(|p| p.name == name)
            }),
        }
    }

    /// Whether a name is bound to a function written there: `const save = () => ..`.
    fn literal(&self, name: &str, at: At) -> bool {
        self.held(&format!("{name}()"), at).is_some()
    }

    pub(super) fn bound(&mut self, name: &str, at: At) -> Bind {
        let f = self.facts(at.f);
        let local = self.around(at.f, at.byte).iter().any(|s| {
            let s = &f.symbols[*s];
            super::local_with_branches(&s.locals, name, at.byte, false).is_some()
                || s.params.iter().any(|p| p.name == name)
        });
        if local || self.top_binding(at.f, name, at.byte, true).is_some() {
            return Bind::Local;
        }
        let Some((spec, orig)) = self.import(at.f, name) else {
            return match self.top_binding(at.f, name, usize::MAX, false) {
                Some(_) => Bind::Local,
                None => Bind::None,
            };
        };
        match self.bind(at.f, spec, orig) {
            b if b.external => Bind::External,
            _ => Bind::Import,
        }
    }
}

fn probable(reason: &str) -> Verdict {
    Verdict::Hit(Confidence::Probable, reason.to_string())
}
