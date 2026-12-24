//! TypeScript type texts: `Written(text) -> Ty`, a structural reading with no name looked up.

use std::cell::Cell;
use std::rc::Rc;

/// A type. Names stay unresolved ([`Ty::Ref`]) until a rule needs what they mean.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Ty {
    /// Nothing is known of it (`any`, `unknown`, an expression no rule types).
    Any,
    /// `null`, `undefined`, `void`, `never`.
    Nil,
    /// A name written in file `.0` at byte `.1`, with its arguments.
    Ref(usize, usize, Rc<str>, Vec<Ty>),
    /// A type parameter in scope, and its bound.
    Var(Rc<str>, Option<Box<Ty>>),
    /// An instance of a declaration, and the class, enum or const object itself.
    Inst(usize, Vec<Ty>),
    Static(usize),
    /// A namespace of a home (`Home` index) by its dotted path.
    Space(usize, Rc<str>),
    /// `import * as m`: the importing file and the specifier.
    Module(usize, Rc<str>),
    /// A declared function (file, symbol) with what its owner's type parameters are.
    Fun(usize, usize, Rc<Env>),
    Sig(Rc<Sig>),
    Obj(Rc<Vec<Member>>),
    Array(Box<Ty>),
    Tuple(Vec<Ty>),
    /// A type of the language or its library (`Map<K, V>`, `string`).
    Lib(Rc<str>, Vec<Ty>),
    /// A type of this name that the repository does not declare.
    Foreign(Rc<str>),
    Union(Vec<Ty>),
    Inter(Vec<Ty>),
    /// A type computed from these (`Partial<T>`, a mapped or conditional type).
    Computed(Vec<Ty>),
}

pub(super) type Env = Vec<(Rc<str>, Ty)>;

/// A written function or constructor type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Sig {
    pub(super) params: Vec<Ty>,
    /// The last parameter is `...rest`.
    pub(super) rest: bool,
    pub(super) ret: Ty,
    pub(super) ctor: bool,
}

/// A member of an object type; an index signature is named `[]`, a call signature ``.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Member {
    pub(super) name: String,
    pub(super) ty: Ty,
    pub(super) optional: bool,
}

/// Where a text is written, and the type parameters in scope there with their bounds.
pub(super) struct Scope<'s> {
    pub(super) file: usize,
    pub(super) at: usize,
    pub(super) vars: &'s [(Rc<str>, Option<String>)],
}

/// Types nested deeper than this are read as unknown (generated declarations).
const MAX_NEST: u8 = 24;

/// Splits `s` at `sep` outside brackets, braces and quotes (`=>` closes no `<`).
pub(super) fn split(s: &str, seps: &[char]) -> Vec<String> {
    let mut out = Vec::new();
    let mut start = 0;
    scan(s, |i, c, depth| {
        if depth == 0 && seps.contains(&c) {
            out.push(s[start..i].to_string());
            start = i + c.len_utf8();
        }
        false
    });
    out.push(s[start..].to_string());
    out
}

/// Calls `f(byte, char, depth)` for each character outside quotes, an opening bracket with the
/// depth around it and a closing one with the depth it returns to; stops when `f` says so.
fn scan(s: &str, mut f: impl FnMut(usize, char, i32) -> bool) {
    let mut depth = 0i32;
    let mut quote: Option<char> = None;
    let mut prev = ' ';
    for (i, c) in s.char_indices() {
        if let Some(q) = quote {
            if c == q && prev != '\\' {
                quote = None;
            }
        } else {
            let stop = match c {
                '"' | '\'' | '`' => {
                    quote = Some(c);
                    f(i, c, depth)
                }
                '(' | '[' | '{' | '<' => {
                    depth += 1;
                    f(i, c, depth - 1)
                }
                '>' if prev == '=' => f(i, c, depth),
                ')' | ']' | '}' | '>' => {
                    depth = (depth - 1).max(0);
                    f(i, c, depth)
                }
                _ => f(i, c, depth),
            };
            if stop {
                return;
            }
        }
        prev = c;
    }
}

/// The byte of the bracket closing the one `s` starts with.
pub(super) fn close(s: &str) -> Option<usize> {
    let mut end = None;
    scan(s, |i, c, depth| {
        let hit = i > 0 && depth == 0 && matches!(c, ')' | ']' | '}' | '>');
        if hit {
            end = Some(i);
        }
        hit
    });
    end
}

/// The byte `word` starts at outside brackets, as a word of its own.
fn find_word(s: &str, word: &str) -> Option<usize> {
    let mut at = None;
    scan(s, |i, _, depth| {
        let hit = depth == 0
            && s[i..].starts_with(word)
            && s[..i].ends_with(|c: char| !ident(c))
            && s[i + word.len()..].starts_with(|c: char| !ident(c));
        if hit {
            at = Some(i);
        }
        hit
    });
    at
}

pub(super) fn ident(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '$'
}

/// `s` without line and block comments (only when it has any).
fn uncommented(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(i) = rest.find("//").into_iter().chain(rest.find("/*")).min() {
        out.push_str(&rest[..i]);
        let end = if rest[i..].starts_with("//") {
            rest[i..].find('\n')
        } else {
            rest[i..].find("*/").map(|e| e + 2)
        };
        rest = end.map_or("", |e| &rest[i + e..]);
    }
    out.push_str(rest);
    out
}

fn words<'t>(s: &'t str, word: &str) -> Option<&'t str> {
    let r = s.strip_prefix(word)?;
    r.starts_with(|c: char| c.is_whitespace() || c == '(' || c == '[' || c == '{')
        .then(|| r.trim_start())
}

pub(super) fn parse(s: &str, sc: &Scope<'_>) -> Ty {
    if (s.contains("//") || s.contains("/*")) && !s.contains(['"', '\'', '`']) {
        return parse_at(&uncommented(s), sc, 0);
    }
    parse_at(s, sc, 0)
}

fn parse_at(s: &str, sc: &Scope<'_>, nest: u8) -> Ty {
    let go = |t: &str| parse_at(t, sc, nest + 1);
    let mut s = s.trim();
    while let Some(r) = s.strip_prefix(['|', '&']) {
        s = r.trim_start();
    }
    if s.is_empty() || nest > MAX_NEST {
        return Ty::Any;
    }
    for skip in ["readonly", "unique", "infer"] {
        if let Some(r) = words(s, skip) {
            return go(r);
        }
    }
    // A type's recorded text may have lost its spaces: `readonlystring[]`.
    if let Some(r) = s.strip_prefix("readonly").filter(|r| r.ends_with(']')) {
        return go(r);
    }
    if words(s, "asserts").is_some() {
        return Ty::Nil;
    }
    // `(a: A) => R`, `<T>(a: T) => R`, `new (..) => R`: `=>` binds weaker than `|`.
    let (ctor, f) = match words(s, "abstract").unwrap_or(s) {
        r if words(r, "new").is_some() => (true, words(r, "new").unwrap_or(r)),
        _ => (false, s),
    };
    let head = if f.starts_with('<') {
        close(f).map_or(f, |i| f[i + 1..].trim_start())
    } else {
        f
    };
    if head.starts_with('(')
        && let Some(i) = close(head)
        && let Some(ret) = head[i + 1..].trim_start().strip_prefix("=>")
    {
        // The function's own type parameters: free variables to infer.
        let own: Vec<(Rc<str>, Option<String>)> = (f.strip_suffix(head).map(str::trim))
            .and_then(|t| t.strip_prefix('<')?.strip_suffix('>'))
            .map(|t| split(t, &[',']))
            .unwrap_or_default()
            .iter()
            .filter_map(|p| {
                let (n, b) = match p.split_once(" extends ") {
                    Some((n, b)) => (n, Some(b.split(" = ").next().unwrap_or(b).to_string())),
                    None => (p.split('=').next().unwrap_or(p), None),
                };
                (!n.trim().is_empty()).then(|| (n.trim().into(), b))
            })
            .collect();
        let vars = [own.as_slice(), sc.vars].concat();
        let inner = Scope { vars: &vars, ..*sc };
        return Ty::Sig(Rc::new(sig(&head[1..i], ret, &inner, ctor, nest)));
    }
    // `x is T`, `T extends U ? A : B`.
    if let Some(i) = find_word(s, "is")
        && s[..i].trim().chars().all(ident)
    {
        return Ty::Lib("boolean".into(), Vec::new());
    }
    if find_word(s, "extends").is_some()
        && let [_, arms] = &split(s, &['?'])[..]
        && let Some((a, b)) = conditional_arms(arms)
    {
        return Ty::Computed(vec![go(a), go(b)]);
    }
    let parts = split(s, &['|']);
    if parts.len() > 1 {
        return union(parts.iter().map(|p| go(p)).collect());
    }
    let parts = split(s, &['&']);
    if parts.len() > 1 {
        return Ty::Inter(parts.iter().map(|p| go(p)).collect());
    }
    if words(s, "keyof").is_some() {
        return Ty::Lib("string".into(), Vec::new());
    }
    // `T[]`, `T["k"]`, `T[number]`.
    if s.ends_with(']') {
        let mut open = None;
        scan(s, |i, c, depth| {
            if c == '[' && depth == 0 {
                open = Some(i);
            }
            false
        });
        if let Some(i) = open.filter(|i| *i > 0) {
            let key = s[i + 1..s.len() - 1].trim();
            let of = go(&s[..i]);
            return match key {
                "" => Ty::Array(Box::new(of)),
                _ => Ty::Lib(
                    "[]".into(),
                    vec![of, literal_key(key).unwrap_or_else(|| go(key))],
                ),
            };
        }
    }
    if s.starts_with('(') && s.ends_with(')') {
        return go(&s[1..s.len() - 1]);
    }
    if let Some(r) = words(s, "typeof").or_else(|| s.strip_prefix("typeof ")) {
        return Ty::Ref(
            sc.file,
            sc.at,
            format!("typeof {}", r.trim()).into(),
            Vec::new(),
        );
    }
    if s.starts_with('[') && s.ends_with(']') {
        let mut items = split(&s[1..s.len() - 1], &[',']);
        items.retain(|p| !p.trim().is_empty());
        // A spread before the last fixed element stays as `...` for `norm` to expand in place; a
        // type parameter (`[...middleware: M, handler: H]`) may be empty, so it is dropped.
        let spread = |p: &str| p.trim().starts_with("...");
        let fixed = items.iter().rposition(|p| !spread(p)).unwrap_or(0);
        let element = |(i, p): (usize, &String)| {
            let lead = i < fixed && spread(p);
            let p = p.trim().trim_start_matches("...");
            // `[name: T, other?: U]`.
            let named = split(p, &[':']);
            let text = match &named[..] {
                [n, _, ..] if n.trim().trim_end_matches('?').chars().all(ident) => {
                    &p[n.len() + 1..]
                }
                _ => p.trim_end_matches('?'),
            };
            match lead {
                true if sc.vars.iter().any(|v| *v.0 == *text.trim()) => None,
                true => Some(Ty::Lib("...".into(), vec![go(text)])),
                false => Some(go(text)),
            }
        };
        return Ty::Tuple(items.iter().enumerate().filter_map(element).collect());
    }
    if s.starts_with('{') && s.ends_with('}') {
        return object(&s[1..s.len() - 1], sc, nest);
    }
    if s.starts_with(['"', '\'', '`']) {
        return Ty::Lib("string".into(), Vec::new());
    }
    if s.starts_with(|c: char| c.is_ascii_digit() || c == '-') {
        return Ty::Lib("number".into(), Vec::new());
    }
    match s {
        "any" | "unknown" | "object" => return Ty::Any,
        "null" | "undefined" | "void" | "never" => return Ty::Nil,
        "true" | "false" | "boolean" => return Ty::Lib("boolean".into(), Vec::new()),
        "string" | "number" | "bigint" | "symbol" => return Ty::Lib(s.into(), Vec::new()),
        _ => {}
    }
    // `import("m").A`: the parenthesis belongs to the name.
    let from = s
        .find(')')
        .filter(|_| s.starts_with("import("))
        .unwrap_or(0);
    let (name, args) = match s[from..].find('<') {
        Some(i) if s.ends_with('>') => {
            let args = split(&s[from + i + 1..s.len() - 1], &[',']);
            let args = args.iter().filter(|a| !a.trim().is_empty());
            (s[..from + i].trim(), args.map(|a| go(a)).collect())
        }
        _ => (s, Vec::new()),
    };
    if let Some((v, bound)) = sc.vars.iter().find(|(v, _)| **v == *name) {
        // A bound may name the parameter itself (`T extends Base<T>`).
        let outer: Vec<_> = (sc.vars.iter()).filter(|(o, _)| o != v).cloned().collect();
        let inner = Scope {
            vars: &outer,
            ..*sc
        };
        let bound = bound
            .as_ref()
            .map(|b| Box::new(parse_at(b, &inner, nest + 1)));
        return Ty::Var(v.clone(), bound);
    }
    let named = from > 0
        || name
            .chars()
            .all(|c| ident(c) || c == '.' || c.is_whitespace());
    if !named {
        return Ty::Any;
    }
    let name: String = name.chars().filter(|c| !c.is_whitespace()).collect();
    Ty::Ref(sc.file, sc.at, name.into(), args)
}

/// `"k"` in `T["k"]`, kept as a name.
fn literal_key(key: &str) -> Option<Ty> {
    let k = key.strip_prefix(['"', '\''])?.strip_suffix(['"', '\''])?;
    Some(Ty::Lib(format!("\"{k}").into(), Vec::new()))
}

/// `A : B` of a conditional type's arms, split at the colon that pairs with its `?`.
fn conditional_arms(arms: &str) -> Option<(&str, &str)> {
    let i = split(arms, &[':']).first()?.len();
    Some((arms.get(..i)?, arms.get(i + 1..)?))
}

pub(super) fn union(parts: Vec<Ty>) -> Ty {
    let mut out: Vec<Ty> = Vec::new();
    for p in parts {
        for p in match p {
            Ty::Union(v) => v,
            p => vec![p],
        } {
            if p != Ty::Nil && !out.contains(&p) {
                out.push(p);
            }
        }
    }
    match out.len() {
        0 => Ty::Nil,
        1 => out.pop().unwrap_or(Ty::Nil),
        _ => Ty::Union(out),
    }
}

/// The results of overloads no argument tells apart. One class with several arguments is one
/// part, so a chain of such calls does not multiply.
pub(super) fn merged(parts: Vec<Ty>) -> Ty {
    let mut out: Vec<Ty> = Vec::new();
    for p in parts {
        let same = out.iter_mut().find_map(|o| match (o, &p) {
            (Ty::Inst(d, a), Ty::Inst(e, b)) if d == e => Some((a, b)),
            _ => None,
        });
        match same {
            Some((a, b)) if a != b => {
                a.truncate(b.len());
                for (x, _) in a.iter_mut().zip(b).filter(|(x, y)| *x != *y) {
                    *x = Ty::Any;
                }
            }
            Some(_) => {}
            None => out.push(p),
        }
    }
    union(out)
}

fn sig(params: &str, ret: &str, sc: &Scope<'_>, ctor: bool, nest: u8) -> Sig {
    let items: Vec<String> = (split(params, &[',']).into_iter())
        .filter(|p| !p.trim().is_empty())
        .collect();
    let rest = items.last().is_some_and(|p| p.trim().starts_with("..."));
    let params = (items.iter())
        .map(|p| {
            let i = split(p, &[':']).first().map_or(p.len(), String::len);
            p.get(i + 1..)
                .map_or(Ty::Any, |t| parse_at(t, sc, nest + 1))
        })
        .collect();
    Sig {
        params,
        rest,
        ret: parse_at(ret, sc, nest + 1),
        ctor,
    }
}

/// The members between an object type's braces (or an interface's: its index signatures).
pub(super) fn object(body: &str, sc: &Scope<'_>, nest: u8) -> Ty {
    let mut out = Vec::new();
    // A type may go on in the next line (`a:\n  | A\n  | B`).
    let mut items: Vec<String> = Vec::new();
    for m in split(body, &[';', ',', '\n']) {
        let more = m.trim_start().starts_with(['|', '&']);
        match items.last_mut() {
            Some(l) if more || l.trim_end().ends_with([':', '|', '&']) => l.push_str(&m),
            _ => items.push(m),
        }
    }
    for m in &items {
        let mut m = m.trim();
        for skip in ["readonly", "-readonly", "+readonly", "get", "set"] {
            m = m
                .strip_prefix(skip)
                .filter(|r| r.starts_with([' ', '[']))
                .map_or(m, str::trim_start);
        }
        if m.is_empty() {
            continue;
        }
        if m.starts_with('[')
            && let Some(i) = close(m)
        {
            let (key, val) = (&m[1..i], m[i + 1..].trim_start_matches(['?', '-', '+']));
            let val = val.trim_start().strip_prefix(':').unwrap_or("");
            let keys = find_word(key, "in");
            // `[K in keyof T]: T[K]` has T's members.
            if let Some(k) = keys
                && let Some(of) = key[k + 2..].trim().strip_prefix("keyof ")
                && val.contains(&format!("[{}]", key[..k].trim()))
            {
                return Ty::Computed(vec![parse_at(of, sc, nest + 1)]);
            }
            // `[k: string]: V`; `[Symbol.iterator]` is a member by a computed name.
            if keys.is_some() || key.contains(':') {
                out.push(Member {
                    name: "[]".to_string(),
                    ty: parse_at(val, sc, nest + 1),
                    optional: false,
                });
            }
            continue;
        }
        let end = (m.char_indices())
            .find(|&(_, c)| matches!(c, ':' | '(' | '<' | '?'))
            .map_or(m.len(), |(i, _)| i);
        let name = m[..end].trim().trim_matches(['"', '\'']);
        let rest = m[end..].trim_start_matches('?').trim_start();
        let ty = if let Some(t) = rest.strip_prefix(':') {
            parse_at(t, sc, nest + 1)
        } else if let Some(open) = rest.find('(')
            && let Some(i) = close(&rest[open..])
        {
            let ret = rest[open + i + 1..].trim_start().strip_prefix(':');
            Ty::Sig(Rc::new(sig(
                &rest[open + 1..open + i],
                ret.unwrap_or(""),
                sc,
                name == "new",
                nest,
            )))
        } else {
            continue;
        };
        out.push(Member {
            name: name.to_string(),
            ty,
            optional: m[end..].starts_with('?'),
        });
    }
    Ty::Obj(Rc::new(out))
}

/// Nodes of one substituted type: generic types that name each other would grow without end.
const MAX_NODES: usize = 2000;

/// `t` with the variables of `env` replaced; past [`MAX_NODES`] its parts are unknown.
pub(super) fn subst(t: &Ty, env: &Env) -> Ty {
    match env.is_empty() {
        true => t.clone(),
        false => subst_at(t, env, 0, &Cell::new(MAX_NODES)),
    }
}

/// Takes a type's nodes off what is left; whether they fit.
fn spend(t: &Ty, left: &Cell<usize>) -> bool {
    let Some(n) = left.get().checked_sub(1) else {
        return false;
    };
    left.set(n);
    let all = |v: &[Ty]| v.iter().all(|t| spend(t, left));
    match t {
        Ty::Var(_, Some(b)) | Ty::Array(b) => spend(b, left),
        Ty::Ref(.., v) | Ty::Inst(_, v) | Ty::Lib(_, v) => all(v),
        Ty::Tuple(v) | Ty::Union(v) | Ty::Inter(v) | Ty::Computed(v) => all(v),
        Ty::Fun(.., own) => own.iter().all(|(_, t)| spend(t, left)),
        Ty::Sig(s) => all(&s.params) && spend(&s.ret, left),
        Ty::Obj(m) => m.iter().all(|m| spend(&m.ty, left)),
        _ => true,
    }
}

fn subst_at(t: &Ty, env: &Env, nest: u8, left: &Cell<usize>) -> Ty {
    let Some(n) = left.get().checked_sub(1).filter(|_| nest <= MAX_NEST) else {
        return Ty::Any;
    };
    left.set(n);
    let go = |t: &Ty| subst_at(t, env, nest + 1, left);
    let all = |v: &[Ty]| v.iter().map(go).collect::<Vec<_>>();
    match t {
        Ty::Var(v, bound) => match env.iter().find(|(n, _)| n == v) {
            Some((_, t)) if spend(t, left) => t.clone(),
            Some(_) => Ty::Any,
            None => Ty::Var(v.clone(), bound.as_ref().map(|b| Box::new(go(b)))),
        },
        Ty::Ref(f, a, n, args) => Ty::Ref(*f, *a, n.clone(), all(args)),
        Ty::Inst(d, args) => Ty::Inst(*d, all(args)),
        Ty::Fun(f, s, own) => {
            let own = own.iter().map(|(n, t)| (n.clone(), go(t))).collect();
            Ty::Fun(*f, *s, Rc::new(own))
        }
        Ty::Sig(s) => Ty::Sig(Rc::new(Sig {
            params: all(&s.params),
            ret: go(&s.ret),
            ..**s
        })),
        Ty::Obj(m) => Ty::Obj(Rc::new(
            (m.iter())
                .map(|m| Member {
                    name: m.name.clone(),
                    ty: go(&m.ty),
                    optional: m.optional,
                })
                .collect(),
        )),
        Ty::Array(e) => Ty::Array(Box::new(go(e))),
        Ty::Tuple(v) => Ty::Tuple(all(v)),
        Ty::Lib(n, v) => Ty::Lib(n.clone(), all(v)),
        Ty::Union(v) => union(all(v)),
        Ty::Inter(v) => Ty::Inter(all(v)),
        Ty::Computed(v) => Ty::Computed(all(v)),
        _ => t.clone(),
    }
}
