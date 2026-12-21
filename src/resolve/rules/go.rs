//! Go-specific syntax helpers for embedding, generics, signatures, and call arguments.

use std::borrow::Cow;
use std::path::Path;

use super::types::closing;
use crate::ir::{FileFacts, ParamDef, ReceiverExpr, TypeRef, split_top_level};
use crate::resolve::origin::go_package_clause;

/// Go: a function's first result type, what `x := f()` and `x, err := f()` bind `x` to:
/// `(*T, error)` gives `*T`, a named `(t *T, err error)` gives `*T`.
/// The qualified name `q.sup` a Go type's body `body` embeds, written as a field of its own
/// (after `{`, `;` or a line break, maybe behind `*`, and ending the field).
pub(super) fn go_embedded<'s>(body: &'s str, sup: &str) -> Option<&'s str> {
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
pub(super) fn go_pkg<'a>(f: &'a FileFacts, src: &str) -> Cow<'a, str> {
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
pub(super) fn go_under<'s>(body: &'s str, name: &str) -> Option<&'s str> {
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

pub(super) const GO_BASIC: &[&str] = &[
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
pub(super) fn go_core(body: &str, name: &str) -> Option<String> {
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
pub(super) fn go_tparams(sig: &str) -> Vec<(&str, &str)> {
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
pub(super) fn go_tparam_subst(t: &str, tps: &[(&str, &str)]) -> Option<String> {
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

pub(super) fn raw_results(t: &Option<TypeRef>) -> &str {
    t.as_ref().map_or("", |t| t.raw.as_str())
}

/// Go: what a method's signature must share with an interface's for it to satisfy it, the
/// parameter types and the number of results.
/// shortcut: result types are not compared (named results make the text differ), nor are type
/// aliases (`byte`/`uint8`) in parameters; compare them if a wrong implementer shows up.
/// A Go type reduced to its shape, see `go_sigs_compatible`.
pub(super) fn go_type_shape(t: &str) -> String {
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

pub(super) fn go_method_sig(params: &[ParamDef], results: &str) -> String {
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
pub(super) fn go_sigs_compatible(a: &str, b: &str) -> bool {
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

pub(super) fn go_result(raw: &str) -> &str {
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
pub(super) fn go_literal(src: &str, at: usize, name: &str) -> bool {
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
pub(super) fn go_call_args<'s>(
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
