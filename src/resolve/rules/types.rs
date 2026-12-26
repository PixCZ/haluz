//! Type text parsing helpers and wrapper/method name tables.

use super::go::go_result;
use crate::ir::split_top_level;
use crate::text::is_ident;

pub(super) const WRAPPERS: &[&str] = &[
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
    "ResponseEntity",
    "HttpEntity",
];
/// C++'s own: a class of the repository named like another language's wrapper (`Box<T>`,
/// `Result<T>`) has its own methods.
pub(super) const CXX_WRAPPERS: &[&str] = &[
    "shared_ptr",
    "unique_ptr",
    "weak_ptr",
    "optional",
    "QSharedPointer",
    "QScopedPointer",
    "QWeakPointer",
    "QPointer",
];
pub(super) const PASSTHROUGH: &[&str] = &[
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
/// Rust: methods the std collections and iterators have themselves (beside `ELEM_METHODS` and
/// `PASSTHROUGH`): `v.len()` and `v[0].len()` read alike, so an element guess is only `probable`.
pub(super) const RUST_COLL_OWN: &[&str] = &[
    "len",
    "is_empty",
    "clear",
    "push",
    "push_back",
    "push_front",
    "pop_back",
    "pop_front",
    "insert",
    "remove",
    "contains",
    "contains_key",
    "entry",
    "keys",
    "values",
    "values_mut",
    "extend",
    "append",
    "drain",
    "retain",
    "truncate",
    "resize",
    "reserve",
    "capacity",
    "swap",
    "sort_by",
    "sort_by_key",
    "dedup",
    "split_at",
    "split_off",
    "chunks",
    "windows",
    "join",
    "starts_with",
    "ends_with",
    "binary_search",
    "to_vec",
    "as_slice",
    "front",
    "back",
    "last_mut",
    "map",
    "filter_map",
    "flat_map",
    "for_each",
    "count",
    "collect",
    "fold",
    "any",
    "all",
    "find_map",
    "position",
    "nth",
    "sum",
    "max",
    "min",
    "zip",
    "chain",
    "enumerate",
    "rev",
    "peekable",
];
pub(super) const ELEM_METHODS: &[&str] = &[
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
/// C++: [`ELEM_METHODS`] of the standard library's and Qt's containers; an iterator reads as
/// the element it points to.
pub(super) const CXX_ELEM_METHODS: &[&str] = &[
    "front",
    "back",
    "top",
    "value",
    "constFirst",
    "constLast",
    "takeFirst",
    "takeLast",
    "takeAt",
    "take",
    "dequeue",
    "begin",
    "cbegin",
    "constBegin",
    "constFind",
];
/// Java: the types of `java.lang` a file names without an import: outside types, where a
/// name no loaded file declares may otherwise be a type of the file's own package.
pub(super) const JAVA_LANG: &[&str] = &[
    "Object",
    "String",
    "StringBuilder",
    "StringBuffer",
    "CharSequence",
    "Math",
    "StrictMath",
    "System",
    "Runtime",
    "Thread",
    "ThreadLocal",
    "Process",
    "ProcessBuilder",
    "Class",
    "ClassLoader",
    "Enum",
    "Record",
    "Number",
    "Integer",
    "Long",
    "Short",
    "Byte",
    "Double",
    "Float",
    "Character",
    "Boolean",
    "Void",
    "Iterable",
    "Comparable",
    "Runnable",
    "AutoCloseable",
    "Throwable",
    "Exception",
    "RuntimeException",
    "Error",
    "StackTraceElement",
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

pub(super) fn base_name(t: &str) -> &str {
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

pub(super) fn targ_raw(t: &str, i: usize) -> Option<&str> {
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
        // Rust `Iterator<Item = T>`
        .map(|a| match a.strip_prefix("Item").map(str::trim_start) {
            Some(of) => of.strip_prefix('=').map_or(a, str::trim_start),
            None => a,
        })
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
        // A Go interface literal is one type; its `|` joins type terms, not union members.
        let literal = t.starts_with("interface") && t.ends_with('}');
        if !literal
            && t.contains('|')
            && targ_open(t).is_none_or(|o| t.find('|').is_some_and(|b| b < o))
        {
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

pub(super) fn head(t: &str, cxx: bool) -> &str {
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
pub(super) fn parts(t: &str, cxx: bool) -> Parts<'_> {
    // A plain name, most strings of a run, is its own head and has no other part.
    if t.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return (t, None, Vec::new(), None, None, None);
    }
    let p = peel(t, cxx);
    let args = (0..).map_while(|j| targ_raw(p, j)).collect();
    let k = key(t).filter(|_| !cxx);
    (
        head(t, cxx),
        elem(t, cxx).filter(|e| head(e, cxx) != "_"),
        args,
        // Of `Option<Vec<_>>` neither the vector nor its element is the type to go by.
        held(t).filter(|h| !cxx && !elem(h, cxx).is_some_and(|e| head(e, cxx) == "_")),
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
pub(super) fn sole_targ(t: &str) -> Option<&str> {
    let t = t.trim_start_matches('*');
    targ_raw(t, 0).filter(|_| t.ends_with(']') && targ_raw(t, 1).is_none())
}

/// Rust: the `i`-th element of a tuple type `(T0, T1, ..)`, `None` when `t` is no tuple or the
/// element is missing or `_`.
pub(in crate::resolve) fn tuple_elem(t: &str, i: usize) -> Option<&str> {
    let t = t.trim().trim_start_matches('&').trim_start();
    let t = t.strip_prefix("mut ").unwrap_or(t);
    if closing(t, 0)? + 1 != t.len() {
        return None;
    }
    let e = split_top_level(t.get(1..t.len() - 1)?, ',').get(i)?.trim();
    (!e.is_empty() && e != "_").then_some(e)
}

/// Rust: `T` of `W<T>`, what a wrapper declared elsewhere (`Json<T>`) holds as its field `0`.
pub(in crate::resolve) fn wrapper_arg(t: &str) -> Option<&str> {
    let t = t.trim_start_matches('&');
    let named = t.starts_with(|c: char| c.is_alphabetic()) && t.ends_with('>');
    targ_raw(t, 0).filter(|a| named && !a.contains('=') && targ_raw(t, 1).is_none())
}

/// Rust: a type argument written `N = X` (a bound's associated type) gives `(N, X)`.
pub(super) fn assoc_arg(a: &str) -> Option<(&str, &str)> {
    let (n, x) = a.split_once('=')?;
    let (n, x) = (n.trim(), x.trim());
    (!n.is_empty() && n.chars().all(is_ident) && !x.is_empty() && !x.starts_with(['=', '>']))
        .then_some((n, x))
}

/// Rust: `t`, without `&` / `&mut `, is exactly `Self::N` or `<Self as ..>::N`: `N`.
pub(super) fn self_proj(t: &str) -> Option<&str> {
    let t = t.trim().trim_start_matches('&').trim_start();
    let t = t.strip_prefix("mut ").unwrap_or(t).trim();
    let n = match t.strip_prefix("Self::") {
        Some(n) => n,
        None => t.strip_prefix("<Self as ")?.split_once(">::")?.1,
    };
    (!n.is_empty() && n.chars().all(is_ident)).then_some(n)
}

/// The index of the bracket closing the one at `open` (`[` or `(`).
pub(super) fn closing(t: &str, open: usize) -> Option<usize> {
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
pub(super) fn key(t: &str) -> Option<&str> {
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

pub(super) fn elem(t: &str, cxx: bool) -> Option<&str> {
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
