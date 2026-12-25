//! C++ namespace/scope scanner and call-site syntax helpers.

use std::collections::HashSet;

use crate::ir::{FileFacts, LangId};
use crate::resolve::twins::GLOBAL;

/// One C++ source's scopes, read once per file: its named `namespace` blocks (open byte, close
/// byte, dotted full name: `a.util` for `util` in `a`), its `using namespace` directives (byte, namespace, the end of
/// the braces around it), its namespace aliases (byte, name, namespace as written) and its
/// `#include "..."` paths.
#[derive(Default)]
pub(super) struct CxxScopes {
    pub(super) blocks: Vec<(usize, usize, String)>,
    pub(super) usings: Vec<(usize, String, usize)>,
    pub(super) ns_aliases: Vec<(usize, String, String)>,
    pub(super) includes: Vec<String>,
}

/// Reads [`CxxScopes`] by brace depth, past comments, strings, preprocessor lines and the
/// `#else` branches.
pub(super) fn cxx_scopes(src: &str) -> CxxScopes {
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
    // A (qualified) name from `i`: its end and its text.
    let name_at = |i: usize| {
        let mut j = i;
        while b.get(j).is_some_and(|&c| ident(c) || c == b':') {
            j += 1;
        }
        (j, src.get(i..j).unwrap_or(""))
    };
    let dotted = |n: &str| n.replace("::", ".");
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
                if matches!(word, "else" | "elif" | "elifdef" | "elifndef") {
                    let mut depth = 0usize;
                    while i < b.len() {
                        let k = skip_ws(i);
                        if b.get(k) == Some(&b'#') {
                            let (_, w) = name_at(skip_ws(k + 1));
                            match w {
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
                match word {
                    "namespace" => {
                        let (k, n) = name_at(skip_ws(j));
                        let eq = skip_ws(k);
                        if b.get(eq) == Some(&b'=') {
                            // `namespace ab = a::b;`
                            let (k2, to) = name_at(skip_ws(eq + 1));
                            out.ns_aliases.push((i, dotted(n), dotted(to)));
                            i = k2;
                            continue;
                        }
                        // An anonymous namespace's braces are plain ones.
                        pending = (!n.is_empty()).then(|| (i, dotted(n)));
                        i = k;
                    }
                    "using" => {
                        let (k, w) = name_at(skip_ws(j));
                        if w == "namespace" {
                            let (k2, n) = name_at(skip_ws(k));
                            out.usings.push((i, dotted(n), usize::MAX));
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
pub(super) fn common_ns(a: &str, b: &str) -> String {
    let segs: Vec<&str> = (a.split('.').zip(b.split('.')))
        .take_while(|(x, y)| x == y && *x != GLOBAL)
        .map(|(x, _)| x)
        .collect();
    match segs.is_empty() {
        true => GLOBAL.to_string(),
        false => segs.join("."),
    }
}

/// The namespaces of `files` that hold no definition of type `name`, by their last segment.
pub(super) fn foreign_ns(files: &[(&FileFacts, &str)], name: &str) -> HashSet<String> {
    let (mut all, mut own) = (HashSet::new(), HashSet::new());
    let c_files = files
        .iter()
        .filter(|(f, _)| matches!(f.lang, LangId::C | LangId::Cpp));
    for (f, src) in c_files {
        let scopes = cxx_scopes(src);
        for t in f.types.iter().filter(|t| t.name == name) {
            let ns = ns_in(Some(&scopes), t.span.start_byte);
            own.extend(ns.split('.').map(str::to_string));
        }
        all.extend(
            (scopes.blocks.iter()).map(|b| b.2.rsplit('.').next().unwrap_or("").to_string()),
        );
    }
    all.retain(|n| !own.contains(n));
    all
}

/// The scope written before the type `name` named from `at`: `Ui` of `new Ui::Form(1)`.
pub(super) fn scope_of<'s>(src: &'s str, at: usize, name: &str) -> Option<&'s str> {
    let rest = src.get(at..)?;
    let before = rest.get(..rest.find(name)?)?.strip_suffix("::")?;
    before
        .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next()
}

/// NamespaceAt(fi, at, k): the innermost named `namespace` block around byte `at` (its full
/// path), else the global one.
pub(super) fn ns_in(scopes: Option<&CxxScopes>, at: usize) -> String {
    (scopes.into_iter().flat_map(|s| &s.blocks))
        .rfind(|(b, e, _)| *b < at && at < *e)
        .map_or_else(|| GLOBAL.to_string(), |(_, _, k)| k.clone())
}

/// C++: whether the call of `name` at `at` is written after `.` (`p.reset(`), not `->`.
pub(super) fn dot_call(src: &str, at: usize, name: &str) -> bool {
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
pub(super) fn method_call(src: &str, at: usize, name: &str, cxx: bool) -> bool {
    let rest = src.get(at..).unwrap_or("");
    called_at(rest, name, cxx).is_some_and(|i| {
        let before = rest[..i].trim_end();
        before.ends_with('.') || before.ends_with("->")
    })
}

/// Whether the call at `at` is written on `static_cast<D*>(this)` (or `<D&>(*this)`), as a
/// C++ class template calls its derived class (CRTP).
pub(super) fn crtp_call(src: &str, at: usize, name: &str) -> bool {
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
pub(super) fn cxx_cast<'s>(src: &'s str, at: usize, name: &str) -> Option<&'s str> {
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
pub(super) fn qualified_call(src: &str, at: usize, name: &str, cxx: bool) -> bool {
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
pub(super) fn path_call(src: &str, at: usize, name: &str) -> bool {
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
