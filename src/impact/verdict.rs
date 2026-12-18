//! Whether a use of a changed target breaks: the one rule for production callers, tests and
//! implementors alike. A call breaks when the diff left it alone (one it edited may already fit
//! the new form), the change took away what it needs (a removed definition it still reaches, a
//! signature its arguments no longer fit), and the calling file does not reach some other
//! definition of the name instead. An implementor breaks when it lacks an added abstract method
//! or no longer implements a changed one, by its language's rule.

use std::path::Path;

use crate::ir::{FileFacts, Import, LangId, SymbolKind, TypeSource};

use super::diff::{Form, Shape};
use super::overloads::{Contract, overloaded};

/// A changed target as its uses are judged.
pub(super) struct Judged<'a> {
    /// "removed", "signature", "added", ...
    pub(super) change: Option<&'static str>,
    /// A changed signature's old and new parameters (`None`: every call breaks).
    pub(super) contract: Option<&'a Contract>,
    /// The target's type, the name its constructor is called by.
    pub(super) owner: Option<&'a str>,
    /// A type: its other mentions call nothing.
    pub(super) is_type: bool,
    /// A changed type: what its uses take from it apart from its header's contract.
    pub(super) shape: Option<&'a Shape>,
    /// Unchanged twins of a changed function in its file (`cfg`, `#ifdef` variants): a call
    /// one of them takes may mean it.
    pub(super) variants: &'a [Contract],
    /// Its file and language: what a narrowed visibility still reaches.
    pub(super) file: Option<&'a str>,
    pub(super) lang: Option<LangId>,
    /// A removed free function's old module: what a calling file imports decides.
    pub(super) origin: Option<&'a Origin>,
    /// Its owner is unknown (a diff that does not match its file): the callers found by its
    /// bare name may mean any homonym, so none is judged.
    pub(super) blind: bool,
}

impl Judged<'_> {
    /// Whether any call of it can break: the change takes something away and its owner is
    /// known.
    pub(super) fn judges_calls(&self) -> bool {
        !self.blind && matches!(self.change, Some("signature" | "removed"))
    }
}

/// A use of a target.
pub(super) enum Use<'a> {
    /// A direct call or mention: its text through its closing parenthesis, its file and line,
    /// the function it sits in, whether the diff edited it, the calling file parsed (when the
    /// target's origin matters) and its source, and which of its lines the diff edited.
    Call {
        text: &'a str,
        path: &'a str,
        line: usize,
        enclosing: &'a str,
        edited: bool,
        file: Option<&'a FileFacts>,
        src: Option<&'a str>,
        edited_at: &'a dyn Fn(usize) -> bool,
    },
    /// An implementor of the target's owner and its own declarations of the method.
    Implementor { decls: &'a [String] },
}

/// Whether `u` breaks with the change of `t`.
pub(super) fn breaks(t: &Judged, u: &Use) -> bool {
    if t.blind {
        return false;
    }
    match *u {
        Use::Implementor { decls } => match t.change {
            // A body taken away: a default method made required.
            Some("added" | "body") => decls.is_empty(),
            Some("signature") => t.contract.is_some_and(|k| k.implementor_breaks(decls)),
            Some("removed") => !decls.is_empty(),
            _ => false,
        },
        Use::Call {
            text,
            path,
            line,
            enclosing,
            edited,
            file,
            src,
            edited_at,
        } => {
            if edited || !t.judges_calls() || !t.origin.is_none_or(|o| o.reached(text, path, file))
            {
                return false;
            }
            let narrowed = t.contract.and_then(|k| k.narrowed);
            if narrowed.is_some_and(|rank| !in_scope(t, rank, path, enclosing)) {
                return true;
            }
            // An untouched overload that takes the call: it was that one's unless the changed
            // one took it too (a `cfg` twin's call may mean either).
            if t.variants.iter().any(|v| v.accepts(text))
                && !(t.lang.is_some_and(overloaded)
                    && t.contract.is_none_or(|k| k.accepted_before(text)))
            {
                return false;
            }
            // Go and Rust write a type's pointers in the type itself; elsewhere a declarator or
            // `User[]` hides what the parse records, so the declared type proves nothing.
            let typed = matches!(t.lang, Some(LangId::Go | LangId::Rust));
            let retyped = |arg: &str, shape: &str| {
                src.is_some_and(|s| {
                    retyped(s, line, arg, edited_at)
                        || typed && file.is_some_and(|f| declared_as(f, s, line, arg, shape))
                })
            };
            if let (true, Some(s), Some(name)) = (t.is_type, t.shape, t.owner) {
                let at = Site {
                    name,
                    lang: t.lang,
                    src,
                    line,
                    edited_at,
                    enclosing,
                };
                return type_use_breaks(t, s, text, &at, &retyped);
            }
            t.contract
                .is_none_or(|k| k.breaks(text, t.owner, t.is_type, &retyped))
        }
    }
}

/// Whether `text` calls an accessor of `field` (`getAge`, `isAdult`, `setAge`) that `home` writes.
pub(super) fn accessor_kept(home: &str, text: &str, field: &str) -> bool {
    let mut cs = field.chars();
    let Some(first) = cs.next() else {
        return false;
    };
    let cap: String = first.to_uppercase().chain(cs).collect();
    (["get", "is", "set"].iter())
        .map(|p| format!("{p}{cap}"))
        .any(|a| has_word(text, &a) && has_word(home, &a))
}

/// Whether a caller in `path` (inside `enclosing`) still sees a definition narrowed to `rank`
/// (0 private, 1 package or crate, 2 protected); what cannot be told is out of scope.
fn in_scope(t: &Judged, rank: u8, path: &str, enclosing: &str) -> bool {
    let Some(file) = t.file else {
        return false;
    };
    let dir = |p: &str| Path::new(p).parent().map(Path::to_path_buf);
    // A member's owner: `Cart` for `Cart.add`, the type itself for a type.
    let class = t.owner.filter(|o| !o.is_empty());
    let same_class = class.is_some_and(|o| {
        enclosing == o
            || enclosing
                .strip_prefix(o)
                .is_some_and(|r| r.starts_with('.'))
    });
    match (t.lang, rank) {
        // A Rust or Kotlin private item is its module's or file's.
        (Some(LangId::Rust | LangId::Kotlin), 0) => path == file,
        // `pub(crate)`: the crate, told by the `src/` it sits under.
        (Some(LangId::Rust), _) => crate_dir(path).is_some_and(|c| Some(c) == crate_dir(file)),
        (_, 1) => dir(path) == dir(file),
        (_, _) => path == file && (class.is_none() || same_class),
    }
}

/// The crate a Rust source sits in, by the `src/` directory it is under (`None`: tests, benches
/// and examples, crates of their own).
fn crate_dir(path: &str) -> Option<&str> {
    let p = path.replace('\\', "/");
    let at = match p.starts_with("src/") {
        true => 0,
        false => p.rfind("/src/")? + 1,
    };
    path.get(..at)
}

/// Where a use of a changed type sits.
struct Site<'a> {
    name: &'a str,
    lang: Option<LangId>,
    src: Option<&'a str>,
    line: usize,
    edited_at: &'a dyn Fn(usize) -> bool,
    /// The function it sits in, whose other lines a lookup that lists one use per function
    /// does not give.
    enclosing: &'a str,
}

/// Whether a use of the changed type `t` (shaped `s`) breaks: a mention as a parameter, return,
/// field, local, import, cast or type argument only when its generic parameters changed; else
/// a use naming a member it lost, a construction its members no longer fit (a call of a
/// constructor they make, a brace literal), or the first arm of an exhaustive match that lacks
/// a variant it gained.
fn type_use_breaks(
    t: &Judged,
    s: &Shape,
    text: &str,
    at: &Site,
    retyped: &dyn Fn(&str, &str) -> bool,
) -> bool {
    if s.mentions {
        return true;
    }
    let lang = at.lang.unwrap_or(LangId::Markdown);
    if let Some(k) = t.contract
        && (s.form != Form::Ctor || k.accepted_before(text))
        && k.breaks(text, t.owner, true, retyped)
    {
        return true;
    }
    let sep = match lang {
        LangId::Rust | LangId::Cpp | LangId::Php => "::",
        _ => ".",
    };
    let gone: Vec<String> = (s.gone.iter())
        .map(|g| format!("{}{sep}{g}", at.name))
        .collect();
    if gone.iter().any(|g| has_word(text, g)) {
        return true;
    }
    let Some(src) = at.src else {
        return false;
    };
    // Rust's lookups list each `Mode::Fast` they read: one is judged on its own line, the
    // function's other lines only for a use that names no variant (`m: Mode`).
    let path = format!("{}::", at.name);
    let names_path = |t: &str| {
        (t.match_indices(&path))
            .any(|(i, _)| !t[..i].ends_with(|c: char| c.is_alphanumeric() || c == '_'))
    };
    let variant = lang == LangId::Rust && s.form == Form::Variants && names_path(text);
    let (first, last) = match variant {
        true => (at.line, at.line),
        false => fn_body(src, at).unwrap_or((at.line, at.line)),
    };
    let rows = line_start(src, first)
        .and_then(|i| src.get(i..))
        .unwrap_or("");
    // `Slow` after `use Mode::*`: the use's own line names the variant bare.
    let glob = s.form == Form::Variants && src.contains(&format!("{}::*", at.name));
    // So are a Rust function's other `Mode::` paths and a Go function's `Config{` literals.
    let literal = format!("{}{{", at.name);
    let listed = |n: usize, row: &str| {
        n != at.line
            && match lang {
                LangId::Rust => names_path(row),
                LangId::Go => has_word(row, at.name) && row.contains(&literal),
                _ => false,
            }
    };
    (rows.split('\n').take(last + 1 - first).enumerate()).any(|(k, row)| {
        let n = first + k;
        let bare = glob && n == at.line && s.gone.iter().any(|v| has_word(row, v));
        let named = has_word(row, at.name) || own_self(lang, at) && has_word(row, "Self");
        if !(named || bare) || (at.edited_at)(n) || listed(n, row) {
            return false;
        }
        let here = Site { line: n, ..*at };
        bare || gone.iter().any(|g| has_word(row, g))
            || match s.form {
                Form::Literal => literal_breaks(s, lang, src, &here),
                Form::Variants => !s.fresh.is_empty() && match_breaks(lang, src, &here, &s.gone),
                _ => false,
            }
    })
}

/// Whether `Self` at the use means the type: Rust, in its own `impl` (`User::new`), or a line
/// of its own file found without a lookup (no enclosing name).
fn own_self(lang: LangId, at: &Site) -> bool {
    let rest = at.enclosing.strip_prefix(at.name).unwrap_or("-");
    lang == LangId::Rust && (at.enclosing.is_empty() || rest.starts_with(['.', ':']))
}

/// The lines of the function holding the use, found without a parse (literals and matches are
/// Rust, Go and TypeScript, brace languages): the nearest line at or above the use naming the
/// function before a `(`, through the brace closing the first one after the name. `None` when
/// that block does not hold the use.
fn fn_body(src: &str, at: &Site) -> Option<(usize, usize)> {
    let name = at
        .enclosing
        .rsplit(['.', ':'])
        .next()
        .filter(|n| !n.is_empty())?;
    let from = line_start(src, at.line.saturating_sub(5000).max(1))?;
    let upto = line_start(src, at.line + 1).unwrap_or(src.len());
    let head = src[from..upto].rmatch_indices(name).find_map(|(i, _)| {
        let i = from + i;
        let after = src[i + name.len()..].trim_start();
        let word = |c: char| c.is_alphanumeric() || c == '_';
        let whole = !src[..i].ends_with(word) && !src[i + name.len()..].starts_with(word);
        (whole && (after.starts_with('(') || after.starts_with('<'))).then_some(i)
    })?;
    let open = head + src[head..].find('{')?;
    let close = closing(src, open)?;
    let (first, last) = (line_of(src, head), line_of(src, close));
    (first <= at.line && at.line <= last).then_some((first, last))
}

/// The byte offset where 1-based `line` starts in `src`.
fn line_start(src: &str, line: usize) -> Option<usize> {
    match line {
        0 => None,
        1 => Some(0),
        _ => (src.match_indices('\n')).nth(line - 2).map(|(i, _)| i + 1),
    }
}

/// The 1-based line of byte offset `at` in `src`.
fn line_of(src: &str, at: usize) -> usize {
    src.get(..at).map_or(0, |b| b.matches('\n').count()) + 1
}

/// The offset of the bracket closing the one at `open` (`{`, `(`, `[`), past strings; `None`
/// past a cap, which keeps a huge file from being walked.
fn closing(src: &str, open: usize) -> Option<usize> {
    let b = src.as_bytes();
    let (mut depth, mut i) = (0usize, open);
    let cap = open.saturating_add(64 * 1024).min(b.len());
    while i < cap {
        match b[i] {
            q @ (b'"' | b'`') => {
                i += 1;
                while i < cap && b[i] != q {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'{' | b'(' | b'[' => depth += 1,
            b'}' | b')' | b']' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Whether a line in `from..=to` was edited: a literal or match the diff rewrote was updated.
fn edited_between(at: &Site, from: usize, to: usize) -> bool {
    (from..=to).any(|n| (at.edited_at)(n))
}

/// A brace literal of the type on the use's line (Rust `T { .. }` and patterns alike, Go
/// `T{..}`, TypeScript `x: T = { .. }`) that the diff left alone and that names a member the
/// type lost, misses one it now requires, or (Go, unkeyed) lists members whose order or types
/// changed. A literal not read is no break.
fn literal_breaks(s: &Shape, lang: LangId, src: &str, at: &Site) -> bool {
    let Some((start, row)) = row(src, at.line) else {
        return false;
    };
    let word = |c: char| c.is_alphanumeric() || c == '_';
    // `Self { .. }` in its own `impl` names it too.
    let name = match lang {
        LangId::Rust if !has_word(row, at.name) && own_self(lang, at) => "Self",
        _ => at.name,
    };
    // Where a suffix of the line starts in `src`.
    let offset = |rest: &str| start + row.len() - rest.len();
    let open = (row.match_indices(name)).find_map(|(i, _)| {
        let after = &row[i + name.len()..];
        if row[..i].ends_with(word) || after.starts_with(word) {
            return None;
        }
        let (before, rest) = (row[..i].trim_end(), after.trim_start());
        match lang {
            LangId::Rust => {
                const DECL: &[&str] = &["struct", "enum", "union", "impl", "for", "trait", "type"];
                let kw = before.rsplit(|c: char| !word(c)).next().unwrap_or("");
                let rest = match rest.strip_prefix("::<") {
                    Some(g) => g.get(g.find('>')? + 1..)?.trim_start(),
                    None => rest,
                };
                (rest.starts_with('{') && !before.ends_with("->") && !DECL.contains(&kw))
                    .then(|| offset(rest))
            }
            LangId::Go => {
                (after.starts_with('{') && !before.ends_with(']') && !before.ends_with("type"))
                    .then(|| offset(after))
            }
            LangId::TypeScript if before.ends_with("):") && rest.starts_with('{') => {
                // A function returning the type: the object literal it returns is one.
                let body = offset(rest);
                let end = closing(src, body)?;
                let ret = src[body..end].find("return {")?;
                Some(body + ret + "return ".len())
            }
            LangId::TypeScript => {
                let rest = rest.strip_prefix('=')?.trim_start();
                (before.ends_with(':') && rest.starts_with('{')).then(|| offset(rest))
            }
            _ => None,
        }
    });
    let Some(open) = open else {
        return false;
    };
    let Some(close) = closing(src, open) else {
        return false;
    };
    if edited_between(at, at.line, line_of(src, close)) {
        return false;
    }
    let mut keys: Vec<String> = Vec::new();
    let (mut spread, mut unkeyed, mut first_row, mut gone_here) = (false, false, true, false);
    // Rust's and Go's literals list each key as a use of its own (`member_literals`).
    let own_rows = matches!(lang, LangId::Rust | LangId::Go);
    for raw in split_top_level(&src[open + 1..close], b",") {
        // A gone key on a later row is then the removed member's own use, marked there.
        let here =
            !own_rows || first_row && !raw[..raw.len() - raw.trim_start().len()].contains('\n');
        first_row &= !raw.contains('\n');
        let part: Vec<&str> = (raw.lines())
            .map(|l| l.split("//").next().unwrap_or(""))
            .collect();
        let part = part.join(" ");
        let part = part.trim().trim_start_matches(['"', '\'']);
        if part.is_empty() {
            continue;
        }
        if part.starts_with("..") {
            spread = true;
            continue;
        }
        let end = part.find(|c: char| !word(c)).unwrap_or(part.len());
        let (key, rest) = (&part[..end], part[end..].trim_start_matches(['"', '\'']));
        let rest = rest.trim_start();
        let keyed = rest.starts_with(':') && !rest.starts_with("::");
        if !key.is_empty() && (keyed || rest.is_empty() && lang != LangId::Go) {
            gone_here |= here && s.gone.iter().any(|g| g == key);
            keys.push(key.to_string());
        } else if lang == LangId::Go {
            unkeyed = true;
        } else {
            // A computed key, a method, a binding mode: not read.
            return false;
        }
    }
    if unkeyed {
        return s.reordered;
    }
    gone_here || !spread && s.fresh.iter().any(|f| !keys.contains(f))
}

/// The members a brace literal of `name` opening on `line` names (Rust's shorthand `Book { genre }`
/// too): each with the line it is named on and its value.
pub(super) fn literal_keys(src: &str, line: usize, name: &str) -> Vec<(String, usize, String)> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let Some((start, row)) = row(src, line) else {
        return Vec::new();
    };
    let open = row.match_indices(name).find_map(|(i, _)| {
        let rest = row[i + name.len()..].trim_start();
        (!row[..i].ends_with(word) && rest.starts_with('{')).then(|| start + row.len() - rest.len())
    });
    let Some((open, close)) = open.and_then(|o| Some((o, closing(src, o)?))) else {
        return Vec::new();
    };
    let body = &src[open + 1..close];
    let mut out = Vec::new();
    for part in split_top_level(body, b",") {
        let part = part.trim();
        let key: &str = &part[..part.find(|c: char| !word(c)).unwrap_or(part.len())];
        let rest = part[key.len()..].trim_start();
        let value = match rest.strip_prefix(':') {
            Some(v) if !v.starts_with(':') => v.trim(),
            None if rest.is_empty() => key,
            _ => continue,
        };
        // Where the part starts in `body`: it is a slice of it.
        let at = part.as_ptr() as usize - body.as_ptr() as usize;
        if !key.is_empty() {
            out.push((
                key.to_string(),
                line_of(src, open + 1 + at),
                value.to_string(),
            ));
        }
    }
    out
}

/// The type a member's declaration `head` gives `name`: Rust's `pub pages: u32,`, Go's `Pages int`.
pub(super) fn declared_type(head: &str, name: &str) -> Option<String> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let (i, _) = (head.match_indices(name))
        .find(|(i, _)| !head[..*i].ends_with(word) && !head[i + name.len()..].starts_with(word))?;
    let ty = head[i + name.len()..].trim_start().trim_start_matches(':');
    let ty = ty
        .split("//")
        .next()
        .unwrap_or("")
        .split('`')
        .next()
        .unwrap_or("");
    let ty = ty.trim().trim_end_matches([',', ';']).trim();
    (!ty.is_empty()).then(|| ty.to_string())
}

/// Whether literal value `v` is of a kind type `old` took and `new` does not (`10` for a `u32` made
/// a `String`): what a retyped member breaks without type checking.
pub(super) fn retyped_literal(v: &str, old: &str, new: &str, lang: LangId) -> bool {
    let v = v.trim();
    let lit = match v.chars().next() {
        Some('"' | '`') => "str",
        Some('\'') => "char",
        _ if v == "true" || v == "false" => "bool",
        Some(c)
            if c.is_ascii_digit()
                || c == '-' && v[1..].starts_with(|c: char| c.is_ascii_digit()) =>
        {
            match v.contains('.') {
                true => "float",
                false => "int",
            }
        }
        _ => return false,
    };
    let go = lang == LangId::Go;
    let kind = |t: &str| match t
        .trim()
        .trim_start_matches('&')
        .trim_start_matches("'static ")
    {
        "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128"
        | "isize" | "int" | "int8" | "int16" | "int32" | "int64" | "uint" | "uint8" | "uint16"
        | "uint32" | "uint64" | "uintptr" | "byte" | "rune" => "int",
        "f32" | "f64" | "float32" | "float64" => "float",
        "str" | "string" => "str",
        "bool" => "bool",
        "char" => "char",
        _ => "",
    };
    // Go's untyped constants: an integer fits a float, a rune an integer.
    let fits = |t: &str| {
        let k = kind(t);
        k == lit || go && (lit, k) == ("int", "float") || go && (lit, k) == ("char", "int")
    };
    fits(old) && !fits(new)
}

/// An arm naming the type in a Rust `match` that has no catch-all arm (`_`, a binding), when
/// the diff left the whole match alone: a variant the type gained is not handled there.
fn match_breaks(lang: LangId, src: &str, at: &Site, gone: &[String]) -> bool {
    if lang != LangId::Rust {
        return false;
    }
    let (arrow, opener) = ("=>", "match");
    let Some((start, row)) = row(src, at.line) else {
        return false;
    };
    let arm = format!("{}::", at.name);
    let Some(i) = row.find(&arm).filter(|&i| row[i..].contains(arrow)) else {
        return false;
    };
    // The block holding the arm: the nearest `{` left open before it.
    let mention = start + i;
    let b = src.as_bytes();
    let floor = mention.saturating_sub(64 * 1024);
    let (mut depth, mut j) = (0usize, mention);
    let open = loop {
        if j <= floor {
            return false;
        }
        j -= 1;
        match b[j] {
            b'}' => depth += 1,
            b'{' if depth == 0 => break j,
            b'{' => depth -= 1,
            _ => {}
        }
    };
    let head = src[..open].rfind('\n').map_or(0, |k| k + 1);
    // The first arm speaks for its match.
    if !has_word(&src[head..open], opener)
        || src
            .get(open + 1..mention)
            .is_some_and(|a| a.contains(arrow))
    {
        return false;
    }
    let Some(close) = closing(src, open) else {
        return false;
    };
    if edited_between(at, line_of(src, open), line_of(src, close)) {
        return false;
    }
    let body = &src[open + 1..close];
    // An arm naming a lost variant fails first; rustc then skips the exhaustiveness check.
    if gone.iter().any(|v| has_word(body, v)) {
        return false;
    }
    let catch_all = split_top_level(body, b",\n").into_iter().any(|seg| {
        let Some((pat, _)) = seg.split_once(arrow) else {
            return false;
        };
        let pat = pat.trim().trim_start_matches('|').trim();
        pat.starts_with(|c: char| c.is_lowercase() || c == '_')
            && pat.chars().all(|c| c.is_alphanumeric() || c == '_')
    });
    !catch_all
}

/// Line `line` (1-based) of `src` and where it starts.
fn row(src: &str, line: usize) -> Option<(usize, &str)> {
    let start = line_start(src, line)?;
    let rest = src.get(start..)?;
    Some((start, rest.split('\n').next().unwrap_or("")))
}

/// `text` split at `seps` outside brackets and strings.
fn split_top_level<'t>(text: &'t str, seps: &[u8]) -> Vec<&'t str> {
    let b = text.as_bytes();
    let (mut out, mut depth, mut from, mut i) = (Vec::new(), 0usize, 0usize, 0usize);
    while i < b.len() {
        match b[i] {
            q @ (b'"' | b'`') => {
                i += 1;
                while i < b.len() && b[i] != q {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'{' | b'(' | b'[' => depth += 1,
            b'}' | b')' | b']' => depth = depth.saturating_sub(1),
            c if depth == 0 && seps.contains(&c) => {
                out.push(text.get(from..i).unwrap_or(""));
                from = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(text.get(from..).unwrap_or(""));
    out
}

/// Whether the argument `arg` of the call on `line` names a variable (or a field, `self.x`)
/// whose nearest declaration above the call the diff edited: retyped with the parameter.
fn retyped(src: &str, line: usize, arg: &str, edited_at: &dyn Fn(usize) -> bool) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let a = arg.trim().trim_start_matches(['&', '*']).trim_start();
    let a = a.strip_prefix("mut ").unwrap_or(a);
    let a = (a.strip_prefix("self.").or_else(|| a.strip_prefix("this."))).unwrap_or(a);
    if a.is_empty() || !a.chars().all(word) || a.starts_with(|c: char| c.is_ascii_digit()) {
        return false;
    }
    let above: Vec<&str> = src.lines().take(line.saturating_sub(1)).collect();
    (above.iter().enumerate().rev().take(5000))
        .find(|(_, l)| declares(l, a))
        .is_some_and(|(n, _)| edited_at(n + 1))
}

/// Whether argument `arg` of the call on `line` is of the type parameter shape `shape` names
/// (`Mem|*`, `clock Real|.`), by the parse: a literal of it (Go's `&Mem{}`, Rust's `Mem { .. }`),
/// or a local or parameter of the function around the call declared or built as one. Compared
/// by last name and by how many pointers or references wrap it.
fn declared_as(f: &FileFacts, src: &str, line: usize, arg: &str, shape: &str) -> bool {
    let name = |t: &str| {
        let t = t.trim().trim_start_matches(['&', '*']);
        let t = t.strip_prefix("mut ").unwrap_or(t);
        let t = t.split(['<', '[', '{', '(']).next().unwrap_or("");
        t.rsplit(['.', ':']).next().unwrap_or("").trim().to_string()
    };
    let refs = |t: &str| {
        t.trim()
            .chars()
            .take_while(|c| matches!(c, '*' | '&'))
            .count()
    };
    let (want, marks) = shape.split_once('|').unwrap_or((shape, ""));
    let want = want.rsplit(' ').next().unwrap_or("");
    let marks: Vec<char> = marks.chars().filter(|c| !matches!(c, '.' | ':')).collect();
    if want.is_empty() || !marks.iter().all(|c| matches!(c, '*' | '&')) {
        return false;
    }
    let word = |c: char| c.is_alphanumeric() || c == '_';
    // `&x` wraps the variable's type once more, `*x` unwraps it.
    let own = (arg.trim().chars())
        .take_while(|c| matches!(c, '*' | '&'))
        .fold(0isize, |n, c| if c == '&' { n + 1 } else { n - 1 });
    let a = arg.trim().trim_start_matches(['&', '*']).trim_start();
    let a = a.strip_prefix("mut ").unwrap_or(a);
    let literal = (a.split_once('{').map(|(h, _)| h.trim()))
        .filter(|h| !h.is_empty() && h.chars().all(|c| word(c) || c == '.' || c == ':'));
    let ty = match literal {
        Some(head) => Some((head.to_string(), 0)),
        None if !a.is_empty() && a.chars().all(word) => {
            let at = line_start(src, line).unwrap_or(0);
            let sym = (f.symbols.iter())
                .filter(|s| s.span.start_line <= line && line <= s.span.end_line)
                .min_by_key(|s| s.span.end_line - s.span.start_line);
            sym.and_then(|s| {
                let local = (s.locals.iter())
                    .filter(|b| b.name == a && b.decl_byte < at && at <= b.scope_span.end_byte)
                    .max_by_key(|b| b.decl_byte);
                match local {
                    Some(b) => match &b.source {
                        TypeSource::Explicit(t) => Some((t.raw.clone(), refs(&t.raw))),
                        // `m := &Mem{}`, `new(Mem)`: built behind a pointer.
                        TypeSource::Constructed(t) => {
                            let decl = src.get(b.decl_byte..).unwrap_or("");
                            let decl = decl.split('\n').next().unwrap_or("");
                            let rhs = decl.split_once('=').map_or("", |(_, r)| r).trim_start();
                            let ptr = rhs.starts_with('&') || rhs.starts_with("new(");
                            Some((t.clone(), usize::from(ptr)))
                        }
                        _ => None,
                    },
                    None => (s.params.iter().find(|p| p.name == a))
                        .and_then(|p| p.type_ref.as_ref())
                        .map(|t| (t.raw.clone(), refs(&t.raw))),
                }
            })
        }
        None => None,
    };
    ty.is_some_and(|(t, r)| {
        name(&t) == want && usize::try_from(own).is_ok_and(|own| own + r == marks.len())
    })
}

/// Whether `l` declares `name`: `let`/`var`/`val` and the like before it, a type annotation or
/// `:=` after it (`name: T`), a typed parameter or local (`T name =`, `T name)`), a closure
/// parameter, or a first assignment at the line start.
fn declares(l: &str, name: &str) -> bool {
    const NOT_TYPE: &[&str] = &[
        "return", "else", "case", "throw", "yield", "await", "new", "in", "is", "as", "not", "and",
        "or", "typeof", "if", "while", "match", "when", "print",
    ];
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    l.match_indices(name).any(|(at, _)| {
        let (pre, post) = (&l[..at], &l[at + name.len()..]);
        if pre.ends_with(word) || post.starts_with(word) {
            return false;
        }
        let (pre, post) = (pre.trim_end(), post.trim_start());
        let last = pre.rsplit(|c: char| !word(c)).next().unwrap_or("");
        let keyword = matches!(
            last,
            "let" | "mut" | "var" | "val" | "const" | "auto" | "final" | "for"
        );
        let assigned = post.starts_with('=') && !post.starts_with("==");
        keyword
            || post.starts_with(':') && !post.starts_with("::")
            || pre.ends_with('|') && post.starts_with(['|', ',', ':'])
            || pre.is_empty() && assigned
            || pre.ends_with(|c: char| word(c) || matches!(c, '>' | ']' | '?'))
                && !NOT_TYPE.contains(&last)
                && (assigned || post.starts_with([';', ',', ')']))
    })
}

/// Where a removed free function was (Python, TypeScript, JavaScript, Rust, Go): a call reaches
/// it only through its old module, so a file that imports the name from another module, or
/// defines it, calls another one.
pub(super) struct Origin {
    name: String,
    /// The old file and its module's name (`a` for `pkg/a.py`, the directory for Go).
    file: String,
    module: String,
    lang: LangId,
    /// The old module still exports a definition of that name (a re-export): every route
    /// through it still works.
    reexported: bool,
}

impl Origin {
    /// For the removed free function `name` of `file` (in `lang`), whose current text, if the
    /// file is still there, is `now`.
    pub(super) fn new(name: &str, file: &str, lang: LangId, now: Option<&str>) -> Self {
        let reexported = now.is_some_and(|src| {
            src.lines().map(str::trim_start).any(|l| {
                let named = has_word(l, name) || l.contains('*');
                named
                    && match lang {
                        LangId::Python => l.starts_with("from ") || l.starts_with("import "),
                        LangId::TypeScript | LangId::JavaScript => l.starts_with("export"),
                        LangId::Rust => l.starts_with("pub use") || l.starts_with("pub(crate) use"),
                        _ => false,
                    }
            })
        });
        Origin {
            name: name.to_string(),
            file: file.to_string(),
            module: module_name(file, lang),
            lang,
            reexported,
        }
    }

    /// Whether the call `text` in `path` (whose facts are `facts`) may still mean the removed
    /// function; anything not understood may.
    fn reached(&self, text: &str, path: &str, facts: Option<&FileFacts>) -> bool {
        if self.reexported {
            return false;
        }
        let Some(facts) = facts else {
            return true;
        };
        let alias = |q: &str| facts.imports.iter().find(|i| i.local_name == q);
        if let Some(q) = qualifier(text, &self.name) {
            // `a.helper()`, `diff::helper()`: the module it names, through an import alias.
            let module = match alias(q) {
                Some(i) => self.aliased_module(i),
                None => q.to_string(),
            };
            return self.names(&module, path);
        }
        let own = facts.symbols.iter().any(|s| {
            s.name == self.name && s.owner_type.is_none() && s.kind == SymbolKind::Function
        });
        if own {
            return false;
        }
        if let Some(i) = alias(&self.name) {
            let module = match self.lang {
                // `use diff::helper`: the path ends with the name.
                LangId::Rust => (i.module_path.strip_suffix(i.original_name.as_str()))
                    .map_or(i.module_path.as_str(), |m| m.trim_end_matches(':')),
                _ => i.module_path.as_str(),
            };
            return self.names(module, path);
        }
        // Unqualified, not imported: its own module (a Go package is its directory), a glob
        // import, or a script sharing the global scope reaches it.
        let same = match self.lang {
            LangId::Go => Path::new(path).parent() == Path::new(&self.file).parent(),
            _ => path == self.file,
        };
        same || {
            let mut globs = facts.imports.iter().filter(|i| i.local_name == "*");
            self.lang != LangId::Go
                && (facts.imports.is_empty() || globs.any(|i| self.names(&i.module_path, path)))
        }
    }

    /// The module an import alias stands for: Python's `from pkg import a` names `pkg.a`;
    /// elsewhere the alias is the module (`import * as a from "./a"`, `use crate::diff`).
    fn aliased_module(&self, i: &Import) -> String {
        let m = &i.module_path;
        match self.lang {
            LangId::Python if !m.ends_with(i.original_name.as_str()) => {
                format!("{m}.{}", i.original_name)
            }
            _ => m.clone(),
        }
    }

    /// Whether the module written `module` in `path` may be the old one: its last segment is
    /// the old module's name, or it cannot be told (`.`, `crate`).
    fn names(&self, module: &str, path: &str) -> bool {
        let segs: Vec<&str> = module
            .trim_matches(['"', '\'', '`'])
            .split(['.', '/', ':', '\\'])
            .filter(|s| !s.is_empty())
            .collect();
        let Some(&last) = segs.last() else {
            return true;
        };
        let rust = self.lang == LangId::Rust;
        let last = match last {
            "crate" if rust => return true,
            "self" if rust => module_name(path, self.lang),
            "super" if rust => parent_module(path),
            l => l.to_string(),
        };
        last == self.module
    }
}

/// The name a file's module goes by: its stem, its directory's for a package's own file
/// (`mod.rs`, `__init__.py`, `index.ts`, a crate root) and for any Go file.
pub(super) fn module_name(file: &str, lang: LangId) -> String {
    let p = Path::new(file);
    let name =
        |o: Option<&std::ffi::OsStr>| o.map_or(String::new(), |s| s.to_string_lossy().into());
    let stem = name(p.file_stem());
    let own = matches!(stem.as_str(), "mod" | "__init__" | "index" | "lib" | "main");
    match lang == LangId::Go || own {
        true => name(p.parent().and_then(Path::file_name)),
        false => stem,
    }
}

/// A Rust file's parent module: `impact` for `src/impact/diff.rs` and `src/impact/x/mod.rs`.
fn parent_module(file: &str) -> String {
    let p = Path::new(file);
    let up = match p.file_stem().is_some_and(|s| s == "mod") {
        true => p.parent().and_then(Path::parent),
        false => p.parent(),
    };
    up.and_then(Path::file_name)
        .map_or(String::new(), |s| s.to_string_lossy().into())
}

/// What qualifies the first mention of `name` in `text`: `a` in `a.helper(`, `diff::helper(` or
/// `pkg.MaxAge`.
fn qualifier<'t>(text: &'t str, name: &str) -> Option<&'t str> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    for (at, _) in text.match_indices(name) {
        let (before, after) = (&text[..at], &text[at + name.len()..]);
        if before.ends_with(word) || after.starts_with(word) {
            continue;
        }
        let before = before.trim_end();
        let rest = (before.strip_suffix('.'))
            .or_else(|| before.strip_suffix("::"))?
            .trim_end();
        let start = rest.rfind(|c: char| !word(c)).map_or(0, |i| i + 1);
        return rest.get(start..).filter(|q| !q.is_empty());
    }
    None
}

pub(super) fn has_word(line: &str, name: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    line.match_indices(name)
        .any(|(at, _)| !line[..at].ends_with(word) && !line[at + name.len()..].starts_with(word))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_qualifier_is_the_word_before_the_dot_or_path() {
        assert_eq!(qualifier("return a.helper(3)", "helper"), Some("a"));
        assert_eq!(qualifier("x = diff::helper(1)", "helper"), Some("diff"));
        assert_eq!(qualifier("helper(1)", "helper"), None);
        assert_eq!(qualifier("my_helper(1); helper(2)", "helper"), None);
    }

    #[test]
    fn module_names_follow_each_language() {
        assert_eq!(module_name("pkg/a.py", LangId::Python), "a");
        assert_eq!(module_name("pkg/__init__.py", LangId::Python), "pkg");
        assert_eq!(module_name("store/util.go", LangId::Go), "store");
        assert_eq!(module_name("src/impact.rs", LangId::Rust), "impact");
        assert_eq!(parent_module("src/impact/diff.rs"), "impact");
    }
}
