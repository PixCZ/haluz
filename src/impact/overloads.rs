//! Overloads and changed declarations in impact. Callers are found by name, so a change to one
//! overload would count the callers of its untouched siblings too: a call whose argument count
//! fits only an untouched overload calls that one. Read from declaration text, the same way for
//! the new source, the diff's removed lines and a lookup's signatures; whatever cannot be read
//! keeps every caller. Also the call and declaration text the impact scans read.

use crate::ir::{LangId, SymbolDef};
use crate::text::{is_ident, is_ident_dollar, word_hits};

/// How many arguments a declaration takes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Arity {
    required: usize,
    /// `None`: varargs.
    max: Option<usize>,
}

impl Arity {
    fn fits(self, n: usize) -> bool {
        n >= self.required && self.max.is_none_or(|m| n <= m)
    }
}

/// The changed (or removed) overloads of a target and its siblings in the same owner, each
/// sibling with how risky its own change is (`change_rank`, 4 for none).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Overloads {
    pub(super) touched: Vec<Arity>,
    pub(super) untouched: Vec<(Arity, u8)>,
    /// The target's own `change_rank`.
    pub(super) rank: u8,
}

impl Overloads {
    /// Whether a call with `n` arguments is this target's: `None` when it means a sibling (one
    /// that alone fits it, or a riskier change that fits it too, or that takes a call no
    /// overload fits), else whether a sibling fits it as well.
    pub(super) fn claims(&self, n: usize) -> Option<bool> {
        let mine = self.touched_fits(n);
        let fitting = || self.untouched.iter().filter(|(a, _)| a.fits(n));
        let riskier = |r: u8| r < self.rank;
        if fitting().any(|&(_, r)| riskier(r)) {
            return None;
        }
        match (mine, fitting().next().is_some()) {
            (true, other) => Some(other),
            (false, true) => None,
            // No overload fits it: the riskiest change answers for it.
            (false, false) => match self.untouched.iter().any(|&(_, r)| riskier(r)) {
                true => None,
                false => Some(false),
            },
        }
    }

    /// A call with `n` arguments fits a changed or removed overload.
    pub(super) fn touched_fits(&self, n: usize) -> bool {
        self.touched.iter().any(|a| a.fits(n))
    }
}

/// The arity of the declaration `d` in `src`; `None` when it cannot be read.
pub(super) fn arity_of(src: &str, d: &SymbolDef, vb: bool) -> Option<Arity> {
    let text = src.get(d.span.start_byte..d.span.end_byte)?;
    declared_arities(text, &d.name, vb)?.first().copied()
}

/// Parameter counts of the declarations of `name` in `text` (`\0` ends a run of lines), in
/// order; `None` when one does not close its parameter list or takes a C# `this` receiver.
/// `vb`: Visual Basic, whose names match in any case and are declared by `Sub`, `Function`
/// or `Property` right before them.
pub(super) fn declared_arities(text: &str, name: &str, vb: bool) -> Option<Vec<Arity>> {
    (declared_lists(text, name, vb)?.into_iter())
        .map(parse_params)
        .collect()
}

/// The parameter list of the first declaration of `name` in `text`, squeezed and without its
/// default values, then the C++ qualifiers that make another overload (`const`, `volatile`,
/// `&`, `&&`): a C++ method's declaration and its out-of-line definition read alike. With
/// whether a body follows.
pub(super) fn declared_params(text: &str, name: &str, lang: LangId) -> Option<(String, bool)> {
    // shortcut: parameters named differently in the two read as two lists (two targets);
    // compare the types alone if that turns up in real code.
    let list = *declared_lists(text, name, lang == LangId::VisualBasic)?.first()?;
    let (parts, close) = split_top(list, &[','])?;
    let parts: Vec<&str> = (parts.iter())
        .map(|p| p.split_once('=').map_or(*p, |(p, _)| p))
        .collect();
    let mut out = squeeze(&parts.join(","), lang);
    let tail = &list[close + 1..];
    let body = tail
        .find('{')
        .is_some_and(|b| tail.find(';').is_none_or(|s| b < s));
    if lang == LangId::Cpp {
        // `noexcept`, `override`, `final` and a trailing return type make no other overload.
        let end = tail.find(['{', ';', '=', ':']).unwrap_or(tail.len());
        let quals = &tail[..tail[..end].find("->").unwrap_or(end)];
        for q in ["const", "volatile"] {
            if quals.split(|c: char| !is_ident(c)).any(|w| w == q) {
                out.push(' ');
                out.push_str(q);
            }
        }
        if quals.contains("&&") {
            out.push_str(" &&");
        } else if quals.contains('&') {
            out.push_str(" &");
        }
    }
    Some((out, body))
}

/// The text after the `(` of each declaration of `name` in `text`, as `declared_arities` reads
/// them.
fn declared_lists<'a>(text: &'a str, name: &str, vb: bool) -> Option<Vec<&'a str>> {
    let mut out = Vec::new();
    for at in word_hits(text, name, false, vb) {
        let after = &text[at + name.len()..];
        // `Foo<T>(`: C# and Kotlin type parameters after the name; VB's `Foo(Of T)(`.
        let after = after.trim_start();
        let after = match after.strip_prefix('<') {
            Some(rest) => rest.get(rest.find('>')? + 1..)?.trim_start(),
            None if vb
                && after
                    .get(..4)
                    .is_some_and(|o| o.eq_ignore_ascii_case("(of ")) =>
            {
                after.get(after.find(')')? + 1..)?.trim_start()
            }
            None => after,
        };
        let Some(params) = after.strip_prefix('(') else {
            continue;
        };
        let line_start = text[..at].rfind(['\n', '\0']).map_or(0, |i| i + 1);
        let head = &text[line_start..at];
        let declared = if vb {
            let last = head.split_whitespace().last().unwrap_or("");
            ["sub", "function", "property"]
                .iter()
                .any(|k| last.eq_ignore_ascii_case(k))
        } else {
            declares(head)
        };
        if declared {
            out.push(params);
        }
    }
    Some(out)
}

/// The line before a name and its `(` reads as a declaration's modifiers and return type
/// (`public int`, `void Cart::`, `fun`), not a call (`x = `, `return `, `a.`, `if (`).
fn declares(head: &str) -> bool {
    const NOT_DECL: &[&str] = &[
        "return", "new", "await", "throw", "yield", "else", "case", "in", "is", "as", "not", "and",
        "or", "typeof", "sizeof", "delete", "co_await",
    ];
    let head = head.trim();
    // `void Cart::total(`: the owner's path belongs to the name.
    let head = match head.strip_suffix("::") {
        Some(h) => h.trim_end_matches(is_ident),
        None => head,
    }
    .trim_end();
    let last_word = head.rsplit(|c: char| !is_ident(c)).next().unwrap_or("");
    head.chars().any(char::is_alphanumeric)
        && !["//", "/*", "*", "#"].iter().any(|p| head.starts_with(p))
        && head.ends_with(|c: char| {
            c.is_alphanumeric() || matches!(c, '_' | '>' | ']' | '?' | '*' | '&')
        })
        && !head.contains('=')
        && !NOT_DECL.contains(&last_word)
}

/// `int a, String... rest)`, `x: Int = 1, block: () -> Unit)`: the parameter list after `(`.
fn parse_params(params: &str) -> Option<Arity> {
    let mut parts: Vec<&str> = Vec::new();
    let (mut start, mut depth) = (0usize, 0i32);
    let mut end = None;
    for (i, c) in params.char_indices() {
        match c {
            '\0' => return None,
            '(' | '[' | '{' | '<' => depth += 1,
            ')' if depth == 0 => {
                end = Some(i);
                break;
            }
            // `->` in a Kotlin function type is no closing bracket.
            '>' if params[..i].ends_with('-') => {}
            ')' | ']' | '}' | '>' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(&params[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&params[start..end?]);
    let parts: Vec<&str> = parts
        .into_iter()
        .map(str::trim)
        .filter(|p| !p.is_empty() && *p != "void")
        .collect();
    if parts.first().is_some_and(|p| p.starts_with("this ")) {
        return None;
    }
    let variadic = |p: &str| {
        p.contains("...")
            || p.starts_with("params ")
            || p.contains("vararg ")
            || p.get(..11)
                .is_some_and(|w| w.eq_ignore_ascii_case("paramarray "))
    };
    let optional = |p: &str| p.contains('=') && !p.contains("==");
    let mut required = parts
        .iter()
        .filter(|p| !variadic(p) && !optional(p))
        .count();
    // Kotlin `f(a) { .. }`: a trailing lambda is passed after the parentheses.
    if parts.last().is_some_and(|p| p.contains("->")) {
        required = required.saturating_sub(1);
    }
    let max = (!parts.iter().any(|p| variadic(p))).then_some(parts.len());
    Some(Arity { required, max })
}

/// Whether `line` builds a C++ `owner` by its constructor (`User u(..)`, `Repo r{..}`,
/// `make_unique<User>(..)`, `User(..)`).
pub(super) fn constructs(line: &str, owner: &str) -> bool {
    word_hits(line, owner, true, false).any(|at| {
        let mut after = line[at + owner.len()..].trim_start();
        if let Some(rest) = after.strip_prefix('<')
            && let Some(close) = rest.find('>')
            && rest[close + 1..].trim_start().starts_with('(')
        {
            after = rest[close + 1..].trim_start();
        }
        // Built by a declared variable or a template argument: `User u(..)`, `T x{..}`,
        // `make_unique<T>(..)`; `User find(const std::string& name)` declares a function.
        let mut built = false;
        // A declaration's parameter list is no call: `User(std::string name)`, `User make()`.
        let call = |a: Vec<String>, built: bool| {
            !(a.iter().any(|a| declares_param(a)) || built && a.is_empty())
        };
        let var = after
            .find(|c: char| !is_ident_dollar(c))
            .unwrap_or(after.len());
        let rest = after[var..].trim_start();
        if let Some(r) = after.strip_prefix('>')
            && line[..at].ends_with('<')
            && r.trim_start().starts_with('(')
        {
            after = r.trim_start();
        } else if var > 0 && rest.starts_with(['(', '{']) {
            (after, built) = (rest, true);
        } else if var > 0
            && rest.starts_with([';', ','])
            && !line[..at].trim_end().ends_with(['(', ','])
        {
            // `Repo r;`: built by its default constructor.
            return true;
        }
        // `new Repo;`, `new Repo[n]`.
        if after.starts_with([';', ',', ')', '['])
            && line[..at]
                .trim_end()
                .strip_suffix("new")
                .is_some_and(|h| !h.ends_with(is_ident))
        {
            return true;
        }
        // `Repo r{}` builds one; only `Repo r()` declares a function.
        if let Some(inner) = after.strip_prefix('{') {
            return brace_args(inner).is_some_and(|a| call(a, false));
        }
        let args = after.strip_prefix('(').and_then(|inner| {
            let (parts, _) = split_top(inner, &[','])?;
            let mut args: Vec<String> = parts.into_iter().map(|p| p.trim().to_string()).collect();
            // `f()` and a trailing comma (`f(\n    1,\n)`) leave one empty part.
            if args.last().is_some_and(String::is_empty) {
                args.pop();
            }
            Some(args)
        });
        args.is_some_and(|a| call(a, built))
    })
}

/// The arguments of a brace initializer (`{repo, 1}`, after its `{`).
fn brace_args(inner: &str) -> Option<Vec<String>> {
    let mut depth = 0usize;
    let close = inner.char_indices().find_map(|(i, c)| {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' if depth > 0 => depth -= 1,
            '}' if depth == 0 => return Some(i),
            '}' => depth -= 1,
            _ => {}
        }
        None
    })?;
    let list = format!("{})", &inner[..close]);
    let (parts, _) = split_top(&list, &[','])?;
    let args = parts.into_iter().map(|p| p.trim().to_string());
    Some(args.filter(|a| !a.is_empty()).collect())
}

/// Whether `a` reads as a C++ parameter declaration (`int age`, `const User& u`), not an
/// argument: two words with nothing an expression adds.
fn declares_param(a: &str) -> bool {
    !a.contains(['(', '.', '+', '-', '"', '\'', '=', '[', '/'])
        && !a.starts_with("new ")
        && a.split(|c: char| c.is_whitespace() || c == '&' || c == '*')
            .filter(|w| !w.is_empty())
            .count()
            >= 2
}

/// `text` (after an opening bracket) split at top-level `seps` up to its closing `)`, and the
/// offset of that `)`; `None` when it does not close.
fn split_top<'a>(text: &'a str, seps: &[char]) -> Option<(Vec<&'a str>, usize)> {
    let b = text.as_bytes();
    let (mut depth, mut start, mut i) = (0usize, 0usize, 0usize);
    let mut parts = Vec::new();
    while let Some(&c) = b.get(i) {
        match c {
            // A string, or a char literal (`'x'`, `'\n'`; a lone `'` is a Rust lifetime).
            b'"' | b'`' | b'\''
                if c != b'\'' || b.get(i + 1) == Some(&b'\\') || b.get(i + 2) == Some(&b'\'') =>
            {
                let mut j = i + 1;
                while let Some(&q) = b.get(j)
                    && q != c
                {
                    j += if q == b'\\' { 2 } else { 1 };
                }
                i = j;
            }
            b'(' | b'[' | b'{' => depth += 1,
            b'<' if b.get(i + 1) != Some(&b'=')
                && b.get(i + 1) != Some(&b'<')
                && i > 0
                && b[i - 1] != b' ' =>
            {
                depth += 1
            }
            b'>' if depth > 0 && i > 0 && !matches!(b[i - 1], b'-' | b'=') => depth -= 1,
            b')' if depth == 0 => {
                parts.push(text.get(start..i)?);
                return Some((parts, i));
            }
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            _ if depth == 0 && seps.contains(&char::from(c)) => {
                parts.push(text.get(start..i)?);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// `text` without comments, a trailing comma or whitespace a token boundary does not need
/// (one space stays between two words); lower case where `lang` ignores case.
pub(super) fn squeeze(text: &str, lang: LangId) -> String {
    let hash = matches!(
        lang,
        LangId::Python | LangId::Ruby | LangId::Elixir | LangId::Bash
    );
    let mut out = String::new();
    let mut gap = false;
    let mut chars = text.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        let rest = &text[i..];
        let skip_to = |end: &str| rest.find(end).map_or(text.len(), |e| i + e + end.len());
        let comment_end = if rest.starts_with("//")
            || hash && c == '#' && !rest.starts_with("#[")
            || lang == LangId::VisualBasic && c == '\''
            || lang == LangId::Sql && rest.starts_with("--")
        {
            Some(skip_to("\n"))
        } else if rest.starts_with("/*") {
            Some(skip_to("*/"))
        } else if lang == LangId::Pascal && c == '{' {
            Some(skip_to("}"))
        } else if lang == LangId::Pascal && rest.starts_with("(*") {
            Some(skip_to("*)"))
        } else {
            None
        };
        if let Some(end) = comment_end {
            while chars.peek().is_some_and(|&(j, _)| j < end) {
                chars.next();
            }
            gap = true;
            continue;
        }
        if c.is_whitespace() {
            gap = true;
            continue;
        }
        if gap && out.ends_with(is_ident_dollar) && is_ident_dollar(c) {
            out.push(' ');
        }
        gap = false;
        // `a, b,)`: a trailing comma.
        if c == ')' && out.ends_with(',') {
            out.pop();
        }
        out.push(c);
    }
    if lang.is_case_insensitive() {
        out.to_lowercase()
    } else {
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn arities(text: &str, name: &str) -> Vec<(usize, Option<usize>)> {
        declared_arities(text, name, false)
            .unwrap_or_default()
            .iter()
            .map(|a| (a.required, a.max))
            .collect()
    }

    #[test]
    fn reads_declarations_not_calls() {
        let text = "\tprivate <T> @Nullable NamedBeanHolder<T> resolveNamedBean(\n\t\t\tResolvableType t, @Nullable Object @Nullable [] args, boolean b) {\n\0x = resolveNamedBean(a);\n\0 * resolveNamedBean(Class) docs\n";
        assert_eq!(arities(text, "resolveNamedBean"), vec![(3, Some(3))]);
        assert_eq!(arities("void f(String... xs)", "f"), vec![(0, None)]);
        assert_eq!(
            arities("public void F<T>(int a, int b = 2)", "F"),
            vec![(1, Some(2))]
        );
        assert_eq!(
            arities("fun f(a: Int, block: () -> Unit)", "f"),
            vec![(1, Some(2))]
        );
        assert_eq!(
            arities("int Cart::total(void) const {", "total"),
            vec![(0, Some(0))]
        );
        // An unclosed list (cut by `\0`) or an extension receiver cannot be judged.
        assert!(declared_arities("void f(int a,\n\0int b)", "f", false).is_none());
        assert!(declared_arities("static int F(this string s, int n)", "F", false).is_none());
    }

    #[test]
    fn reads_cpp_builds() {
        for line in [
            "Sq* p = new Sq;",
            "auto a = new Sq[3];",
            "Sq s{};",
            "f(new Sq);",
        ] {
            assert!(constructs(line, "Sq"), "{line}");
        }
        for line in ["Sq make();", "renew Sq;", "struct Sq;"] {
            assert!(!constructs(line, "Sq"), "{line}");
        }
    }

    #[test]
    fn reads_vb_declarations_in_any_case() {
        let vb = |text: &str, name: &str| -> Vec<(usize, Option<usize>)> {
            declared_arities(text, name, true)
                .unwrap_or_default()
                .iter()
                .map(|a| (a.required, a.max))
                .collect()
        };
        let text = "Public Overloads Function SCALE(ByVal a As Integer, Optional ByVal f As String = \"\") As Integer\n\0Dim y = c.Scale(1)\nPublic Sub Log(Of T)(ParamArray xs() As T)\n";
        assert_eq!(vb(text, "Scale"), vec![(1, Some(2))]);
        assert_eq!(vb(text, "log"), vec![(0, None)]);
    }
}
