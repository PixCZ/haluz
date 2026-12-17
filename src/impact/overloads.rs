//! Overloads in impact. Callers are found by name, so a change to one overload would count the
//! callers of its untouched siblings too: a call whose argument count fits only an untouched
//! overload calls that one. Read from declaration text, the same way for the new source, the
//! diff's removed lines and a lookup's signatures; whatever cannot be read keeps every caller.

use crate::ir::{LangId, SymbolDef, eq_ignore_case};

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

/// The changed (or removed) overloads of a target and its untouched siblings in the same owner.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Overloads {
    pub(super) touched: Vec<Arity>,
    pub(super) untouched: Vec<Arity>,
}

impl Overloads {
    /// A call with `n` arguments can only mean an untouched overload.
    pub(super) fn other_overload(&self, n: usize) -> bool {
        self.untouched.iter().any(|a| a.fits(n)) && !self.touched_fits(n)
    }

    /// A call with `n` arguments fits a changed or removed overload.
    pub(super) fn touched_fits(&self, n: usize) -> bool {
        self.touched.iter().any(|a| a.fits(n))
    }
}

/// Languages whose overloads are separate methods told apart by their arguments (TypeScript's
/// overload signatures share one body; Scala's implicit parameter lists hide arguments).
pub(super) fn overloaded(lang: LangId) -> bool {
    matches!(
        lang,
        LangId::Java | LangId::CSharp | LangId::Kotlin | LangId::Cpp | LangId::VisualBasic
    )
}

/// Arities of `touched` and `others` (same-owner overloads in `src`), widened by the old ones a
/// signature change removed (`old`: the diff's removed lines). `None` when one cannot be read.
pub(super) fn split(
    src: &str,
    touched: &[&SymbolDef],
    others: &[&SymbolDef],
    signature_changed: bool,
    old: Option<&str>,
    vb: bool,
) -> Option<Overloads> {
    if touched.is_empty() || others.is_empty() {
        return None;
    }
    let arity = |d: &&SymbolDef| {
        let text = src.get(d.span.start_byte..d.span.end_byte)?;
        declared_arities(text, &d.name, vb)?.first().copied()
    };
    let mut touched: Vec<Arity> = touched.iter().map(arity).collect::<Option<_>>()?;
    if signature_changed {
        let before = declared_arities(old?, &others.first()?.name, vb)?;
        if before.is_empty() {
            return None;
        }
        touched.extend(before);
    }
    let untouched = others.iter().map(arity).collect::<Option<_>>()?;
    Some(Overloads { touched, untouched })
}

/// Parameter counts of the declarations of `name` in `text` (`\0` ends a run of lines), in
/// order; `None` when one does not close its parameter list or takes a C# `this` receiver.
/// `vb`: Visual Basic, whose names match in any case and are declared by `Sub`, `Function`
/// or `Property` right before them.
pub(super) fn declared_arities(text: &str, name: &str, vb: bool) -> Option<Vec<Arity>> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = Vec::new();
    let at_name = |at: usize| {
        let cand = text.get(at..at + name.len())?;
        (cand == name || (vb && eq_ignore_case(cand, name))).then_some(at)
    };
    for at in text.char_indices().filter_map(|(at, _)| at_name(at)) {
        let after = &text[at + name.len()..];
        if text[..at].ends_with(word) || after.starts_with(word) {
            continue;
        }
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
            out.push(parse_params(params)?);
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
        Some(h) => h.trim_end_matches(|c: char| c.is_alphanumeric() || c == '_'),
        None => head,
    }
    .trim_end();
    let last_word = head
        .rsplit(|c: char| !(c.is_alphanumeric() || c == '_'))
        .next()
        .unwrap_or("");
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
