//! Plain-text helpers shared by the resolver and impact analysis: whole-word hits and lines.

use crate::ir::{LangId, eq_ignore_case};

/// A character of an identifier: a letter of any script, a digit or `_`.
pub fn is_ident(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// [`is_ident`] plus `$`, part of a name in JS/TS, Java, Kotlin and PHP.
pub fn is_ident_dollar(c: char) -> bool {
    is_ident(c) || c == '$'
}

/// The byte offsets where `name` stands in `text` as a whole word: no identifier character
/// (`$` one too when `dollar`) touches it on either side. `any_case` (Visual Basic) also takes
/// it in another case, trying every character boundary.
pub fn word_hits<'t>(
    text: &'t str,
    name: &'t str,
    dollar: bool,
    any_case: bool,
) -> impl Iterator<Item = usize> + 't {
    let word = move |c: char| {
        if dollar {
            is_ident_dollar(c)
        } else {
            is_ident(c)
        }
    };
    let starts: Box<dyn Iterator<Item = usize> + 't> = if any_case {
        Box::new(text.char_indices().map(|(at, _)| at).filter(move |&at| {
            text.get(at..at + name.len())
                .is_some_and(|c| c == name || eq_ignore_case(c, name))
        }))
    } else {
        Box::new(text.match_indices(name).map(|(at, _)| at))
    };
    starts.filter(move |&at| {
        !text[..at].ends_with(word) && !text[at + name.len()..].starts_with(word)
    })
}

/// Whether `line` holds `name` as a whole word.
pub fn has_word(line: &str, name: &str) -> bool {
    word_hits(line, name, false, false).next().is_some()
}

/// Whether the trimmed line `t` is a whole comment line in `lang`.
pub(crate) fn is_comment(t: &str, lang: LangId) -> bool {
    use LangId::*;
    let starts = |ps: &[&str]| ps.iter().any(|p| t.starts_with(p));
    // A block comment's ` * text`, `*/`; `*x = 5;` dereferences.
    let block = || starts(&["//", "/*", "* ", "*\t", "*/"]) || t == "*";
    match lang {
        VisualBasic => {
            t.starts_with('\'') || t.get(..4).is_some_and(|w| w.eq_ignore_ascii_case("rem "))
        }
        // `{$IFDEF X}` and `(*$R+*)` are compiler directives.
        Pascal => starts(&["//", "{", "(*"]) && !starts(&["{$", "(*$"]),
        Sql => t.starts_with("--") || block(),
        Lua => t.starts_with("--"),
        Python | Ruby | Elixir | Bash => t.starts_with('#'),
        // `<!-- note --> <b>` holds markup; a `<script>` has comments of its own.
        Html => {
            block()
                || (t.strip_prefix("<!--")).is_some_and(|c| {
                    c.split_once("-->")
                        .is_none_or(|(_, after)| after.is_empty())
                })
        }
        // PHP 8 attributes are `#[..]`.
        Php => block() || (t.starts_with('#') && !t.starts_with("#[")),
        // C-like: `#` starts a directive or an attribute.
        _ => block(),
    }
}

/// The byte offset where 1-based `line` starts in `src`.
pub fn line_start(src: &str, line: usize) -> Option<usize> {
    match line {
        0 => None,
        1 => Some(0),
        _ => (src.match_indices('\n')).nth(line - 2).map(|(i, _)| i + 1),
    }
}

/// The 1-based line of byte offset `at` in `src`.
pub fn line_of(src: &str, at: usize) -> usize {
    src.get(..at).map_or(0, |b| b.matches('\n').count()) + 1
}

/// The start offset and text of 1-based `line` in `src`, its `\r` kept.
pub fn row(src: &str, line: usize) -> Option<(usize, &str)> {
    let start = line_start(src, line)?;
    let rest = src.get(start..)?;
    Some((start, rest.split('\n').next().unwrap_or("")))
}
