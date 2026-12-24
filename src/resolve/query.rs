use std::path::Path;

use super::MAX_EXACT_TERMS;
use crate::ir::normalize_type_name;
use crate::lang::for_path;
use crate::text::is_ident_dollar;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ParsedQuery {
    Qualified {
        owner_type: Option<String>,
        symbol: String,
        arg_types: Option<Vec<String>>,
    },
    SingleIdent {
        ident: String,
        selector_hint: bool,
    },
    Natural(Vec<String>),
}

pub(super) fn parse_query(raw: &str) -> ParsedQuery {
    let trimmed = raw.trim();
    // Rust `pub async fn name`: the declaration's own words are no names.
    let trimmed = match trimmed.split_once("fn ") {
        Some((head, name))
            if head.split_whitespace().all(|w| {
                matches!(w, "async" | "const" | "unsafe") || w == "pub" || w.starts_with("pub(")
            }) && !head.ends_with(is_ident_dollar) =>
        {
            name.trim()
        }
        _ => trimmed,
    };

    // Check for `Owner.method(Arg1, Arg2)` / `Owner::method(...)` / `method(Arg1)`
    if let Some((head, args_part)) = split_call_signature(trimmed) {
        // `Ov.Gn<T>(T)`: a method's own type parameters are not part of its name.
        let head = match head.rfind('<') {
            Some(i)
                if head.ends_with('>')
                    && head[i + 1..head.len() - 1]
                        .split(',')
                        .all(|p| is_identifier(p.trim())) =>
            {
                &head[..i]
            }
            _ => head,
        };
        let arg_types: Vec<String> = if args_part.trim().is_empty() {
            Vec::new()
        } else {
            args_part
                .split(',')
                // `GrantedAuthority...`: the element type; each passed argument is one element.
                .map(|s| {
                    let s = s.trim().trim_end_matches("...");
                    // C# `R(ref int)`, `O(out int)`: the passing mode is not the type;
                    // `spells` reads it.
                    let s = ["ref ", "out ", "in "]
                        .iter()
                        .find_map(|m| s.strip_prefix(m))
                        .unwrap_or(s);
                    normalize_type_name(s)
                })
                .filter(|s| !s.is_empty())
                .collect()
        };
        if let Some((owner, sym)) = split_qualified_name(head) {
            return ParsedQuery::Qualified {
                owner_type: Some(owner),
                symbol: sym,
                arg_types: Some(arg_types),
            };
        }
        if is_identifier(head) {
            return ParsedQuery::Qualified {
                owner_type: None,
                symbol: head.to_string(),
                arg_types: Some(arg_types),
            };
        }
    }

    if extract_quoted_phrases(trimmed).is_some() {
        return ParsedQuery::Natural(Vec::new());
    }

    if trimmed.len() >= 3
        && ((trimmed.starts_with('"') && trimmed.ends_with('"'))
            || (trimmed.starts_with('\'') && trimmed.ends_with('\'')))
    {
        return ParsedQuery::Natural(extract_query_tokens(&trimmed[1..trimmed.len() - 1]));
    }

    if !trimmed.contains(char::is_whitespace) {
        // HTML tag query `<gov-button>` -> `gov-button`
        if let Some(inner) = trimmed.strip_prefix('<').and_then(|s| s.strip_suffix('>'))
            && (is_identifier(inner) || is_web_identifier(inner))
        {
            return ParsedQuery::SingleIdent {
                ident: inner.to_string(),
                selector_hint: true,
            };
        }
        // CSS selector query `.gov-navigation` / `#main-nav`
        if let Some(rest) = trimmed
            .strip_prefix('.')
            .or_else(|| trimmed.strip_prefix('#'))
            && (is_identifier(rest) || is_web_identifier(rest))
        {
            return ParsedQuery::SingleIdent {
                ident: rest.to_string(),
                selector_hint: true,
            };
        }
        if let Some((owner, sym)) = split_qualified_name(trimmed) {
            return ParsedQuery::Qualified {
                owner_type: Some(owner),
                symbol: sym,
                arg_types: None,
            };
        }
        if is_identifier(trimmed) {
            return ParsedQuery::SingleIdent {
                ident: trimmed.to_string(),
                selector_hint: false,
            };
        }
        if is_web_identifier(trimmed) {
            return ParsedQuery::SingleIdent {
                ident: trimmed.to_string(),
                selector_hint: true,
            };
        }
    }

    // Natural-language / multi-term query.
    let tokens = extract_query_tokens(trimmed);
    if tokens.len() == 2
        && is_identifier(&tokens[0])
        && starts_uppercase(&tokens[0])
        && !starts_uppercase(&tokens[1])
    {
        return ParsedQuery::Qualified {
            owner_type: Some(tokens[0].clone()),
            symbol: tokens[1].clone(),
            arg_types: None,
        };
    }
    if tokens.len() == 1 {
        let tok = &tokens[0];
        if let Some((owner, sym)) = split_qualified_name(tok) {
            return ParsedQuery::Qualified {
                owner_type: Some(owner),
                symbol: sym,
                arg_types: None,
            };
        }
        return ParsedQuery::SingleIdent {
            ident: tok.clone(),
            selector_hint: is_web_identifier(tok),
        };
    }
    ParsedQuery::Natural(tokens)
}

fn split_call_signature(s: &str) -> Option<(&str, &str)> {
    let open = s.find('(')?;
    let close = s.rfind(')')?;
    if close <= open || close != s.len() - 1 {
        return None;
    }
    let head = s[..open].trim();
    // `G<T, U>(..)`: only the name before `<` has to be one word.
    if head
        .split('<')
        .next()
        .is_some_and(|name| name.contains(char::is_whitespace))
    {
        return None;
    }
    Some((head, &s[open + 1..close]))
}

fn split_qualified_name(s: &str) -> Option<(String, String)> {
    for sep in ["::", ".", "#"] {
        if let Some((left, right)) = s.rsplit_once(sep) {
            let l = normalize_type_name(left);
            let r = right.trim();
            // Only the member may end in `?`/`!` (`Foo.valid?`); `user!.save` is not an owner.
            // TS/JS private fields keep their leading `#` (`Base.#r`).
            // A component's event may be `AppPagination.page-change`.
            let valid_member = is_identifier(r)
                || sep == "."
                    && (r.strip_prefix('#').is_some_and(is_identifier)
                        || starts_uppercase(&l) && is_web_identifier(r));
            if is_identifier(&l) && !l.ends_with(['?', '!']) && valid_member {
                return Some((l, r.to_string()));
            }
        }
    }
    None
}

pub(super) fn is_identifier(s: &str) -> bool {
    // Ruby/Elixir names may end in one `?` or `!` (`valid?`, `save!`).
    let s = s.strip_suffix(['?', '!']).unwrap_or(s);
    !s.is_empty()
        && s.chars().all(is_ident_dollar)
        && s.chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_' || c == '$')
}

fn is_web_identifier(s: &str) -> bool {
    !s.is_empty()
        && s.contains('-')
        && s.chars().any(|c| c.is_ascii_alphabetic())
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '$'))
}

pub(super) fn starts_uppercase(s: &str) -> bool {
    s.chars().next().is_some_and(char::is_uppercase)
}

/// Words of a question or request, not names: dropped from a query of several words.
const STOPWORDS: &[&str] = &[
    "how",
    "does",
    "do",
    "is",
    "are",
    "where",
    "what",
    "who",
    "which",
    "when",
    "why",
    "the",
    "a",
    "an",
    "in",
    "on",
    "of",
    "to",
    "for",
    "with",
    "from",
    "by",
    "and",
    "or",
    "call",
    "calls",
    "called",
    "calling",
    "use",
    "uses",
    "used",
    "using",
    "method",
    "function",
    "class",
    "struct",
    "interface",
    "trait",
    "find",
    "show",
    "get",
    // Czech stopwords
    "kde",
    "jak",
    "co",
    "kdo",
    "se",
    "je",
    "jsou",
    "vola",
    "volá",
    "pouziva",
    "používá",
    "metoda",
    "metodu",
    "tridy",
    "třídy",
    "trida",
    "třída",
    "funkce",
    "najdi",
    "ukaz",
];

/// Of `STOPWORDS`, the ones only a sentence has: with none of them a query is a list of names.
const ASKING: &[&str] = &[
    "how", "does", "do", "is", "are", "where", "what", "who", "which", "when", "why", "the", "a",
    "an", "kde", "jak", "co", "kdo", "se", "je", "jsou",
];

/// Of `STOPWORDS`, the ones that join the words of a lower-case request (`send mail with file`).
const JOINING: &[&str] = &[
    "in", "on", "of", "to", "for", "with", "from", "by", "and", "or",
];

/// The stop words dropped from a list of names (`Execute ExecuteC Find`, `Emitter on off`),
/// where one may be a name the caller meant; none for a question, quoted text or a signature.
/// The caller leaves out the ones its answer lists after all.
pub(super) fn skipped_fillers(raw: &str) -> Vec<String> {
    let stop = |w: &str, list: &[&str]| list.contains(&w.to_ascii_lowercase().as_str());
    // A file path's segments are no words of the query.
    let path = |w: &&str| w.contains(['/', '\\']) && w.contains('.');
    let words: Vec<String> = (raw.split_whitespace())
        .filter(|w| !path(w))
        .flat_map(query_words)
        .collect();
    if raw.contains(['"', '\'', '(']) || words.len() < 2 || words.iter().any(|w| stop(w, ASKING)) {
        return Vec::new();
    }
    let mut out: Vec<String> = Vec::new();
    for w in words.into_iter().filter(|w| stop(w, STOPWORDS)) {
        if !out.contains(&w) {
            out.push(w);
        }
    }
    out
}

/// Whether a query shaped like a sentence is one (or quoted text), not lower-case names.
pub(super) fn is_prose(raw: &str) -> bool {
    let of_prose = |w: &str| {
        let w = w.to_ascii_lowercase();
        ASKING.contains(&w.as_str()) || JOINING.contains(&w.as_str())
    };
    raw.contains(['"', '\'']) || raw.split_whitespace().any(of_prose)
}

/// A request (`find callers of X`) opens with a stop word; a list of names does not.
pub(super) fn opens_with_filler(raw: &str) -> bool {
    (query_words(raw).next()).is_some_and(|w| STOPWORDS.contains(&w.to_ascii_lowercase().as_str()))
}

/// The words of a query as [`extract_query_tokens`] splits them, stop words included.
fn query_words(raw: &str) -> impl Iterator<Item = String> + '_ {
    raw.split(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | '.' | ':' | '-'))
        .map(|t| t.trim_matches(|c: char| c == '.' || c == ':'))
        .filter(|t| t.len() >= 2)
        .map(str::to_string)
}

pub(super) fn extract_query_tokens(raw: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for tok in query_words(raw) {
        if !STOPWORDS.contains(&tok.to_ascii_lowercase().as_str()) && !out.contains(&tok) {
            out.push(tok);
        }
    }
    out
}

/// The names of a query of several, each as written (`gone?`, `.card`, `A.f(int, String)`), so it
/// is read as it would be alone; a word that is no name falls apart as [`extract_query_tokens`]
/// splits it.
pub(super) fn query_names(raw: &str) -> Vec<String> {
    let mut depth = 0usize;
    let words = raw.split(|c: char| {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            _ => {}
        }
        depth == 0 && c.is_whitespace()
    });
    let mut out: Vec<String> = Vec::new();
    for word in words {
        // `load() save()` lists methods; it does not ask for the overloads without parameters.
        let word = word.strip_suffix("()").unwrap_or(word);
        let tokens = extract_query_tokens(word);
        // `src/a.rs` and `A,b` are several words.
        let written = |c: char| is_ident_dollar(c) || ".:#<>?!-".contains(c);
        let whole = !tokens.is_empty()
            && word
                .split('(')
                .next()
                .is_some_and(|w| w.chars().all(written))
            && match parse_query(word) {
                ParsedQuery::SingleIdent { ident, .. } => {
                    word.trim_start_matches(['.', '#', '<'])
                        .trim_end_matches('>')
                        == ident
                }
                ParsedQuery::Qualified { symbol, .. } => {
                    word.ends_with(&symbol) || word.ends_with(')')
                }
                ParsedQuery::Natural(_) => false,
            };
        let names = if whole {
            vec![word.to_string()]
        } else {
            tokens
        };
        for name in names {
            if !out.contains(&name) {
                out.push(name);
            }
        }
    }
    out
}

pub(super) fn extract_quoted_phrases(trimmed: &str) -> Option<Vec<String>> {
    let mut s = trimmed;
    let mut out = Vec::new();
    while !s.is_empty() {
        let quote = s.as_bytes().first().copied()?;
        if !matches!(quote, b'"' | b'\'') {
            return None;
        }
        let rest = &s[1..];
        let close = rest.find(quote as char)?;
        let inner = rest[..close].trim();
        if inner.len() < 3 {
            return None;
        }
        out.push(inner.to_string());
        s = &rest[close + 1..];
        if s.is_empty() {
            break;
        }
        if !s.starts_with(char::is_whitespace) {
            return None;
        }
        s = s.trim_start();
    }
    (2..=MAX_EXACT_TERMS).contains(&out.len()).then_some(out)
}

/// Quoted text, or 3+ words whose words after the first are plain lowercase, reads as a
/// message (`Working outside of application context`) rather than a list of identifiers.
pub(super) fn looks_like_sentence(raw: &str) -> bool {
    let t = raw.trim();
    if extract_quoted_phrases(t).is_some() {
        return true;
    }
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\'')))
    {
        return true;
    }
    let words: Vec<&str> = t.split_whitespace().collect();
    // `valid? save! run` lists Ruby methods; a message has one such word (`Oops! not found`).
    let marked = words.iter().filter(|w| w.ends_with(['?', '!'])).count();
    words.len() >= 3
        && marked < 2
        && words[1..].iter().all(|w| {
            w.chars()
                .all(|c| c.is_lowercase() || c.is_ascii_punctuation() && c != '_')
        })
}

pub(super) fn looks_like_file_path(q: &str) -> bool {
    !q.contains(char::is_whitespace)
        && (q.contains('/') || q.contains('\\') || for_path(Path::new(q)).is_some())
}

/// `data-test="odeslat"`, `[data-test=odeslat]`: the spellings an attribute selector appears in
/// (HTML, a CSS selector in a string, an escaped string). None unless the query has that shape.
pub(super) fn attribute_phrases(q: &str) -> Option<Vec<String>> {
    let q = q.trim();
    let inner = q
        .strip_prefix('[')
        .map_or(q, |s| s.strip_suffix(']').unwrap_or(s));
    let (name, value) = inner.split_once('=')?;
    let (name, value) = (name.trim(), value.trim().trim_matches(['"', '\'', '\\']));
    let name_ok = !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '-' | '_' | ':' | '.'));
    let value_ok = !value.is_empty()
        && !value.starts_with('=')
        && !value.contains(|c: char| c.is_whitespace() || matches!(c, '"' | '\'' | '[' | ']'));
    (name_ok && value_ok).then(|| {
        vec![
            format!("{name}=\"{value}\""),
            format!("{name}='{value}'"),
            format!("{name}=\\\"{value}\\\""),
            format!("{name}={value}"),
        ]
    })
}
