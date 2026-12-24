//! SQL inside host-language strings (`jdbc.query("SELECT .. FROM orders")`, `@Query("select ..")`):
//! the tables and routines it names are uses in the enclosing method, so a table query finds its
//! code users next to the DDL. So is a string that is just such a name
//! (`Execute("[dbo].[Order_Close]", CommandType.StoredProcedure)`).

use tree_sitter::Node;

use crate::ir::{CallSite, FileFacts, LangId, ReceiverExpr, SqlForm, SqlUse};
use crate::lang::sql::embedded_calls;
use crate::lang::sql_scan::{Scan, SqlRef};

fn is_string(lang: LangId, kind: &str) -> bool {
    match lang {
        LangId::Java | LangId::Rust => matches!(kind, "string_literal" | "raw_string_literal"),
        LangId::Kotlin => matches!(kind, "string_literal" | "multiline_string_literal"),
        LangId::CSharp => matches!(
            kind,
            "string_literal"
                | "verbatim_string_literal"
                | "raw_string_literal"
                | "interpolated_string_expression"
        ),
        LangId::Go => matches!(kind, "interpreted_string_literal" | "raw_string_literal"),
        LangId::Python | LangId::Scala => kind == "string",
        LangId::TypeScript | LangId::JavaScript => matches!(kind, "string" | "template_string"),
        LangId::Php => matches!(kind, "string" | "encapsed_string"),
        _ => false,
    }
}

fn supported(lang: LangId) -> bool {
    is_string(lang, "string")
        || is_string(lang, "string_literal")
        || is_string(lang, "interpreted_string_literal")
}

/// `"a" + b + "c"`, `"a" . $b` and Python's `"a" "b"`.
fn is_concat(n: Node<'_>, src: &[u8]) -> bool {
    is_concat_kind(n, n.kind(), src)
}

fn is_concat_kind(n: Node<'_>, kind: &str, src: &[u8]) -> bool {
    kind == "concatenated_string"
        || (matches!(
            kind,
            "binary_expression" | "additive_expression" | "binary_operator"
        ) && n
            .child_by_field_name("operator")
            .is_some_and(|o| matches!(&src[o.byte_range()], b"+" | b".")))
}

/// Joined SQL text plus where each piece came from, so a call maps back to the source line.
struct Joined {
    text: Vec<u8>,
    /// (offset in `text`, source byte, source line), one per string piece.
    pieces: Vec<(usize, usize, usize)>,
}

impl Joined {
    fn push_string(&mut self, n: Node<'_>, src: &[u8]) {
        let raw = &src[n.byte_range()];
        let lead = raw
            .iter()
            .take_while(|b| !matches!(b, b'"' | b'\'' | b'`'))
            .count();
        let quote = raw.get(lead).copied().unwrap_or(b'"');
        let open = raw[lead..].iter().take_while(|&&b| b == quote).count();
        let open = open.min(3);
        let body_start = (lead + open).min(raw.len());
        // `r#"..."#` closes with the same number of `#` it opened with.
        let hashes = raw[..lead].iter().filter(|&&b| b == b'#').count();
        let body_end = raw.len().saturating_sub(open + hashes).max(body_start);
        // Raw strings (Go backticks, Rust `r".."`, C# `@".."`) have no escapes.
        let raw_kind = matches!(n.kind(), "raw_string_literal" | "verbatim_string_literal")
            || raw[..lead].iter().any(|b| matches!(b, b'r' | b'R' | b'@'));
        // C# `$"{x}"`, Python `f"{x}"`.
        let holes = raw[..lead].iter().any(|b| matches!(b, b'$' | b'f' | b'F'));
        let body = &raw[body_start..body_end];
        self.pieces.push((
            self.text.len(),
            n.start_byte() + body_start,
            n.start_position().row + 1,
        ));
        let mut i = 0;
        while i < body.len() {
            let b = body[i];
            let next = body.get(i + 1).copied();
            // Same-length rewrites keep offsets: escapes become blanks, `${..}`/`#{..}` a blank
            // placeholder SQL accepts as a parameter.
            if b == b'\\' && next.is_some() && !raw_kind {
                self.text
                    .extend_from_slice(if next == Some(b'"') { b" \"" } else { b"  " });
                i += 2;
            } else if b == b':'
                && next.is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
                && !self
                    .text
                    .last()
                    .is_some_and(|&p| p == b':' || p.is_ascii_alphanumeric())
            {
                // Named parameter (`:id`): SQL has no such token, so blank it to `?`.
                let len = body[i + 1..]
                    .iter()
                    .take_while(|c| c.is_ascii_alphanumeric() || **c == b'_')
                    .count();
                self.text.push(b'?');
                self.text.extend(std::iter::repeat_n(b' ', len));
                i += len + 1;
            } else if b == b'?' && next.is_some_and(|c| c.is_ascii_digit()) {
                // JPQL's `?1`, which the grammar lacks.
                let digits = (body[i + 1..].iter()).take_while(|c| c.is_ascii_digit());
                let len = digits.count();
                self.text.push(b'?');
                self.text.extend(std::iter::repeat_n(b' ', len));
                i += len + 1;
            } else if b == b'%' && matches!(next, Some(b's' | b'd')) {
                self.text.extend_from_slice(b"? ");
                i += 2;
            } else if (matches!(b, b'$' | b'#') && next == Some(b'{')
                || holes && b == b'{' && next != Some(b'{'))
                && let Some(end) = body[i..].iter().position(|&c| c == b'}')
            {
                self.text.push(b'?');
                self.text.extend(std::iter::repeat_n(b' ', end));
                i += end + 1;
            } else {
                self.text.push(b);
                i += 1;
            }
        }
        self.text.push(b' ');
    }

    fn push_other(&mut self) {
        self.text.extend_from_slice(b" ? ");
    }
}

fn flatten<'a>(
    lang: LangId,
    n: Node<'a>,
    src: &[u8],
    joined: &mut Joined,
    others: &mut Vec<Node<'a>>,
) {
    if is_concat(n, src) {
        let mut c = n.walk();
        for ch in n.named_children(&mut c) {
            flatten(lang, ch, src, joined, others);
        }
    } else if n.kind() == "parenthesized_expression" && n.named_child_count() == 1 {
        if let Some(inner) = n.named_child(0) {
            flatten(lang, inner, src, joined, others);
        }
    } else if is_string(lang, n.kind()) {
        joined.push_string(n, src);
        // The code in `$"{Get("SELECT ..")}"` has strings of its own.
        let mut c = n.walk();
        others.extend((n.named_children(&mut c)).filter(|ch| ch.kind() == "interpolation"));
    } else {
        joined.push_other();
        others.push(n);
    }
}

/// Statement shapes that prose does not produce: "Select an option from the list" also parses.
fn looks_like_sql(text: &[u8]) -> bool {
    // Tabs and line breaks separate keywords just like spaces do.
    let lower: String = String::from_utf8_lossy(text)
        .chars()
        .map(|c| {
            if c.is_whitespace() {
                ' '
            } else {
                c.to_ascii_lowercase()
            }
        })
        .collect();
    let t = lower.trim_start();
    let after = |w: &str| t.split_once(w).map(|(_, rest)| rest.trim());
    let single_name = |r: &str| {
        r.split(|c: char| c.is_whitespace() || c == ';')
            .filter(|w| !w.is_empty())
            .count()
            <= 1
    };
    if let Some(rest) = t.strip_prefix("select") {
        let list = rest.split(" from ").next().unwrap_or("").trim();
        // A lone column needs a SQL-only clause: "Select one from the list" is prose.
        let clause = [" where ", " join ", " order by ", " group by "]
            .iter()
            .any(|c| t.contains(c));
        t.contains(" from ")
            && (list.contains([',', '*', '(', '.'])
                || list.contains(" as ")
                || (single_name(list) && clause))
    } else if t.starts_with("insert") {
        t.contains(" into ") && (t.contains(" values") || t.contains(" select ") || t.contains('('))
    } else if t.starts_with("update") {
        after(" set ").is_some_and(|r| r.contains('='))
    } else if t.starts_with("delete") {
        after(" from ").is_some_and(|r| r.contains(" where "))
    } else {
        (t.starts_with("merge") && t.contains(" into ") && t.contains(" using "))
            || (t.starts_with("with ") && t.contains(" as (") && t.contains(" select "))
    }
}

/// The names in a host string: where, in which schema, and how sure the string is SQL.
fn names(text: &[u8]) -> Vec<SqlUse> {
    let shaped = looks_like_sql(text);
    // Neither a name nor a statement: most strings of a program.
    let word = text.trim_ascii();
    let single = word.starts_with(b"[") || !word.contains(&b' ');
    if !shaped && single && word.len() > MAX_NAME {
        return Vec::new();
    }
    let scan = Scan::new(text);
    let named = |r: SqlRef, form: SqlForm| SqlUse {
        site: CallSite {
            callee_name: r.name,
            receiver: None,
            args: Vec::new(),
            enclosing_symbol: None,
            enclosing_type: None,
            line: 0,
            byte_offset: r.start,
            type_args: Vec::new(),
            ref_args: 0,
        },
        form: match form {
            SqlForm::Key if r.schema.is_some() => SqlForm::Named,
            _ => form,
        },
        schema: r.schema,
        routine: r.routine,
    };
    if !shaped && single {
        // `total` or `status` is a key or a label far more often than a table.
        let compound = |n: &str| n.chars().skip(1).any(|c| c.is_uppercase() || c == '_');
        return (scan.only_name().into_iter())
            .filter(|(r, quoted)| {
                *quoted || r.schema.as_deref().is_some_and(|s| s != "?") || compound(&r.name)
            })
            .map(|(r, _)| named(r, SqlForm::Key))
            .collect();
    }
    let verb = scan.verb().filter(|(v, _)| VERBS.contains(&v.as_str()));
    if !shaped && verb.is_none() {
        return Vec::new();
    }
    // "Select a year, then a month from Report" has the shape, but is no statement.
    let parsed = embedded_calls(text);
    let form = match verb {
        _ if parsed.is_none() => SqlForm::Weak,
        _ if shaped => SqlForm::Statement,
        Some((_, true)) => SqlForm::Named,
        _ => SqlForm::Weak,
    };
    // T-SQL the grammar lacks, and `CALL x(..)`: prose writes neither `[dbo].[x]` nor that.
    let called = scan.is_call();
    let form_of = |r: &SqlRef| match form {
        SqlForm::Weak if called || r.schema.is_some() && text[r.start] == b'[' => SqlForm::Named,
        _ => form,
    };
    let mut out: Vec<_> = (scan.refs().into_iter())
        .filter(|r| scan.ends_as_sql(r))
        .map(|r| {
            let form = form_of(&r);
            named(r, form)
        })
        .collect();
    if shaped {
        for call in parsed.unwrap_or_default() {
            if !(out.iter()).any(|u| u.site.byte_offset == call.byte_offset) {
                let schema = match call.receiver {
                    Some(ReceiverExpr::Ident(s)) => Some(s),
                    _ => None,
                };
                out.push(SqlUse {
                    site: CallSite {
                        receiver: None,
                        enclosing_symbol: None,
                        enclosing_type: None,
                        args: Vec::new(),
                        ..call
                    },
                    schema,
                    form,
                    routine: false,
                });
            }
        }
    }
    out
}

/// The longest string read as an object's name: `[database].[schema].[name]`.
const MAX_NAME: usize = 200;

/// What starts a statement, or a batch that runs a routine.
const VERBS: &[&str] = &[
    "ALTER", "BEGIN", "CALL", "CREATE", "DECLARE", "DELETE", "DROP", "EXEC", "EXECUTE", "IF",
    "INSERT", "MERGE", "SELECT", "SET", "TRUNCATE", "UPDATE", "WITH",
];

fn emit(joined: &Joined, src: &[u8], facts: &mut FileFacts) {
    for found in names(&joined.text) {
        let site = found.site;
        let Some(&(from, src_start, src_row)) = joined
            .pieces
            .iter()
            .rev()
            .find(|(off, _, _)| *off <= site.byte_offset)
        else {
            continue;
        };
        let byte = src_start + (site.byte_offset - from);
        // Innermost real symbol or type around the string.
        let sym = facts
            .symbols
            .iter()
            .enumerate()
            .filter(|(_, s)| {
                s.kind != crate::ir::SymbolKind::Variable
                    && s.span.start_byte <= byte
                    && byte <= s.span.end_byte
            })
            .min_by_key(|(_, s)| s.span.end_byte - s.span.start_byte)
            .map(|(i, _)| i);
        let enclosing_type = sym
            .and_then(|i| facts.symbols[i].owner_type.clone())
            .or_else(|| {
                facts
                    .types
                    .iter()
                    .filter(|t| t.span.start_byte <= byte && byte <= t.span.end_byte)
                    .min_by_key(|t| t.span.end_byte - t.span.start_byte)
                    .map(|t| t.name.clone())
            });
        let line = src_row + src[src_start..byte].iter().filter(|&&b| b == b'\n').count();
        facts.sql_uses.push(SqlUse {
            site: CallSite {
                enclosing_symbol: sym,
                enclosing_type,
                line,
                byte_offset: byte,
                ..site
            },
            ..found
        });
    }
}

/// The tables the MyBatis statement or fragment `element` names; `id` is its symbol's index.
pub(super) fn mapper_sql(src: &[u8], element: Node<'_>, id: Option<usize>, facts: &mut FileFacts) {
    // Same-length rewrites keep offsets: markup becomes blanks, `#{x}` a parameter.
    let mut text = src[element.byte_range()].to_vec();
    let mut i = 0;
    let mut cdata = false;
    while i < text.len() {
        let rest = &text[i..];
        let past = |end: &[u8]| {
            (rest.windows(end.len()).position(|w| w == end)).map_or(rest.len(), |n| n + end.len())
        };
        let (len, put): (usize, &[u8]) = match rest {
            _ if rest.starts_with(b"]]>") => {
                cdata = false;
                (3, b"")
            }
            // `<![CDATA[ a < 3 ]]>`: there it is an operator.
            [b'<', ..] if cdata => {
                i += 1;
                continue;
            }
            _ if rest.starts_with(b"<![CDATA[") => {
                cdata = true;
                (9, b"")
            }
            _ if rest.starts_with(b"<!--") => (past(b"-->"), b""),
            _ if rest.starts_with(b"<set") => (past(b">"), b" set"),
            _ if rest.starts_with(b"<where") => (past(b">"), b" where"),
            // The fragment may start at its `FROM`; one included may be a list of columns.
            _ if rest.starts_with(b"<sql ") => (past(b">"), b"select ?"),
            _ if rest.starts_with(b"<include") => (past(b">"), b"?"),
            _ if rest.starts_with(b"&lt;") => (4, b"<"),
            _ if rest.starts_with(b"&gt;") => (4, b">"),
            _ if rest.starts_with(b"#{") || rest.starts_with(b"${") => (past(b"}"), b"?"),
            // A `>` may stand in a quoted `test="a > 1"`.
            [b'<', ..] => {
                let mut quote = None;
                let end = rest.iter().position(|&b| {
                    match quote {
                        Some(q) if q == b => quote = None,
                        None if matches!(b, b'"' | b'\'') => quote = Some(b),
                        _ => {}
                    }
                    quote.is_none() && b == b'>'
                });
                (end.map_or(rest.len(), |e| e + 1), b"")
            }
            _ => {
                i += 1;
                continue;
            }
        };
        for (at, b) in text[i..i + len].iter_mut().enumerate() {
            *b = match put.get(at) {
                Some(p) => *p,
                None if *b == b'\n' => b'\n',
                None => b' ',
            };
        }
        i += len;
    }
    let first_line = element.start_position().row + 1;
    let breaks: Vec<usize> = (text.iter().enumerate())
        .filter(|(_, b)| **b == b'\n')
        .map(|(at, _)| at)
        .collect();
    let refs = Scan::new(&text).refs();
    facts.sql_uses.extend(refs.into_iter().map(|r| SqlUse {
        site: CallSite {
            callee_name: r.name,
            receiver: None,
            args: Vec::new(),
            enclosing_symbol: id,
            enclosing_type: None,
            line: first_line + breaks.partition_point(|&b| b < r.start),
            byte_offset: element.start_byte() + r.start,
            type_args: Vec::new(),
            ref_args: 0,
        },
        schema: r.schema,
        form: SqlForm::Statement,
        routine: r.routine,
    }));
}

/// Every string or concatenation in `root`, in pre-order through named children; a
/// concatenation's other operands are visited next. One cursor and an explicit stack: a cursor
/// per node was most of this walk over every node of every file.
fn visit(lang: LangId, root: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    let mut cursor = root.walk();
    let mut stack = vec![root];
    while let Some(n) = stack.pop() {
        let kind = n.kind();
        if is_concat_kind(n, kind, src) || is_string(lang, kind) {
            let mut joined = Joined {
                text: Vec::new(),
                pieces: Vec::new(),
            };
            let mut others = Vec::new();
            flatten(lang, n, src, &mut joined, &mut others);
            emit(&joined, src, facts);
            stack.extend(others.into_iter().rev());
            continue;
        }
        let at = stack.len();
        stack.extend(n.named_children(&mut cursor));
        if let Some(added) = stack.get_mut(at..) {
            added.reverse();
        }
    }
}

/// Adds the calls of SQL strings found anywhere in `root`.
// shortcut: no interpolation (`$name`) or escape handling beyond blanking, strings split across
// statements are not joined, and only the shapes of `looks_like_sql` and `VERBS` are recognized;
// extend them when real code needs more.
pub(crate) fn add_embedded_sql(lang: LangId, root: Node<'_>, src: &[u8], facts: &mut FileFacts) {
    if supported(lang) {
        visit(lang, root, src, facts);
    }
}
