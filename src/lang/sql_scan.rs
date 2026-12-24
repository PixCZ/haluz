//! A token scan of SQL beside the grammar, which loses the rest of a statement at constructs it
//! does not know (`DATETIME2 (7)`, a parameter `@Type`, a body without BEGIN): the extent and
//! columns of what a script creates, and the tables and routines it names.

use std::collections::{HashMap, HashSet};

use crate::ir::{
    CallSite, FieldDef, FileFacts, ParamDef, ReceiverExpr, Span, SymbolDef, SymbolKind, TypeDef,
    TypeKind, TypeRef,
};
use crate::lang::compact_text;
use crate::lang::sql::{
    is_builtin_sql_fn, is_go_line, skip_sql_ws_and_comments, sql_ident_end, unquote_ident,
};

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Word,
    /// `[x]`, `"x"`, `` `x` ``.
    Quoted,
    /// `@x`.
    Var,
    Str,
    /// The `$$` or `$tag$` around a PostgreSQL body; the body's own tokens lie between two.
    Dollar,
    /// T-SQL's batch separator, with the rest of its line.
    Go,
    Punct,
}

struct Tok {
    kind: Kind,
    start: usize,
    end: usize,
}

/// A table, view, type or routine named by a statement.
pub(super) struct SqlRef {
    /// The schema as written; `?` where the host language computes it.
    pub(super) schema: Option<String>,
    pub(super) name: String,
    pub(super) start: usize,
    pub(super) routine: bool,
    /// The token after the name.
    next: usize,
}

#[derive(Clone, Copy, PartialEq)]
enum DefKind {
    Table,
    TableType,
    Routine,
    View,
}

struct Def {
    kind: DefKind,
    schema: Option<String>,
    name: String,
    /// The tokens from CREATE to the last one, and the one after the name.
    first: usize,
    last: usize,
    next: usize,
}

/// Words that end a name's place: never a table, routine or alias where one is looked for.
const RESERVED: &[&str] = &[
    "ADD",
    "AFTER",
    "ALTER",
    "AND",
    "AS",
    "BEFORE",
    "BEGIN",
    "BY",
    "CASCADE",
    "CASE",
    "COMMIT",
    "CREATE",
    "CROSS",
    "DECLARE",
    "DEFAULT",
    "DELETE",
    "DROP",
    "ELSE",
    "END",
    "EXCEPT",
    "EXEC",
    "EXECUTE",
    "EXISTS",
    "FETCH",
    "FOR",
    "FROM",
    "FULL",
    "FUNCTION",
    "GROUP",
    "HAVING",
    "IF",
    "IN",
    "INNER",
    "INSERT",
    "INTERSECT",
    "INTO",
    "IS",
    "JOIN",
    "LATERAL",
    "LEFT",
    "LIMIT",
    "MERGE",
    "NATURAL",
    "NOT",
    "NULL",
    "OFFSET",
    "ON",
    "OPTION",
    "OR",
    "ORDER",
    "OUTER",
    "OUTPUT",
    "PROC",
    "PROCEDURE",
    "RETURN",
    "RETURNING",
    "RIGHT",
    "SELECT",
    "SET",
    "TABLE",
    "THEN",
    "TOP",
    "TRUNCATE",
    "UNION",
    "UPDATE",
    "USING",
    "VALUES",
    "WHEN",
    "WHERE",
    "WHILE",
    "WINDOW",
    "WITH",
];

/// What starts a table item that is no column.
const TABLE_CONSTRAINT: &[&str] = &[
    "CHECK",
    "CONSTRAINT",
    "EXCLUDE",
    "FOREIGN",
    "FULLTEXT",
    "INDEX",
    "KEY",
    "LIKE",
    "PERIOD",
    "PRIMARY",
    "SPATIAL",
    "UNIQUE",
];

/// What follows a column's or parameter's type.
const AFTER_TYPE: &[&str] = &[
    "AS",
    "AUTO_INCREMENT",
    "CHECK",
    "COLLATE",
    "COMMENT",
    "CONSTRAINT",
    "DEFAULT",
    "GENERATED",
    "IDENTITY",
    "MASKED",
    "NOT",
    "NULL",
    "OUT",
    "OUTPUT",
    "PRIMARY",
    "READONLY",
    "REFERENCES",
    "ROWGUIDCOL",
    "SPARSE",
    "UNIQUE",
];

pub(crate) struct Scan<'a> {
    src: &'a [u8],
    toks: Vec<Tok>,
}

impl<'a> Scan<'a> {
    pub(crate) fn new(src: &'a [u8]) -> Self {
        let mut toks = Vec::new();
        let mut pos = 0;
        // Where the line ends on which a quote is known to stay open: not searched again.
        let mut open = [0usize; 3];
        let mysql = src.contains(&b'`') && !src.contains(&b'[');
        loop {
            pos = skip_sql_ws_and_comments(src, pos, src.len());
            let Some(&b) = src.get(pos) else {
                break;
            };
            let word = |c: &u8| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'@' | b'#' | b'$');
            let run = |from: usize| src[from..].iter().take_while(|c| word(c)).count();
            let (kind, end) = match b {
                b'\'' => {
                    // MySQL and PostgreSQL's `E'it\'s'` escape a quote with a backslash.
                    let e = src[..pos].ends_with(b"E") || src[..pos].ends_with(b"e");
                    let prefix = e && !(pos > 1 && word(&src[pos - 2]));
                    (Kind::Str, string_end(src, pos, mysql || prefix))
                }
                b'[' | b'"' | b'`' => {
                    let line = &mut open[usize::from(b == b'"') + 2 * usize::from(b == b'`')];
                    match (pos >= *line).then(|| sql_ident_end(src, pos)).flatten() {
                        Some(end) => (Kind::Quoted, end),
                        None => {
                            if pos >= *line {
                                let rest = src[pos..].iter().position(|c| *c == b'\n');
                                *line = rest.map_or(src.len(), |r| pos + r);
                            }
                            (Kind::Punct, pos + 1)
                        }
                    }
                }
                b'@' => (Kind::Var, pos + 1 + run(pos + 1)),
                b'0'..=b'9' => (Kind::Punct, pos + run(pos)),
                b'$' => {
                    let tag = (src[pos + 1..].iter())
                        .take_while(|c| c.is_ascii_alphanumeric() || **c == b'_')
                        .count();
                    match src.get(pos + 1 + tag) {
                        Some(b'$') => (Kind::Dollar, pos + tag + 2),
                        _ => (Kind::Punct, pos + 1),
                    }
                }
                _ => match sql_ident_end(src, pos) {
                    Some(end) if src[pos..end].eq_ignore_ascii_case(b"GO") => {
                        match go_line_end(src, pos) {
                            Some(eol) => (Kind::Go, eol),
                            None => (Kind::Word, end),
                        }
                    }
                    Some(end) => (Kind::Word, end),
                    None => (Kind::Punct, pos + 1),
                },
            };
            toks.push(Tok {
                kind,
                start: pos,
                end,
            });
            pos = end;
        }
        Self { src, toks }
    }

    fn kind(&self, i: usize) -> Option<Kind> {
        self.toks.get(i).map(|t| t.kind)
    }

    fn text(&self, i: usize) -> &'a [u8] {
        (self.toks.get(i)).map_or(b"", |t| &self.src[t.start..t.end])
    }

    fn is(&self, i: usize, words: &[&str]) -> bool {
        self.kind(i) == Some(Kind::Word)
            && (words.iter()).any(|w| self.text(i).eq_ignore_ascii_case(w.as_bytes()))
    }

    fn before(&self, i: usize, words: &[&str]) -> bool {
        i > 0 && self.is(i - 1, words)
    }

    fn punct(&self, i: usize, b: u8) -> bool {
        self.kind(i) == Some(Kind::Punct) && self.text(i) == [b]
    }

    /// The object named at token `i`: `x`, `[s].[x]`, `db..x`; `#x` is `x`, as the grammar and a
    /// query have it.
    fn name(&self, i: usize) -> Option<SqlRef> {
        let mut parts: Vec<Option<String>> = Vec::new();
        let mut at = i;
        loop {
            match self.kind(at)? {
                Kind::Word if at > i || !self.is(at, RESERVED) || self.punct(at + 1, b'.') => {}
                Kind::Quoted => {}
                // A schema the host language computes, or the one left out in `db..x`.
                Kind::Punct if self.punct(at, b'?') && self.punct(at + 1, b'.') => {}
                Kind::Punct if at > i && self.punct(at, b'.') => {
                    parts.push(None);
                    at += 1;
                    continue;
                }
                _ => return None,
            }
            let text = unquote_ident(&String::from_utf8_lossy(self.text(at)));
            parts.push(Some(text).filter(|t| !t.is_empty()));
            at += 1;
            if !self.punct(at, b'.') {
                break;
            }
            at += 1;
        }
        let name = parts.pop()?.filter(|n| n != "?")?;
        let name = name.trim_start_matches('#');
        if name.is_empty() {
            return None;
        }
        let hashes = self.text(i).iter().take_while(|b| **b == b'#').count();
        Some(SqlRef {
            schema: parts.pop().flatten(),
            name: name.to_string(),
            start: self.toks.get(i)?.start + hashes,
            routine: false,
            next: at,
        })
    }

    /// Whether token `i` is a temp table's name: `#x`, `[#x]`.
    fn is_temp(&self, i: usize) -> bool {
        let text = self.text(i);
        text.strip_prefix(b"[").unwrap_or(text).starts_with(b"#")
    }

    /// The whole text as one object name, and whether it is written with quotes (`[x]`).
    pub(super) fn only_name(&self) -> Option<(SqlRef, bool)> {
        let name = self.name(0).filter(|n| n.next == self.toks.len())?;
        let quoted = self.kind(name.next - 1) == Some(Kind::Quoted);
        Some((name, quoted))
    }

    /// Whether the whole text is `CALL x(..)`.
    pub(super) fn is_call(&self) -> bool {
        let close = (self.name(1)).and_then(|n| self.close(n.next));
        self.text(0) == b"CALL"
            && close
                .is_some_and(|c| c + 1 + usize::from(self.punct(c + 1, b';')) == self.toks.len())
    }

    /// The first word and whether it is in capitals, unless prose writes it (`Delete`).
    pub(super) fn verb(&self) -> Option<(String, bool)> {
        let i = (0..self.toks.len()).find(|&i| self.kind(i) != Some(Kind::Punct))?;
        let w = std::str::from_utf8(self.text(i)).ok()?;
        let upper = !w.contains(|c: char| c.is_ascii_lowercase());
        let even = upper || !w.contains(|c: char| c.is_ascii_uppercase());
        (self.kind(i) == Some(Kind::Word) && even).then(|| (w.to_ascii_uppercase(), upper))
    }

    /// Whether what follows a name in a host string is SQL, not the rest of a sentence.
    pub(super) fn ends_as_sql(&self, r: &SqlRef) -> bool {
        let ends = |i: usize| match self.kind(i) {
            None | Some(Kind::Var | Kind::Str | Kind::Dollar | Kind::Go) => true,
            Some(Kind::Word) => self.is(i, RESERVED),
            Some(Kind::Quoted) => false,
            Some(Kind::Punct) => !matches!(self.text(i), b"." | b":" | b"!" | b"-"),
        };
        let alias = r.next + usize::from(self.is(r.next, &["AS"]));
        ends(r.next)
            || !r.routine
                && matches!(self.kind(alias), Some(Kind::Word | Kind::Quoted))
                && ends(alias + 1)
    }

    /// Token `i` past the words of `skip`.
    fn past(&self, mut i: usize, skip: &[&str]) -> usize {
        while self.is(i, skip) {
            i += 1;
        }
        i
    }

    /// Past a parenthesis opened at token `i`, if one is.
    fn past_parens(&self, i: usize) -> usize {
        self.close(i).map_or(i, |c| c + 1)
    }

    /// The token closing the parenthesis at token `i`.
    fn close(&self, i: usize) -> Option<usize> {
        let mut depth = 0usize;
        for j in i..self.toks.len() {
            if self.punct(j, b'(') {
                depth += 1;
            } else if self.punct(j, b')') {
                depth = depth.checked_sub(1)?;
            }
            if depth == 0 {
                return (j > i).then_some(j);
            }
        }
        None
    }

    /// Every table, view, type and routine named where a statement uses one.
    pub(super) fn refs(&self) -> Vec<SqlRef> {
        let mut out: Vec<SqlRef> = Vec::new();
        // The statement whose clauses each open parenthesis holds: `EXTRACT(year FROM x)` has none.
        let mut verbs: Vec<Option<usize>> = vec![None];
        for i in 0..self.toks.len() {
            let routine;
            let at = match self.toks[i].kind {
                Kind::Punct => {
                    if self.punct(i, b'(') {
                        verbs.push(None);
                    } else if self.punct(i, b')') && verbs.len() > 1 {
                        verbs.pop();
                    } else if self.punct(i, b';')
                        && let Some(v) = verbs.last_mut()
                    {
                        *v = None;
                    }
                    continue;
                }
                Kind::Var => {
                    // `@Ids dbo.IdList READONLY`, `DECLARE @x AS dbo.IdList`: a type.
                    let n = self.name(self.past(i + 1, &["AS"]));
                    out.extend(n.filter(|n| {
                        n.schema.is_some() && !self.punct(n.next, b'(')
                            || self.is(n.next, &["READONLY"])
                    }));
                    continue;
                }
                Kind::Word if self.punct(i + 1, b'.') || i > 0 && self.punct(i - 1, b'.') => {
                    out.extend(self.invocation(i));
                    continue;
                }
                Kind::Word => {
                    if self.is(i, &["SELECT", "DELETE", "UPDATE", "MERGE"])
                        && let Some(v) = verbs.last_mut()
                    {
                        *v = Some(i);
                    }
                    let verb = verbs.last().copied().flatten();
                    routine = self.is(i, &["EXEC", "EXECUTE", "CALL", "PERFORM"])
                        || self.before(i, &["EXECUTE"]);
                    self.target(i, verb)
                }
                Kind::Quoted => {
                    out.extend(self.invocation(i));
                    continue;
                }
                _ => continue,
            };
            let named = at.and_then(|at| self.name(at));
            match named {
                Some(n) => out.push(SqlRef { routine, ..n }),
                None => out.extend(self.invocation(i)),
            }
        }
        out.sort_by_key(|r| r.start);
        out.dedup_by_key(|r| r.start);
        out
    }

    /// The tables the foreign keys reference, each once.
    pub(crate) fn foreign_keys(&self) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        for i in (0..self.toks.len()).filter(|&i| self.is(i, &["REFERENCES"])) {
            out.extend((self.name(i + 1).map(|r| r.name)).filter(|n| !out.contains(n)));
        }
        out
    }

    /// `dbo.fn(..)` at token `i`, and `fn(..)` where only a call can stand.
    fn invocation(&self, i: usize) -> Option<SqlRef> {
        const NAMED: &[&str] = &[
            "EXISTS",
            "FUNCTION",
            "PROC",
            "PROCEDURE",
            "TABLE",
            "TYPE",
            "VIEW",
        ];
        if i > 0 && self.punct(i - 1, b'.') || self.before(i, NAMED) {
            return None;
        }
        let assigned = i > 1 && self.punct(i - 1, b'=') && self.punct(i - 2, b':');
        let n = self.name(i)?;
        (self.punct(n.next, b'(')
            && (n.schema.is_some()
                || (assigned || self.before(i, &["SELECT"])) && !is_builtin_sql_fn(&n.name)))
        .then_some(SqlRef { routine: true, ..n })
    }

    /// The token where the keyword at `i` puts an object's name; `verb` starts its statement.
    fn target(&self, i: usize, verb: Option<usize>) -> Option<usize> {
        const DROPPED: &[&str] = &["FUNCTION", "PROC", "PROCEDURE", "TABLE", "TRIGGER", "VIEW"];
        let word = self.text(i).to_ascii_uppercase();
        let next = i + 1;
        match word.as_slice() {
            b"FROM" => (verb.is_some()
                && !self.before(i, &["NEXT", "PRIOR", "FIRST", "LAST", "DISTINCT"]))
            .then(|| self.past(next, &["ONLY", "LATERAL"])),
            b"JOIN" | b"APPLY" => Some(self.past(next, &["LATERAL"])),
            b"USING" => verb
                .filter(|&v| self.is(v, &["MERGE", "DELETE"]))
                .map(|_| next),
            b"INTO" => {
                let n = self.name(next)?;
                let named = n.schema.is_some() || self.is_temp(n.next - 1);
                // `INSERT TOP (5) INTO t`, not PL/pgSQL's `SELECT .. INTO v`.
                let inserts =
                    (i.saturating_sub(5)..i).any(|j| self.is(j, &["INSERT", "MERGE", "REPLACE"]));
                (inserts || named).then_some(next)
            }
            b"INSERT" => {
                let n = self.name(next)?;
                let body = ["SELECT", "VALUES", "EXEC", "EXECUTE", "DEFAULT", "WITH"];
                (self.punct(n.next, b'(') || self.is(n.next, &body)).then_some(next)
            }
            b"UPDATE" => {
                let at = match self.is(next, &["TOP"]) {
                    true => self.past_parens(next + 1),
                    false => self.past(next, &["ONLY"]),
                };
                let n = self.name(at)?;
                let mut set = self.past(n.next, &["WITH", "AS"]);
                set = self.past_parens(set);
                (self.is(set, &["SET"]) || self.is(set + 1, &["SET"])).then_some(at)
            }
            b"DELETE" => (self.name(next)?.schema).map(|_| next),
            b"MERGE" | b"REFERENCES" | b"CALL" | b"PERFORM" => Some(next),
            b"EXEC" | b"EXECUTE" => match self.kind(next) {
                Some(Kind::Var) if self.punct(i + 2, b'=') => Some(i + 3),
                _ => Some(next),
            },
            // `CREATE INDEX i ON t`, `CREATE TRIGGER t ON dbo.Orders`.
            b"ON" => {
                let from = i.saturating_sub(8);
                let head = (from..i)
                    .rev()
                    .find(|&j| self.is(j, &["INDEX", "TRIGGER"]))?;
                let at = self.past(head + 1, &["CONCURRENTLY", "IF", "NOT", "EXISTS"]);
                (at == i || self.name(at)?.next == i).then_some(next)
            }
            _ if self.is(i, DROPPED) => {
                let altered = self.before(i, &["ALTER"]) && word == b"TABLE";
                let dropped = self.before(i, &["DROP", "TRUNCATE", "EXECUTE"]);
                let stored = self.before(i, &["MATERIALIZED"]) && !self.before(i - 1, &["CREATE"]);
                (altered || dropped || stored)
                    .then(|| self.past(next, &["IF", "EXISTS", "ONLY", "CONCURRENTLY"]))
            }
            _ => None,
        }
    }

    /// What `CREATE ..` at token `i` starts to define: its kind, its name, and whether it is
    /// written `OR REPLACE`, which T-SQL has not.
    fn header(&self, i: usize) -> Option<(DefKind, SqlRef, bool)> {
        let altered = self.is(i, &["ALTER"]);
        // `CREATE OR ALTER` starts at its `CREATE`.
        if !altered && !self.is(i, &["CREATE"]) || altered && self.before(i, &["OR"]) {
            return None;
        }
        let replace = self.is(i + 2, &["REPLACE"]);
        let mut at = i + 1;
        if self.is(at, &["OR"]) {
            at += 2;
        }
        let at = self.past(at, &["GLOBAL", "LOCAL", "TEMP", "TEMPORARY", "UNLOGGED"]);
        let kind = if self.is(at, &["PROC", "PROCEDURE", "FUNCTION", "TRIGGER"]) {
            DefKind::Routine
        } else if altered {
            return None;
        } else if self.is(at, &["VIEW"]) {
            DefKind::View
        } else if self.is(at, &["TABLE"]) {
            DefKind::Table
        } else if self.is(at, &["TYPE"]) {
            DefKind::TableType
        } else {
            return None;
        };
        let name = self.name(self.past(at + 1, &["IF", "NOT", "EXISTS"]))?;
        Some((kind, name, replace))
    }

    /// The last token of a routine whose `$$` body opens after token `i`: clauses may follow it.
    fn dollar_body(&self, i: usize) -> Option<usize> {
        let n = self.toks.len();
        let stop = |j: &usize| self.punct(*j, b';') || self.kind(*j) == Some(Kind::Go);
        let open = (i..n).find(|j| stop(j) || self.kind(*j) == Some(Kind::Dollar))?;
        let tag = self.text(open);
        let close = (open + 1..n)
            .find(|&j| self.kind(j) == Some(Kind::Dollar) && self.text(j) == tag)
            .filter(|_| !stop(&open))?;
        Some((close..n).find(stop).unwrap_or(n) - 1)
    }

    /// The tables, PostgreSQL's `$$` routines, and T-SQL's routines and views: those reach to
    /// the end of their batch. Others end where the grammar says.
    fn defs(&self) -> Vec<Def> {
        let all = 0..self.toks.len();
        let batches = all.clone().any(|i| self.kind(i) == Some(Kind::Go));
        let mysql = all.clone().any(|i| self.is(i, &["DELIMITER"]));
        let starts: Vec<_> = all.filter_map(|i| self.header(i).map(|h| (i, h))).collect();
        let mut out = Vec::new();
        for (k, (i, (kind, n, replace))) in starts.iter().enumerate() {
            let last = match kind {
                DefKind::Table => self.close(n.next),
                DefKind::TableType => {
                    let at = self.past(n.next, &["AS"]);
                    (self.is(at, &["TABLE"]).then(|| self.close(at + 1))).flatten()
                }
                DefKind::Routine if let Some(end) = self.dollar_body(n.next) => Some(end),
                DefKind::Routine | DefKind::View => {
                    let other = (starts[k + 1..].iter())
                        .find(|(_, (k, ..))| matches!(k, DefKind::Routine | DefKind::View))
                        .map_or(self.toks.len(), |(j, _)| *j);
                    let view = *kind == DefKind::View;
                    let end = (n.next..other)
                        .find(|&j| self.kind(j) == Some(Kind::Go) || view && self.punct(j, b';'))
                        .unwrap_or(other);
                    let params = n.next + usize::from(self.punct(n.next, b'('));
                    let tsql = batches
                        || self.kind(params) == Some(Kind::Var)
                        || self.text(n.next - 1).starts_with(b"[");
                    // SQLite's trigger goes to its `BEGIN` without one.
                    let body = (n.next..end)
                        .take_while(|&j| !self.is(j, &["BEGIN"]))
                        .any(|j| {
                            self.is(j, &["AS"])
                                && !matches!(
                                    self.kind(j + 1),
                                    Some(Kind::Str | Kind::Dollar) | None
                                )
                        });
                    (tsql && body && !mysql && !replace).then_some(end - 1)
                }
            };
            out.extend(last.map(|last| Def {
                kind: *kind,
                schema: n.schema.clone(),
                name: n.name.clone(),
                first: *i,
                last,
                next: n.next,
            }));
        }
        out
    }

    /// The items of a list between tokens `from` and `to`, split at its commas.
    fn items(&self, from: usize, to: usize) -> Vec<(usize, usize)> {
        let (mut out, mut start, mut depth) = (Vec::new(), from, 0usize);
        for i in from..to {
            if self.punct(i, b'(') {
                depth += 1;
            } else if self.punct(i, b')') {
                depth = depth.saturating_sub(1);
            } else if depth == 0 && self.punct(i, b',') {
                out.push((start, i));
                start = i + 1;
            }
        }
        out.push((start, to));
        out.retain(|(a, b)| a < b);
        out
    }

    /// The type written from token `from`, before the item's end at `to`.
    fn type_at(&self, from: usize, to: usize) -> Option<TypeRef> {
        let end = (from..to)
            .find(|&j| self.is(j, AFTER_TYPE) || self.punct(j, b'='))
            .unwrap_or(to);
        (end > from).then(|| TypeRef::from_raw(&self.slice(from, end - 1)))
    }

    /// The source from token `first` to token `last`.
    fn slice(&self, first: usize, last: usize) -> String {
        let (Some(a), Some(b)) = (self.toks.get(first), self.toks.get(last)) else {
            return String::new();
        };
        String::from_utf8_lossy(&self.src[a.start..b.end]).into_owned()
    }

    fn columns(&self, d: &Def, lines: &Lines) -> Vec<FieldDef> {
        let open = (d.next..d.last).find(|&j| self.punct(j, b'('));
        let items = open.map(|o| self.items(o + 1, d.last)).unwrap_or_default();
        (items.into_iter())
            .filter(|&(a, _)| matches!(self.kind(a), Some(Kind::Word | Kind::Quoted)))
            .filter(|&(a, _)| !self.is(a, TABLE_CONSTRAINT))
            .map(|(a, b)| FieldDef {
                init: None,
                name: unquote_ident(&self.slice(a, a)),
                type_ref: self.type_at(a + 1, b),
                span: lines.span(self.toks[a].start, self.toks[b - 1].end),
            })
            .collect()
    }

    fn params(&self, d: &Def) -> Vec<ParamDef> {
        let (from, to) = match self.close(d.next) {
            Some(c) => (d.next + 1, c),
            // `@K AS INT`: that AS is the parameter's.
            None => {
                let body = |j: &usize| {
                    self.is(*j, &["AS", "WITH"]) && self.kind(*j - 1) != Some(Kind::Var)
                };
                (d.next, (d.next..d.last).find(body).unwrap_or(d.next))
            }
        };
        (self.items(from, to).into_iter())
            .filter(|&(a, _)| self.kind(a) == Some(Kind::Var))
            .map(|(a, b)| ParamDef {
                mode: "",
                name: self.slice(a, a),
                type_ref: self.type_at(self.past(a + 1, &["AS"]), b),
                is_variadic: false,
                is_optional: false,
            })
            .collect()
    }

    /// Adds to `facts` what the grammar lost of this source.
    pub(super) fn complete(&self, facts: &mut FileFacts) {
        // The grammar keeps the `#` of `[#Tmp]`, not of `#Tmp`.
        let key = |name: &str| name.trim_start_matches('#').to_ascii_lowercase();
        let lines = Lines::new(self.src);
        let mut types: HashMap<String, Vec<usize>> = HashMap::new();
        for (i, t) in facts.types.iter().enumerate() {
            types.entry(key(&t.name)).or_default().push(i);
        }
        let mut routines: HashMap<String, Vec<usize>> = HashMap::new();
        for (i, s) in facts.symbols.iter().enumerate() {
            if s.kind == SymbolKind::Function {
                routines.entry(key(&s.name)).or_default().push(i);
            }
        }
        let mut bodies = Vec::new();
        let mut twins: Vec<(usize, usize)> = Vec::new();
        for d in self.defs() {
            let (start, end) = (self.toks[d.first].start, self.toks[d.last].end);
            let span = lines.span(start, end);
            let own = |s: &Span| start <= s.start_byte && s.start_byte < end;
            if d.kind == DefKind::Routine {
                let named = routines.entry(key(&d.name)).or_default();
                let found = (named.iter().copied()).find(|&i| own(&facts.symbols[i].span));
                let at = found.unwrap_or(facts.symbols.len());
                if found.is_none() {
                    named.push(at);
                    let head = &self.src[start..end];
                    facts.symbols.push(SymbolDef {
                        name: d.name.clone(),
                        owner_type: d.schema.clone(),
                        trait_name: None,
                        kind: SymbolKind::Function,
                        params: Vec::new(),
                        return_type: None,
                        signature: compact_text(&String::from_utf8_lossy(head)),
                        span,
                        locals: Vec::new(),
                        decl: Default::default(),
                    });
                }
                // The grammar may read one routine as two, the second cut short.
                named.retain(|&i| {
                    let twin = i > at && own(&facts.symbols[i].span);
                    if twin {
                        twins.push((i, at));
                    }
                    !twin
                });
                let sym = &mut facts.symbols[at];
                sym.name.clone_from(&d.name);
                if sym.span.end_byte < end {
                    sym.span = span;
                }
                let params = self.params(&d);
                if sym.params.len() < params.len() {
                    sym.params = params;
                }
                bodies.push((at, start, end));
                continue;
            }
            let fields = match d.kind {
                DefKind::View => Vec::new(),
                _ => self.columns(&d, &lines),
            };
            let named = types.entry(key(&d.name)).or_default();
            let found = (named.iter().copied()).find(|&i| own(&facts.types[i].span));
            let at = found.unwrap_or_else(|| {
                facts.types.push(TypeDef {
                    name: d.name.clone(),
                    kind: match d.kind {
                        DefKind::View => TypeKind::Interface,
                        DefKind::TableType => TypeKind::TypeAlias,
                        _ => TypeKind::Struct,
                    },
                    supertypes: Vec::new(),
                    fields: Vec::new(),
                    span,
                    schema: d.schema.clone(),
                });
                named.push(facts.types.len() - 1);
                facts.types.len() - 1
            });
            let t = &mut facts.types[at];
            t.name.clone_from(&d.name);
            if t.span.end_byte < end {
                t.span = span;
            }
            if t.fields.len() < fields.len() {
                t.fields = fields;
            }
        }
        let bodies = Holders::new(bodies.into_iter());
        for c in facts
            .calls
            .iter_mut()
            .filter(|c| c.enclosing_symbol.is_none())
        {
            c.enclosing_symbol = bodies.first(c.byte_offset);
        }
        merge_symbols(facts, &twins);
        for c in &mut facts.calls {
            if c.callee_name.starts_with('#') {
                c.callee_name = c.callee_name.trim_start_matches('#').to_string();
            }
        }
        let known: HashSet<usize> = facts.calls.iter().map(|c| c.byte_offset).collect();
        let owners = Owners::new(facts);
        for r in (self.refs().into_iter()).filter(|r| !known.contains(&r.start)) {
            let receiver = r.schema.map(ReceiverExpr::Ident);
            let site = owners.site(facts, &lines, r.start, r.name, receiver);
            facts.calls.push(site);
        }
    }

    /// Whether token `i`, outside parentheses, starts a statement.
    fn starts(&self, i: usize) -> bool {
        const VERBS: &[&str] = &[
            "ALTER", "BEGIN", "CALL", "CREATE", "DECLARE", "DROP", "EXEC", "EXECUTE", "MERGE",
            "RETURN", "SELECT", "TRUNCATE", "WHILE", "WITH",
        ];
        let next = i + 1;
        if self.is(i, &["INSERT", "UPDATE", "DELETE"]) {
            // `WHEN MATCHED THEN UPDATE SET ..` goes on with its `MERGE`.
            return !self.before(i, &["THEN"])
                || self.is(next, &["INTO", "FROM", "TOP"])
                || self.name(next).is_some();
        }
        if self.is(i, &["IF"]) {
            // Not `CREATE TABLE IF NOT EXISTS t`.
            let at = self.past(next, &["NOT", "EXISTS"]);
            return !self.is(at - 1, &["EXISTS"]) || self.punct(at, b'(');
        }
        // `FROM t WITH (NOLOCK)` is a hint.
        self.is(i, VERBS) && !(self.is(i, &["WITH"]) && self.punct(next, b'('))
    }

    /// The uses of `column` of any of `tables`, one a line, each with whether it is certain:
    /// qualified by the table or its alias, or alone in a statement that names no other table.
    pub(crate) fn column_uses(
        &self,
        facts: &FileFacts,
        tables: &[&str],
        column: &str,
    ) -> Vec<(CallSite, bool)> {
        let lines = Lines::new(self.src);
        let owners = Owners::new(facts);
        let refs = self.refs();
        let n = self.toks.len();
        let text = |i: usize| {
            let name = unquote_ident(&String::from_utf8_lossy(self.text(i)));
            name.trim_start_matches('#').to_string()
        };
        // `WITH x AS (SELECT ..`: that `x` is no table.
        // shortcut: anywhere in the file; keep it to its statement if a table shares the name.
        let with: Vec<String> = (0..n)
            .filter(|&i| {
                self.is(i + 1, &["AS"])
                    && self.punct(i + 2, b'(')
                    && self.is(i + 3, &["SELECT", "WITH", "VALUES"])
            })
            .map(text)
            .collect();
        let local =
            |r: &SqlRef| r.schema.is_none() && with.iter().any(|w| w.eq_ignore_ascii_case(&r.name));
        let mut out: Vec<(CallSite, bool)> = Vec::new();
        let (mut from, mut depth) = (0, 0usize);
        for to in 1..=n {
            if self.punct(to - 1, b'(') {
                depth += 1;
            } else if self.punct(to - 1, b')') {
                depth = depth.saturating_sub(1);
            }
            let ends = self.punct(to - 1, b';') || self.kind(to) == Some(Kind::Go);
            if to < n && !ends && (depth > 0 || !self.starts(to)) {
                continue;
            }
            let first = std::mem::replace(&mut from, to);
            depth = 0;
            let (a, b) = (self.toks[first].start, self.toks[to - 1].end);
            let named =
                refs.partition_point(|r| r.start < a)..refs.partition_point(|r| r.start < b);
            let (of, others): (Vec<_>, Vec<_>) = (refs[named].iter())
                .filter(|r| !r.routine)
                .partition(|r| !local(r) && tables.iter().any(|t| t.eq_ignore_ascii_case(&r.name)));
            let made = matches!(self.header(first), Some((DefKind::Table, ..)));
            if of.is_empty() || made {
                continue;
            }
            let mut names: Vec<String> = of.iter().map(|r| r.name.clone()).collect();
            // A derived table, a table variable and a table function have columns too.
            let mut alone = !(first..to).any(|i| {
                self.is(i, &["FROM", "JOIN", "APPLY", "USING"])
                    && (self.punct(i + 1, b'(')
                        || self.kind(i + 1) == Some(Kind::Var)
                        || (self.name(i + 1)).is_some_and(|r| self.punct(r.next, b'(')))
            });
            for r in &of {
                let alias = self.name(self.past(r.next, &["AS"]));
                alone &= !self.punct(alias.as_ref().map_or(r.next, |a| a.next), b',');
                names.extend(alias.map(|a| a.name));
            }
            let ours = |name: &str| names.iter().any(|t| t.eq_ignore_ascii_case(name));
            alone &= others.iter().all(|r| ours(&r.name));
            for i in first..to {
                if !matches!(self.kind(i), Some(Kind::Word | Kind::Quoted))
                    || self.punct(i + 1, b'.')
                    || self.punct(i + 1, b'(')
                    || !text(i).eq_ignore_ascii_case(column)
                {
                    continue;
                }
                let sure = if i > 1 && self.punct(i - 1, b'.') {
                    if !ours(&text(i - 2)) {
                        continue;
                    }
                    true
                } else if self.before(i, &["AS"]) {
                    continue;
                } else {
                    // `COUNT(*) Status` and `x.Id Status` name a result.
                    let after = i > 0
                        && (self.punct(i - 1, b')')
                            || self.kind(i - 1) == Some(Kind::Quoted)
                            || self.kind(i - 1) == Some(Kind::Word) && !self.is(i - 1, RESERVED));
                    alone && !after
                };
                let start = self.toks[i].start;
                let line = lines.at(start);
                match out.last_mut().filter(|(s, _)| s.line == line) {
                    Some(last) => last.1 |= sure,
                    None => {
                        let column = column.to_string();
                        out.push((owners.site(facts, &lines, start, column, None), sure));
                    }
                }
            }
        }
        out
    }
}

/// Drops each first symbol of `twins`; its calls are the second's.
fn merge_symbols(facts: &mut FileFacts, twins: &[(usize, usize)]) {
    if twins.is_empty() {
        return;
    }
    let mut kept = vec![true; facts.symbols.len()];
    for (twin, _) in twins {
        kept[*twin] = false;
    }
    let mut to: Vec<usize> = Vec::with_capacity(kept.len());
    let mut next = 0;
    for k in &kept {
        to.push(next);
        next += usize::from(*k);
    }
    // Backwards: the symbol a twin went to may itself be a later routine's twin.
    for (twin, at) in twins.iter().rev() {
        to[*twin] = to[*at];
    }
    let mut keep = kept.iter();
    facts.symbols.retain(|_| keep.next() == Some(&true));
    for c in &mut facts.calls {
        c.enclosing_symbol = c.enclosing_symbol.map(|i| to[i]);
    }
}

/// Spans of indexed definitions, to find the first that holds a byte without reading them all.
struct Holders {
    /// Start, end and index, by start.
    spans: Vec<(usize, usize, usize)>,
    /// The furthest end of the spans up to each.
    reach: Vec<usize>,
}

impl Holders {
    fn new(of: impl Iterator<Item = (usize, usize, usize)>) -> Self {
        let mut spans: Vec<_> = of.map(|(i, start, end)| (start, end, i)).collect();
        spans.sort_unstable();
        let reach = (spans.iter())
            .scan(0, |far, s| {
                *far = s.1.max(*far);
                Some(*far)
            })
            .collect();
        Self { spans, reach }
    }

    fn first(&self, byte: usize) -> Option<usize> {
        let n = self.spans.partition_point(|s| s.0 <= byte);
        (0..n)
            .rev()
            .take_while(|&i| self.reach[i] > byte)
            .filter(|&i| self.spans[i].1 > byte)
            .map(|i| self.spans[i].2)
            .min()
    }
}

/// The routines and views of a file.
struct Owners {
    routines: Holders,
    views: Holders,
}

impl Owners {
    fn new(facts: &FileFacts) -> Self {
        let at = |i: usize, s: &Span| (i, s.start_byte, s.end_byte);
        let routines = (facts.symbols.iter().enumerate())
            .filter(|(_, s)| s.kind == SymbolKind::Function)
            .map(|(i, s)| at(i, &s.span));
        let views = (facts.types.iter().enumerate())
            .filter(|(_, t)| t.kind == TypeKind::Interface)
            .map(|(i, t)| at(i, &t.span));
        Self {
            routines: Holders::new(routines),
            views: Holders::new(views),
        }
    }

    /// The use at byte `at`, inside the routine or view that holds it.
    fn site(
        &self,
        facts: &FileFacts,
        lines: &Lines,
        at: usize,
        callee_name: String,
        receiver: Option<ReceiverExpr>,
    ) -> CallSite {
        CallSite {
            type_args: Vec::new(),
            ref_args: 0,
            callee_name,
            receiver,
            args: Vec::new(),
            enclosing_symbol: self.routines.first(at),
            enclosing_type: self.views.first(at).map(|i| facts.types[i].name.clone()),
            line: lines.at(at),
            byte_offset: at,
        }
    }
}

/// Where each line of a source starts.
struct Lines(Vec<usize>);

impl Lines {
    fn new(src: &[u8]) -> Self {
        let breaks = src.iter().enumerate().filter(|(_, b)| **b == b'\n');
        Self(
            std::iter::once(0)
                .chain(breaks.map(|(i, _)| i + 1))
                .collect(),
        )
    }

    fn at(&self, byte: usize) -> usize {
        self.0.partition_point(|&s| s <= byte)
    }

    fn span(&self, start: usize, end: usize) -> Span {
        Span {
            start_line: self.at(start),
            end_line: self.at(end.saturating_sub(1)),
            start_byte: start,
            end_byte: end,
        }
    }
}

/// Past the string opened at `pos`; `''` inside it is a quote.
fn string_end(src: &[u8], pos: usize, escapes: bool) -> usize {
    let mut i = pos + 1;
    while i < src.len() {
        if src[i] == b'\\' && escapes {
            i += 1;
        } else if src[i] == b'\'' {
            if src.get(i + 1) != Some(&b'\'') {
                return i + 1;
            }
            i += 1;
        }
        i += 1;
    }
    src.len()
}

/// The end of the line of the `GO` at `pos`, if that separates batches.
fn go_line_end(src: &[u8], pos: usize) -> Option<usize> {
    let blank = |b: &&u8| matches!(b, b' ' | b'\t' | b'\r');
    let before = src[..pos].iter().rev().find(|b| !blank(b));
    if before.is_some_and(|b| *b != b'\n') {
        return None;
    }
    let rest = &src[pos..];
    let end = pos + rest.iter().position(|b| *b == b'\n').unwrap_or(rest.len());
    is_go_line(&src[pos..end]).then_some(end)
}
