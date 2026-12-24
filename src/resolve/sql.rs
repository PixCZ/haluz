//! Uses of SQL tables, views and routines in host-language strings (`FileFacts::sql_uses`).

use super::*;
use crate::ir::SqlForm;
use crate::lang::sql_scan::Scan;

/// A table, view or routine that loaded SQL creates.
struct SqlObject<'a> {
    name: &'a str,
    schema: Option<&'a str>,
    routine: bool,
}

/// The uses in strings that are plainly SQL.
pub(super) fn sql_statements(facts: &FileFacts) -> impl Iterator<Item = &CallSite> {
    (facts.sql_uses.iter())
        .filter(|u| u.form == SqlForm::Statement)
        .map(|u| &u.site)
}

/// Whether `call`, in the SQL `src`, is the table a foreign key references.
pub(super) fn is_foreign_key(src: &str, call: &CallSite) -> bool {
    let before = src.as_bytes().get(..call.byte_offset).unwrap_or_default();
    (before.trim_ascii_end().last_chunk::<10>())
        .is_some_and(|w| w.eq_ignore_ascii_case(b"REFERENCES"))
}

/// The sort rank of a row that changes the object itself: after every use of it.
pub(super) const CHANGE_RANK: u8 = 5;

/// What the statement that names an object at `at` of `src` does to the object itself, where it
/// is no use of it: `DROP TABLE x`, `ALTER TABLE x`, `CREATE INDEX i ON x`.
pub(super) fn sql_change(src: &str, at: usize) -> Option<&'static str> {
    // A host string escapes the quotes of `"x"`; a temp table's name starts after its `#`.
    let before = src.get(..at)?.trim_end_matches(['#', '\\', '"']);
    let mut words = (before.split_ascii_whitespace().rev())
        .map(|w| w.rsplit(|c| !is_ident(c)).next().unwrap_or_default())
        .map(str::to_ascii_uppercase)
        .filter(|w| {
            let skip = [
                "CONCURRENTLY",
                "EXISTS",
                "IF",
                "MATERIALIZED",
                "NOT",
                "ONLY",
            ];
            !skip.contains(&w.as_str())
        });
    let what = words.next()?;
    if what == "TRUNCATE" {
        return Some("truncates");
    }
    let verb = words.next()?;
    match (what.as_str(), verb.as_str()) {
        ("FUNCTION" | "PROC" | "PROCEDURE" | "TABLE" | "TRIGGER" | "VIEW", verb) => match verb {
            "DROP" => Some("drops"),
            "ALTER" => Some("alters"),
            "TRUNCATE" => Some("truncates"),
            _ => None,
        },
        // PostgreSQL may leave the index unnamed.
        ("ON", "INDEX") => Some("alters"),
        ("ON", _) => match words.next()?.as_str() {
            "INDEX" => Some("alters"),
            // A trigger that is created there runs on the table's writes: a use.
            "TRIGGER" if words.next()? == "DROP" => Some("alters"),
            _ => None,
        },
        _ => None,
    }
}

/// Whether the name at `at` stands in the string of `OBJECT_ID('dbo.x')` or `sp_rename 'dbo.x'`,
/// which use nothing of the object.
pub(super) fn is_checked_or_renamed(src: &str, at: usize) -> bool {
    let before = src.get(..at).unwrap_or_default();
    let before = before.trim_end_matches(|c| is_ident(c) || ".[]".contains(c));
    before.strip_suffix('\'').is_some_and(|b| {
        let call = b.trim_end_matches(['N', 'n', '(', ' ']);
        let word = call.rsplit(|c| !is_ident(c)).next().unwrap_or_default();
        ["OBJECT_ID", "SP_RENAME"]
            .iter()
            .any(|w| word.eq_ignore_ascii_case(w))
    })
}

/// Whether a row's reason is one of [`sql_change`]'s.
pub(crate) fn is_sql_change(reason: &str) -> bool {
    matches!(reason, "drops" | "alters" | "truncates")
}

pub(super) fn is_sql_path(path: &Path) -> bool {
    for_path(path).is_some_and(|l| l.id() == LangId::Sql)
}

impl QuerySession {
    /// Whether `d` is an `ALTER TABLE` statement.
    pub(super) fn is_sql_alter(&self, d: &MatchedDef) -> bool {
        d.def.kind == SymbolKind::Variable && d.def.owner_type.is_none() && is_sql_path(&d.path)
    }

    /// The rows of `symbol` (of schema `owner`) named in the strings of `candidates`. A string
    /// that may be prose or a plain key counts only where loaded SQL defines the name.
    pub(super) fn sql_string_uses(
        &self,
        candidates: &[PathBuf],
        symbol: &str,
        owner: Option<&str>,
    ) -> Vec<MatchedCall> {
        let default = |s: &str| ["dbo", "public"].iter().any(|d| s.eq_ignore_ascii_case(d));
        let mut rows = Vec::new();
        let mut objects: Option<Vec<SqlObject>> = None;
        for path in candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            for u in &facts.sql_uses {
                if !u.site.callee_name.eq_ignore_ascii_case(symbol) {
                    continue;
                }
                let objects = objects.get_or_insert_with(|| self.sql_objects(symbol));
                let written = u.schema.as_deref().filter(|s| *s != "?");
                // `"dbo.Close"` names a `Close` created without a schema; `"menu.close"` may not.
                let fits = |of: Option<&str>| match (written, of) {
                    (Some(w), Some(of)) => w.eq_ignore_ascii_case(of),
                    (Some(w), None) => u.form == SqlForm::Statement || default(w),
                    (None, _) => true,
                };
                let hits: Vec<_> = (objects.iter())
                    .filter(|o| fits(o.schema) && (o.routine || !u.routine))
                    // `"apiKey"` is a key of the host's own, not the table `ApiKey`.
                    .filter(|o| u.form != SqlForm::Key || o.name == u.site.callee_name)
                    .collect();
                let asked = |of: Option<&str>| match (owner, of) {
                    (Some(o), Some(of)) => o.eq_ignore_ascii_case(of),
                    // `Customer.orders` asks for a member of a class, not for `orders`.
                    (Some(o), None) => {
                        written.map_or_else(|| default(o), |w| w.eq_ignore_ascii_case(o))
                    }
                    (None, _) => true,
                };
                let confidence = if hits.iter().any(|o| asked(o.schema)) {
                    let sure = hits.iter().all(|o| asked(o.schema));
                    if sure && matches!(u.form, SqlForm::Statement | SqlForm::Named) {
                        Confidence::Exact
                    } else {
                        Confidence::Probable
                    }
                } else if owner.is_some()
                    || u.form != SqlForm::Statement
                    || u.site.callee_name != symbol
                {
                    continue;
                // JPQL names the entity class.
                } else if (self.files.values()).any(|f| f.types.iter().any(|t| t.name == symbol)) {
                    Confidence::Exact
                } else {
                    Confidence::Unresolved
                };
                let src = self.sources.get(path).map_or("", String::as_str);
                let change = sql_change(src, u.site.byte_offset);
                rows.push(MatchedCall {
                    path: path.clone(),
                    line: u.site.line,
                    enclosing: enclosing_label(facts, &u.site),
                    confidence,
                    reason: match (change, owner, written) {
                        (Some(change), ..) => change.to_string(),
                        (_, Some(_), Some(w)) => format!("{w} (schema)"),
                        _ => "ref".to_string(),
                    },
                    snippet: self.call_snippet(path, u.site.byte_offset, u.site.line),
                    sort_rank: change.map_or(3, |_| CHANGE_RANK),
                    arity: None,
                });
            }
        }
        // Of a line's rows the first is kept.
        rows.sort_by_key(|r| r.sort_rank);
        rows
    }

    /// The uses in SQL of `column`, defined by `fields`. Where a class of the same name has it
    /// too, the question may be about that one.
    pub(super) fn sql_column_uses(
        &self,
        candidates: &[PathBuf],
        column: &str,
        owner: Option<&str>,
        fields: &[MatchedDef],
    ) -> Vec<MatchedCall> {
        let sql = |p: &PathBuf| self.files.get(p).filter(|f| f.lang == LangId::Sql);
        let tables: Vec<&str> = (fields.iter())
            .filter(|d| sql(&d.path).is_some())
            .filter_map(|d| d.def.owner_type.as_deref())
            // The table of the owner's subclass is another one.
            .filter(|t| owner.is_none_or(|o| t.eq_ignore_ascii_case(o)))
            .collect();
        let mut rows = Vec::new();
        if tables.is_empty() {
            return rows;
        }
        let shared = fields.iter().any(|d| sql(&d.path).is_none());
        for path in candidates {
            let (Some(facts), Some(src)) = (sql(path), self.sources.get(path)) else {
                continue;
            };
            for (site, sure) in Scan::new(src.as_bytes()).column_uses(facts, &tables, column) {
                rows.push(MatchedCall {
                    path: path.clone(),
                    line: site.line,
                    enclosing: enclosing_label(facts, &site),
                    confidence: match sure && !shared {
                        true => Confidence::Exact,
                        false => Confidence::Probable,
                    },
                    reason: "column".to_string(),
                    snippet: self.call_snippet(path, site.byte_offset, site.line),
                    sort_rank: 3,
                    arity: None,
                });
            }
        }
        rows
    }

    /// What loaded SQL creates by `name`, in any case.
    fn sql_objects(&self, name: &str) -> Vec<SqlObject<'_>> {
        let sql = || self.files.values().filter(|f| f.lang == LangId::Sql);
        let tables = (sql().flat_map(|f| &f.types))
            .filter(|t| t.name.eq_ignore_ascii_case(name))
            .map(|t| SqlObject {
                name: &t.name,
                schema: t.schema.as_deref(),
                routine: false,
            });
        let routines = (sql().flat_map(|f| &f.symbols))
            .filter(|s| s.kind == SymbolKind::Function && s.name.eq_ignore_ascii_case(name))
            .map(|s| SqlObject {
                name: &s.name,
                schema: s.owner_type.as_deref(),
                routine: true,
            });
        tables.chain(routines).collect()
    }
}
