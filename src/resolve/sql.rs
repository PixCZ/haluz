//! Uses of SQL tables, views and routines in host-language strings (`FileFacts::sql_uses`).

use super::*;
use crate::ir::SqlForm;
use crate::lang::sql_scan::Scan;

/// The uses in strings that are plainly SQL.
pub(super) fn sql_statements(facts: &FileFacts) -> impl Iterator<Item = &CallSite> {
    (facts.sql_uses.iter())
        .filter(|u| u.form == SqlForm::Statement)
        .map(|u| &u.site)
}

impl QuerySession {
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
        let mut objects: Option<Vec<(Option<&str>, bool)>> = None;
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
                    .filter(|(of, routine)| fits(*of) && (*routine || !u.routine))
                    .collect();
                let asked = |of: Option<&str>| match (owner, of) {
                    (Some(o), Some(of)) => o.eq_ignore_ascii_case(of),
                    // `Customer.orders` asks for a member of a class, not for `orders`.
                    (Some(o), None) => {
                        written.map_or_else(|| default(o), |w| w.eq_ignore_ascii_case(o))
                    }
                    (None, _) => true,
                };
                let confidence = if hits.iter().any(|(of, _)| asked(*of)) {
                    let sure = hits.iter().all(|(of, _)| asked(*of));
                    if sure && u.form != SqlForm::Weak {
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
                rows.push(MatchedCall {
                    path: path.clone(),
                    line: u.site.line,
                    enclosing: enclosing_label(facts, &u.site),
                    confidence,
                    reason: match (owner, written) {
                        (Some(_), Some(w)) => format!("{w} (schema)"),
                        _ => "ref".to_string(),
                    },
                    snippet: self.call_snippet(path, u.site.byte_offset, u.site.line),
                    sort_rank: 3,
                    arity: None,
                });
            }
        }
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
            // A table that references the owner is no part of it.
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

    /// What loaded SQL creates by `name`: the schema of each, and whether it is a routine.
    fn sql_objects(&self, name: &str) -> Vec<(Option<&str>, bool)> {
        let sql = || self.files.values().filter(|f| f.lang == LangId::Sql);
        let tables = (sql().flat_map(|f| &f.types))
            .filter(|t| t.name.eq_ignore_ascii_case(name))
            .map(|t| (t.schema.as_deref(), false));
        let routines = (sql().flat_map(|f| &f.symbols))
            .filter(|s| s.kind == SymbolKind::Function && s.name.eq_ignore_ascii_case(name))
            .map(|s| (s.owner_type.as_deref(), true));
        tables.chain(routines).collect()
    }
}
