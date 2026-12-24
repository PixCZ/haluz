use std::path::Path;

use tree_sitter::{Language, Parser};

use crate::ir::{FileFacts, LangId};
use crate::lang::LanguageLayer;
use crate::lang::sql_scan::Scan;

pub struct SqlLayer;

impl LanguageLayer for SqlLayer {
    fn id(&self) -> LangId {
        LangId::Sql
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["sql", "tsql", "psql", "ddl", "dml"]
    }

    fn extract_source(&self, path: &Path, source: &[u8]) -> FileFacts {
        Scan::new(source).facts(path)
    }
}

/// Whether the grammar reads all of a host-language string. It does not read prose ("Select a
/// template (or create one) from Project"), nor the T-SQL it lacks.
pub(super) fn parses(sql: &[u8]) -> bool {
    let mut parser = Parser::new();
    let lang: Language = tree_sitter_sequel_tsql::LANGUAGE.into();
    parser.set_language(&lang).is_ok()
        && (parser.parse(sql, None)).is_some_and(|tree| !tree.root_node().has_error())
}

/// T-SQL's batch separator: `GO`, `GO 5`, `GO -- done`. Not `GO;`, which its tools refuse.
pub(super) fn is_go_line(line: &[u8]) -> bool {
    let line = line.trim_ascii();
    let Some((word, rest)) = line.split_at_checked(2) else {
        return false;
    };
    let count = rest.trim_ascii_start();
    let digits = count.iter().take_while(|b| b.is_ascii_digit()).count();
    let tail = count[digits..].trim_ascii_start();
    word.eq_ignore_ascii_case(b"GO")
        && (digits == 0 || count.len() < rest.len())
        && (tail.is_empty()
            || tail.starts_with(b"--")
            || tail.starts_with(b"/*") && tail.ends_with(b"*/"))
}

pub(super) fn unquote_ident(raw: &str) -> String {
    let t = raw.trim();
    if t.len() >= 2
        && ((t.starts_with('[') && t.ends_with(']'))
            || (t.starts_with('"') && t.ends_with('"'))
            || (t.starts_with('`') && t.ends_with('`')))
    {
        t[1..t.len() - 1].trim().to_string()
    } else {
        t.to_string()
    }
}

pub(super) fn skip_sql_ws_and_comments(src: &[u8], mut pos: usize, limit: usize) -> usize {
    while pos < limit {
        if src[pos].is_ascii_whitespace() {
            pos += 1;
            continue;
        }
        if src.get(pos..pos + 2) == Some(b"--") {
            pos += 2;
            while pos < limit && src[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }
        if src.get(pos..pos + 2) == Some(b"/*") {
            pos += 2;
            while pos + 1 < limit && &src[pos..pos + 2] != b"*/" {
                pos += 1;
            }
            pos = (pos + 2).min(limit);
            continue;
        }
        break;
    }
    pos
}

/// Past the identifier at `pos`, written plain, `[x]`, `"x"` or `` `x` ``.
pub(super) fn sql_ident_end(src: &[u8], pos: usize) -> Option<usize> {
    let b = *src.get(pos)?;
    if b == b'[' || b == b'"' || b == b'`' {
        let close = if b == b'[' { b']' } else { b };
        let mut end = pos + 1;
        while end < src.len() && src[end] != close && src[end] != b'\n' {
            end += 1;
        }
        return (src.get(end) == Some(&close)).then_some(end + 1);
    }
    // Bytes past ASCII are letters of a UTF-8 name (`dbo.Uložit`).
    if !(b.is_ascii_alphabetic() || b == b'_' || b == b'#' || b >= 0x80) {
        return None;
    }
    let mut end = pos + 1;
    while end < src.len()
        && (src[end].is_ascii_alphanumeric()
            || src[end] == b'_'
            || src[end] == b'#'
            || src[end] >= 0x80)
    {
        end += 1;
    }
    Some(end)
}

pub(super) fn is_builtin_sql_fn(name: &str) -> bool {
    matches!(
        name.to_ascii_uppercase().as_str(),
        "COUNT"
            | "SUM"
            | "AVG"
            | "MIN"
            | "MAX"
            | "COALESCE"
            | "ISNULL"
            | "NULLIF"
            | "CAST"
            | "CONVERT"
            | "TRY_CAST"
            | "TRY_CONVERT"
            | "LEN"
            | "DATALENGTH"
            | "GETDATE"
            | "GETUTCDATE"
            | "SYSDATETIME"
            | "CURRENT_TIMESTAMP"
            | "LOWER"
            | "UPPER"
            | "TRIM"
            | "LTRIM"
            | "RTRIM"
            | "SUBSTRING"
            | "REPLACE"
            | "CONCAT"
            | "CHARINDEX"
            | "DATEADD"
            | "DATEDIFF"
            | "DATEPART"
            | "ROW_NUMBER"
            | "RANK"
            | "DENSE_RANK"
            | "IIF"
            | "EXISTS"
            | "ABS"
            | "ROUND"
            | "FLOOR"
            | "CEILING"
            | "NOW"
            | "SCOPE_IDENTITY"
            | "NEWID"
    )
}
