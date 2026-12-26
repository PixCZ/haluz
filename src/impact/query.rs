//! Impact query parsing: the `impact ...` text, line ranges, diff files and focus targets.

use super::*;
use crate::ir::split_top_level_by;
use crate::resolve::{MAX_PATH_WORDS, has_spaced_key};

pub fn is_impact_query(query: &str) -> bool {
    let trimmed = query.trim();
    let Some(rest) = trimmed.strip_prefix("impact") else {
        return false;
    };
    let mut chars = rest.chars();
    matches!(chars.next(), Some(c) if c.is_whitespace()) && !rest.trim().is_empty()
}

#[derive(Debug, Clone)]
pub struct ParsedImpactQuery {
    pub inputs: Vec<ImpactInput>,
    pub depth: usize,
    pub requested_depth: Option<usize>,
    pub from_diff: bool,
    pub notes: Vec<String>,
}

pub(super) const IMPACT_USAGE_HINT: &str = "\
Usage: `impact [depth=1..3] <Type.method|Symbol|file:a-b|file|diff:FILE>...` or `impact <unified diff>`\n\
Returns direct + transitive callers and nearby tests (`include_source=false` omits snippets; `max_results` trims).\n\
`impact diff:FILE Type.method|file...`: only those targets of the diff, with their whole change.";

pub fn parse_impact_query(
    query: &str,
    root: &Path,
    ceiling: Option<&Path>,
) -> Result<ParsedImpactQuery, String> {
    let root = target_root(root);
    let trimmed = query.trim();
    let rest = trimmed
        .strip_prefix("impact")
        .map(str::trim_start)
        .unwrap_or(trimmed);
    if rest.is_empty() {
        return Err(format!(
            "impact query requires a symbol, file:lines, or unified diff\n{IMPACT_USAGE_HINT}"
        ));
    }
    if matches!(rest, "?" | "help" | "--help" | "-h") {
        return Err(IMPACT_USAGE_HINT.to_string());
    }

    if looks_like_unified_diff(rest) {
        let (inputs, notes) =
            diff_inputs(rest, "unified diff").map_err(|e| format!("{e}\n{IMPACT_USAGE_HINT}"))?;
        return Ok(ParsedImpactQuery {
            inputs,
            depth: DEFAULT_DEPTH,
            requested_depth: None,
            from_diff: true,
            notes,
        });
    }

    let mut depth = DEFAULT_DEPTH;
    let mut requested_depth = None;
    let mut notes = Vec::new();
    let mut inputs: Vec<ImpactInput> = Vec::new();
    let mut targets: Vec<ImpactInput> = Vec::new();
    let mut from_diff = false;
    // Spaces inside `()`/`<>` stay in a token: `Ov.Nm(int, int)`, `G<T, U>()`.
    let mut words: Vec<(usize, usize)> = Vec::new();
    let mut from = 0;
    for word in split_top_level_by(rest, char::is_whitespace) {
        let end = from + word.len();
        if !word.is_empty() {
            words.push((from, end));
        }
        from = end + rest[end..].chars().next().map_or(0, char::len_utf8);
    }
    // `common.New API key`: a key with spaces, where a configuration file has it.
    let last = words
        .iter()
        .rposition(|&(from, _)| !rest[from..].starts_with("depth="));
    let key = last.map_or("", |i| &rest[..words[i].1]);
    let mut at = 0;
    if has_spaced_key(root, key) {
        targets.push(ImpactInput::Symbol(key.to_string()));
        at = last.map_or(0, |i| i + 1);
    }
    while let Some(&(from, end)) = words.get(at) {
        // `db/Stored Procedures/a.sql:4-5`: the longest run of words that names an existing file.
        let run = (at + 1..words.len().min(at + MAX_PATH_WORDS))
            .rev()
            .find(|&i| names_file(&rest[from..words[i].1], root));
        let tok = &rest[from..run.map_or(end, |i| words[i].1)];
        at = run.unwrap_or(at) + 1;
        // Before the flag and range checks: `diff:C:\x.diff` would read as a range.
        if let Some(raw) = tok.strip_prefix("diff:") {
            if raw.is_empty() {
                return Err(format!("`diff:` needs a file path\n{IMPACT_USAGE_HINT}"));
            }
            // An absolute `raw` replaces the root in `join`; the ceiling still bounds it.
            let text = read_diff_file(&root.join(raw), raw, ceiling)?;
            let (i, n) = diff_inputs(&text, raw)?;
            inputs.extend(i);
            notes.extend(n);
            from_diff = true;
            continue;
        }
        if let Some(d_str) = tok.strip_prefix("depth=") {
            let parsed: usize = d_str.parse().map_err(|_| {
                format!("invalid depth `{d_str}` (expected 1..={MAX_DEPTH})\n{IMPACT_USAGE_HINT}")
            })?;
            if parsed == 0 {
                return Err(format!(
                    "depth must be at least 1 (max {MAX_DEPTH})\n{IMPACT_USAGE_HINT}"
                ));
            }
            if parsed > MAX_DEPTH {
                requested_depth = Some(parsed);
                notes.push(format!("depth clamped from {parsed} to max {MAX_DEPTH}"));
            }
            depth = parsed.min(MAX_DEPTH);
            continue;
        }
        if tok.starts_with('-') {
            return Err(format!(
                "unexpected flag `{tok}` in impact query\n{IMPACT_USAGE_HINT}"
            ));
        }
        let input = target_input(tok, root)?;
        // `file Symbol...`, as `code_explore` reads it: the symbols are that file's.
        if let ImpactInput::Symbol(name) = &input {
            let file = match targets.last() {
                Some(ImpactInput::File { path, ranges: None }) => Some(path.clone()),
                Some(ImpactInput::FileSymbol { path, .. }) => Some(path.clone()),
                _ => None,
            };
            if let Some(path) = file {
                if matches!(targets.last(), Some(ImpactInput::File { .. })) {
                    targets.pop();
                }
                targets.push(ImpactInput::FileSymbol {
                    path,
                    name: name.clone(),
                });
                continue;
            }
        }
        targets.push(input);
    }

    if from_diff {
        inputs.extend(targets.into_iter().map(focus_input));
    } else {
        inputs.extend(targets);
    }
    // A diff that only deletes files has no inputs, just notes: that is still a valid answer.
    if inputs.is_empty() && !from_diff {
        return Err(format!(
            "impact query requires at least one symbol or file target\n{IMPACT_USAGE_HINT}"
        ));
    }
    Ok(ParsedImpactQuery {
        inputs,
        depth,
        requested_depth,
        from_diff,
        notes,
    })
}

pub const MAX_DIFF_BYTES: u64 = 64 * 1024 * 1024;

/// Reads a diff file for `diff:FILE` and `--diff FILE`. Errors name the path the caller gave and
/// never quote file content.
pub fn read_diff_file(path: &Path, label: &str, ceiling: Option<&Path>) -> Result<String, String> {
    let safe = match ceiling {
        // One message for missing and outside, so a path outside the root is no existence oracle.
        Some(ceil) => validate_path_within_root(path, ceil)
            .map_err(|_| format!("diff file `{label}`: not found, or outside locked workspace"))?,
        None => path.to_path_buf(),
    };
    match vfs::read_file_capped(&safe, MAX_DIFF_BYTES) {
        Some(bytes) => Ok(decode_diff_bytes(bytes)),
        None => Err(if !vfs::exists(&safe) {
            format!("diff file `{label}` does not exist")
        } else if !vfs::is_file(&safe) {
            format!("diff path `{label}` is not a regular file")
        } else if std::fs::metadata(&safe).is_ok_and(|m| m.len() > MAX_DIFF_BYTES) {
            format!("diff file `{label}` is too large (max 64 MB)")
        } else {
            format!("could not read diff file `{label}`")
        }),
    }
}

/// Text of a diff file. Windows PowerShell 5.1 writes `>` redirects as UTF-16 with a BOM, so
/// that and a UTF-8 BOM are accepted too.
pub fn decode_diff_bytes(bytes: Vec<u8>) -> String {
    let utf16 = |rest: &[u8], le: bool| {
        let units: Vec<u16> = rest
            .as_chunks::<2>()
            .0
            .iter()
            .map(|p| {
                if le {
                    u16::from_le_bytes(*p)
                } else {
                    u16::from_be_bytes(*p)
                }
            })
            .collect();
        String::from_utf16_lossy(&units)
    };
    match bytes.as_slice() {
        [0xFF, 0xFE, rest @ ..] => utf16(rest, true),
        [0xFE, 0xFF, rest @ ..] => utf16(rest, false),
        [0xEF, 0xBB, 0xBF, rest @ ..] => String::from_utf8_lossy(rest).into_owned(),
        // Valid UTF-8 keeps its buffer instead of being copied. Otherwise each line that is not
        // UTF-8 is read as Windows-1250, as the sources are: a cp1250 file's diff lines must
        // compare equal to its lines.
        _ => String::from_utf8(bytes).unwrap_or_else(|e| {
            e.as_bytes()
                .split_inclusive(|&b| b == b'\n')
                .map(|l| {
                    std::str::from_utf8(l)
                        .map_or_else(|_| crate::lang::decode_cp1250(l), str::to_string)
                })
                .collect()
        }),
    }
}

/// Parses diff text, refusing text that is not a diff so nothing else is analyzed or echoed.
pub fn diff_inputs(text: &str, label: &str) -> Result<(Vec<ImpactInput>, Vec<String>), String> {
    let text = text.trim_start_matches('\u{feff}');
    if text.trim().is_empty() {
        return Err(format!("diff `{label}` is empty (no changes)"));
    }
    if !looks_like_unified_diff(text) {
        return Err(format!("diff `{label}` is not a unified diff"));
    }
    if let Some(hunk) = absurd_hunk(text) {
        return Err(format!(
            "diff `{label}` has a hunk past the end of any file: `{hunk}`"
        ));
    }
    let (inputs, notes) = parse_unified_diff(text);
    if inputs.is_empty() && notes.is_empty() {
        return Err(format!("no changed files or hunks found in `{label}`"));
    }
    Ok((inputs, notes))
}

/// The `impact [depth=N] diff:FILE` part of a query: followed by target names, it shows those.
pub(super) fn focus_query(query: &str) -> Option<String> {
    let rest = query.trim().strip_prefix("impact")?;
    if looks_like_unified_diff(rest) {
        return None;
    }
    let toks: Vec<&str> = rest
        .split_whitespace()
        .filter(|t| t.starts_with("depth=") || t.starts_with("diff:"))
        .collect();
    toks.iter()
        .any(|t| t.starts_with("diff:"))
        .then(|| format!("impact {}", toks.join(" ")))
}

pub(super) fn looks_like_unified_diff(text: &str) -> bool {
    let t = text.trim_start();
    t.starts_with("diff --git ")
        || t.starts_with("Index: ")
        || t.starts_with("--- ")
        || t.contains("\n@@ ")
}

/// `--path` may name a file: its directory is the root that targets are relative to.
pub(super) fn target_root(root: &Path) -> &Path {
    match vfs::is_file(root) {
        true => root.parent().unwrap_or(root),
        false => root,
    }
}

/// A target token: `file:a-b`, a source file, or else a symbol name.
pub(super) fn target_input(tok: &str, root: &Path) -> Result<ImpactInput, String> {
    if let Some((file, spec)) = tok.rsplit_once(':')
        && file.len() > 1
        && is_numeric_range_spec(spec)
        && parse_line_ranges(spec).is_none()
    {
        return Err(format!(
            "invalid line range `{tok}`: use `start-end` with 1 <= start <= end"
        ));
    }
    Ok(
        parse_file_or_range_token(tok, root)
            .unwrap_or_else(|| ImpactInput::Symbol(tok.to_string())),
    )
}

/// Given with a diff, a target singles out the diff's targets it names or overlaps.
pub(super) fn focus_input(input: ImpactInput) -> ImpactInput {
    match input {
        ImpactInput::Symbol(name) | ImpactInput::FileSymbol { name, .. } => {
            ImpactInput::Focus { name, ranges: None }
        }
        ImpactInput::File { path, ranges } => ImpactInput::Focus { name: path, ranges },
        other => other,
    }
}

/// `impact --diff FILE <targets>`: the targets, read as a query reads them, focus the diff.
pub fn focus_inputs(targets: &[String], root: &Path) -> Result<Vec<ImpactInput>, String> {
    let root = target_root(root);
    targets
        .iter()
        .map(|t| target_input(t, root).map(focus_input))
        .collect()
}

/// Whether `file` or `file:a-b` names an existing file.
fn names_file(tok: &str, root: &Path) -> bool {
    let ranged = (tok.rsplit_once(':')).filter(|(_, spec)| parse_line_ranges(spec).is_some());
    let file = ranged.map_or(tok, |(file, _)| file);
    (ranged.is_some() || for_path(Path::new(file)).is_some()) && vfs::is_file(&root.join(file))
}

pub(super) fn parse_file_or_range_token(tok: &str, root: &Path) -> Option<ImpactInput> {
    if let Some((file_part, range_part)) = tok.rsplit_once(':')
        && !file_part.is_empty()
        && !(file_part.len() == 1 && file_part.as_bytes()[0].is_ascii_alphabetic())
        && let Some(ranges) = parse_line_ranges(range_part)
        && (for_path(Path::new(file_part)).is_some() || vfs::exists(&root.join(file_part)))
    {
        return Some(ImpactInput::File {
            path: file_part.to_string(),
            ranges: Some(ranges),
        });
    }

    if for_path(Path::new(tok)).is_some() && vfs::exists(&root.join(tok)) {
        return Some(ImpactInput::File {
            path: tok.to_string(),
            ranges: None,
        });
    }
    None
}

/// Only digits, `-` and `,` in the right places: such a suffix is meant as a range, so a bad one
/// (`20-10`, `0`) is an error, not a fallback to a symbol named `file:20-10`.
pub(super) fn is_numeric_range_spec(spec: &str) -> bool {
    !spec.is_empty()
        && spec.split(',').all(|part| {
            part.split('-')
                .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        })
}

pub(super) fn parse_line_ranges(spec: &str) -> Option<Vec<(usize, usize)>> {
    if spec.is_empty() {
        return None;
    }
    let mut out = Vec::new();
    for part in spec.split(',') {
        if part.is_empty() {
            return None;
        }
        if let Some((a, b)) = part.split_once('-') {
            let start: usize = a.parse().ok()?;
            let end: usize = b.parse().ok()?;
            if start == 0 || end < start {
                return None;
            }
            out.push((start, end));
        } else {
            let line: usize = part.parse().ok()?;
            if line == 0 {
                return None;
            }
            out.push((line, line));
        }
    }
    Some(merge_ranges(out))
}

pub(super) fn merge_ranges(mut ranges: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    if ranges.is_empty() {
        return ranges;
    }
    ranges.sort_unstable();
    let mut merged: Vec<(usize, usize)> = Vec::with_capacity(ranges.len());
    for (start, end) in ranges {
        if let Some(last) = merged.last_mut()
            && start <= last.1.saturating_add(1)
        {
            last.1 = last.1.max(end);
        } else {
            merged.push((start, end));
        }
    }
    merged
}
