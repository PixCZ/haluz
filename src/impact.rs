use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use serde::Serialize;

use crate::ir::{LangId, SymbolDef, SymbolKind, TypeKind};
use crate::lang::{all_extensions, for_path, parse_files_parallel};
use crate::resolve::{
    ExploreRequest, ExploreResult, explore_in_root, find_repo_root, ident_boundary_pattern,
    is_broad_directory, plain_path,
};
use crate::sandbox::{missing_within_root, validate_path_within_root};
use crate::search::{cancelled, is_non_prod_path, prescan_patterns, regex_escape, with_scan_cache};
use crate::vfs;

pub const DEFAULT_DEPTH: usize = 2;
pub const MAX_DEPTH: usize = 3;
const MAX_IMPACT_TARGETS: usize = 20;
const MAX_EXPAND_PER_HOP: usize = 15;
const MAX_TOTAL_EXPANSIONS: usize = 40;
const PER_LOOKUP_MAX_RESULTS: usize = 50;
const MAX_CHANGED_TESTS_SHOWN: usize = 25;

const GENERIC_BARE_NAMES: &[&str] = &[
    "main",
    "new",
    "default",
    "from",
    "into",
    "clone",
    "fmt",
    "drop",
    "eq",
    "cmp",
    "hash",
    "to_string",
    "toString",
    "equals",
    "hashCode",
    "compareTo",
    "valueOf",
    "close",
    "dispose",
    "len",
    "is_empty",
    "next",
    "init",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImpactInput {
    Symbol(String),
    /// A definition a diff deleted: whatever still calls it is what the change breaks.
    Removed(String),
    File {
        path: String,
        ranges: Option<Vec<(usize, usize)>>,
    },
}

#[derive(Debug, Clone)]
pub struct ImpactRequest {
    pub raw_query: String,
    pub inputs: Vec<ImpactInput>,
    pub path: PathBuf,
    pub depth: usize,
    pub requested_depth: Option<usize>,
    pub max_results: usize,
    pub from_diff: bool,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct CallerRef {
    pub path: String,
    pub line: usize,
    pub enclosing: String,
    pub depth: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub via: Option<String>,
    pub confidence: &'static str,
    pub reason: String,
    pub snippet: String,
    pub outside_diff: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct TestRef {
    pub path: String,
    pub line: usize,
    pub enclosing: String,
    pub depth: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub via: Option<String>,
    pub confidence: &'static str,
    pub snippet: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct ChangedTestRef {
    pub path: String,
    pub name: String,
    pub start_line: usize,
    pub end_line: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct AffectedFile {
    pub path: String,
    pub callers: usize,
    pub outside_diff: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct TargetImpact {
    pub target: String,
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub start_line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub end_line: Option<usize>,
    pub total_direct: usize,
    pub total_transitive: usize,
    pub total_tests: usize,
    pub direct_callers: Vec<CallerRef>,
    pub transitive_callers: Vec<CallerRef>,
    pub tests: Vec<TestRef>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ImpactResult {
    pub query: String,
    pub mode: &'static str,
    pub depth: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requested_depth: Option<usize>,
    pub blast_radius: &'static str,
    pub total_targets: usize,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub truncated_targets: usize,
    pub total_direct_callers: usize,
    pub total_transitive_callers: usize,
    pub total_tests: usize,
    pub outside_diff_callers: usize,
    pub targets_without_nearby_tests: Vec<String>,
    pub changed_files: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub changed_tests: Vec<ChangedTestRef>,
    pub affected_files: Vec<AffectedFile>,
    pub targets: Vec<TargetImpact>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
}

fn is_zero(n: &usize) -> bool {
    *n == 0
}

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

const IMPACT_USAGE_HINT: &str = "\
Usage: `impact [depth=1..3] <Type.method|Symbol|file:a-b|file|diff:FILE>...` or `impact <unified diff>`\n\
Returns direct + transitive callers and nearby tests (`include_source=false` omits snippets; `max_results` trims).";

pub fn parse_impact_query(
    query: &str,
    root: &Path,
    ceiling: Option<&Path>,
) -> Result<ParsedImpactQuery, String> {
    // `--path` may name a file: its directory is the root that targets are relative to.
    let root = if vfs::is_file(root) {
        root.parent().unwrap_or(root)
    } else {
        root
    };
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
    let mut from_diff = false;
    for tok in rest.split_whitespace() {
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
        if let Some((file, spec)) = tok.rsplit_once(':')
            && file.len() > 1
            && is_numeric_range_spec(spec)
            && parse_line_ranges(spec).is_none()
        {
            return Err(format!(
                "invalid line range `{tok}`: use `start-end` with 1 <= start <= end"
            ));
        }
        if let Some(input) = parse_file_or_range_token(tok, root) {
            inputs.push(input);
        } else {
            inputs.push(ImpactInput::Symbol(tok.to_string()));
        }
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
        // Valid UTF-8 keeps its buffer instead of being copied.
        _ => String::from_utf8(bytes)
            .unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned()),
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
    let (inputs, notes) = parse_unified_diff(text);
    if inputs.is_empty() && notes.is_empty() {
        return Err(format!("no changed files or hunks found in `{label}`"));
    }
    Ok((inputs, notes))
}

fn looks_like_unified_diff(text: &str) -> bool {
    let t = text.trim_start();
    t.starts_with("diff --git ")
        || t.starts_with("Index: ")
        || t.starts_with("--- ")
        || t.contains("\n@@ ")
}

fn parse_file_or_range_token(tok: &str, root: &Path) -> Option<ImpactInput> {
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
fn is_numeric_range_spec(spec: &str) -> bool {
    !spec.is_empty()
        && spec.split(',').all(|part| {
            part.split('-')
                .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        })
}

fn parse_line_ranges(spec: &str) -> Option<Vec<(usize, usize)>> {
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

fn merge_ranges(mut ranges: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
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

struct HunkState {
    cur_line: usize,
    old_rem: usize,
    new_rem: usize,
    header_fallback: (usize, usize),
    recorded_any: bool,
    /// An open run of `-` lines; true once one of them defines something.
    deletion: Option<bool>,
}

impl HunkState {
    /// A run of `-` lines that no `+` line replaced leaves only a place in the new file. A deleted
    /// definition must not mark its neighbour, so it becomes the inverted range `(cur, cur - 1)`,
    /// which only a span holding both surrounding lines overlaps.
    fn close_deletion(&mut self, ranges: Option<&mut Vec<(usize, usize)>>) {
        if let Some(has_def) = self.deletion.take()
            && let Some(ranges) = ranges
        {
            let ln = self.cur_line.max(1);
            push_range(ranges, (ln, if has_def { ln - 1 } else { ln }));
            self.recorded_any = true;
        }
    }
}

/// Appends a range, extending the last one in place when they touch: a large diff would otherwise
/// keep one entry per changed line.
fn push_range(ranges: &mut Vec<(usize, usize)>, (start, end): (usize, usize)) {
    if let Some(last) = ranges.last_mut()
        && start >= last.0
        && start <= last.1.saturating_add(1)
    {
        last.1 = last.1.max(end);
    } else {
        ranges.push((start, end));
    }
}

fn is_code_path(path: &Path) -> bool {
    for_path(path).is_some_and(|l| !l.id().is_config() && l.id() != LangId::Markdown)
}

/// Path part of a `---` / `+++` line, without the tab-separated label.
fn header_path_part(raw: &str) -> &str {
    raw.split('\t').next().unwrap_or(raw).trim()
}

/// True when a `diff --git` line spells its two sides with one of git's prefix pairs. Without one
/// (`--no-prefix`), a leading `c/` or `b/` is a directory.
fn git_header_has_prefixes(rest: &str) -> bool {
    const PAIRS: &[(char, char)] = &[
        ('a', 'b'),
        ('i', 'w'),
        ('c', 'w'),
        ('c', 'i'),
        ('o', 'w'),
        ('1', '2'),
    ];
    let rest = rest.trim_start_matches('"');
    PAIRS.iter().any(|&(x, y)| {
        // `-R` swaps the sides.
        [(x, y), (y, x)].iter().any(|&(old, new)| {
            rest.starts_with(&format!("{old}/"))
                && (rest.contains(&format!(" {new}/")) || rest.contains(&format!(" \"{new}/")))
        })
    })
}

pub fn parse_unified_diff(diff: &str) -> (Vec<ImpactInput>, Vec<String>) {
    let mut file_ranges: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
    let mut notes: Vec<String> = Vec::new();
    let mut seen_deleted: HashSet<String> = HashSet::new();
    let mut removed_defs: BTreeSet<String> = BTreeSet::new();
    let mut added_defs: BTreeSet<String> = BTreeSet::new();

    let mut pending_old: Option<String> = None;
    let mut cur_file: Option<String> = None;
    let mut hunk: Option<HunkState> = None;
    // Definitions are read from code only: prose such as "the class x is" is not one.
    let mut in_code = true;
    let mut git_no_prefix = false;
    let mut strip = true;

    let flush_hunk = |h_opt: &mut Option<HunkState>,
                      cur: Option<&str>,
                      map: &mut BTreeMap<String, Vec<(usize, usize)>>| {
        if let Some(mut h) = h_opt.take()
            && let Some(file) = cur
        {
            h.close_deletion(map.get_mut(file));
            if !h.recorded_any {
                push_range(map.entry(file.to_string()).or_default(), h.header_fallback);
            }
        }
    };

    let mut lines = diff.lines();
    while let Some(raw_line) = lines.next() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        // `---`, `+++`, `@@` in a row start a new file even when the hunk counts promised more
        // lines; without this the header would be swallowed as removed/added lines.
        let starts_file = line.starts_with("--- ") && {
            let mut ahead = lines.clone();
            ahead.next().is_some_and(|l| l.starts_with("+++ "))
                && ahead.next().is_some_and(|l| l.starts_with("@@ "))
        };

        if let Some(ref mut h) = hunk {
            if line.starts_with("diff --git ") || starts_file {
                flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
            } else {
                let ranges = cur_file.as_ref().and_then(|f| file_ranges.get_mut(f));
                // An empty line is blank context whose trailing space was stripped.
                match line.chars().next().unwrap_or(' ') {
                    '+' => {
                        if in_code {
                            added_defs.extend(defined_name(&line[1..]));
                        }
                        // The added line stands for whatever it replaced.
                        h.deletion = None;
                        if let Some(ranges) = ranges {
                            let ln = h.cur_line.max(1);
                            push_range(ranges, (ln, ln));
                            h.recorded_any = true;
                        }
                        h.cur_line = h.cur_line.saturating_add(1);
                        h.new_rem = h.new_rem.saturating_sub(1);
                    }
                    '-' => {
                        let name = if in_code {
                            defined_name(&line[1..])
                        } else {
                            None
                        };
                        *h.deletion.get_or_insert(false) |= name.is_some();
                        removed_defs.extend(name);
                        h.old_rem = h.old_rem.saturating_sub(1);
                    }
                    ' ' => {
                        h.close_deletion(ranges);
                        h.cur_line = h.cur_line.saturating_add(1);
                        h.old_rem = h.old_rem.saturating_sub(1);
                        h.new_rem = h.new_rem.saturating_sub(1);
                    }
                    '\\' => continue,
                    _ => {
                        flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
                    }
                }
                if let Some(ref mut h) = hunk {
                    if h.old_rem == 0 && h.new_rem == 0 {
                        h.close_deletion(cur_file.as_ref().and_then(|f| file_ranges.get_mut(f)));
                        hunk = None;
                    }
                    continue;
                }
            }
        }

        if let Some(rest) = line.strip_prefix("diff --git ") {
            flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
            git_no_prefix = !git_header_has_prefixes(rest);
            strip = !git_no_prefix;
            pending_old = parse_git_diff_old_path(rest, strip);
            cur_file = None;
        } else if let Some(raw_old) = line.strip_prefix("--- ") {
            flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
            // Both sides spelled alike (`--no-prefix`, Subversion): a leading `b/` is a directory.
            let same = lines
                .clone()
                .next()
                .and_then(|l| l.strip_prefix("+++ "))
                .is_some_and(|new| header_path_part(new) == header_path_part(raw_old));
            strip = !(git_no_prefix || same);
            pending_old = normalize_diff_header_path(raw_old, strip);
            in_code = pending_old
                .as_deref()
                .is_none_or(|p| is_code_path(Path::new(p)));
        } else if let Some(raw_new) = line.strip_prefix("+++ ") {
            flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
            if let Some(path) = normalize_diff_header_path(raw_new, strip) {
                in_code = is_code_path(Path::new(&path));
                file_ranges.entry(path.clone()).or_default();
                cur_file = Some(path);
            } else {
                if let Some(deleted) = pending_old.take()
                    && seen_deleted.insert(deleted.clone())
                {
                    notes.push(format!("deleted file skipped: {deleted}"));
                }
                cur_file = None;
            }
        } else if line.starts_with("@@ ")
            && let Some((old_c, new_s, new_c)) = parse_hunk_header(line)
        {
            // An empty new side (`+N,0`, as `-U0` writes) names the line *before* the deletion.
            let start = if new_c == 0 {
                new_s.saturating_add(1)
            } else {
                new_s.max(1)
            };
            let end = start.saturating_add(new_c.saturating_sub(1));
            hunk = Some(HunkState {
                cur_line: start,
                old_rem: old_c,
                new_rem: new_c,
                header_fallback: (start, end),
                recorded_any: false,
                deletion: None,
            });
        }
    }
    flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);

    let mut inputs: Vec<ImpactInput> = file_ranges
        .into_iter()
        .filter_map(|(path, ranges)| {
            if ranges.is_empty() {
                notes.push(format!("file without line hunks skipped: {path}"));
                None
            } else {
                Some(ImpactInput::File {
                    path,
                    ranges: Some(merge_ranges(ranges)),
                })
            }
        })
        .collect();
    inputs.extend(
        removed_defs
            .difference(&added_defs)
            .map(|n| ImpactInput::Removed(n.clone())),
    );
    (inputs, notes)
}

/// Name a source line defines (`pub fn x`, `def x`, `class X`), whatever the language.
// shortcut: keyword-led definitions only; a Java/C# method header has none, so deleting one is
// not seen. Upgrade by resolving the old file from git, which a read-only server cannot do.
fn defined_name(line: &str) -> Option<String> {
    const KEYWORDS: &[&str] = &[
        "fn",
        "def",
        "function",
        "func",
        "fun",
        "class",
        "struct",
        "enum",
        "trait",
        "interface",
        "record",
        "sub",
        "proc",
    ];
    // Only these may stand before the keyword; any other word means prose or an expression.
    const MODIFIERS: &[&str] = &[
        "pub",
        "async",
        "unsafe",
        "const",
        "static",
        "extern",
        "export",
        "default",
        "public",
        "private",
        "protected",
        "internal",
        "fileprivate",
        "abstract",
        "final",
        "sealed",
        "virtual",
        "override",
        "partial",
        "open",
        "data",
        "inline",
        "suspend",
        "declare",
        "local",
        "case",
        "implicit",
        "lazy",
        "operator",
        "tailrec",
        "infix",
        "actual",
        "expect",
        "external",
        "companion",
        "value",
        "inner",
        "annotation",
        "readonly",
        "ref",
        "new",
        "typedef",
        "template",
        "mutating",
        "nonisolated",
        "indirect",
        "Public",
        "Private",
        "Protected",
        "Friend",
        "Shared",
        "Partial",
    ];
    let mut rest = line.trim_start();
    if ["//", "#", "*", "/*", "--", ";"]
        .iter()
        .any(|c| rest.starts_with(c))
    {
        return None;
    }
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let mut keyword = "";
    loop {
        rest = rest.trim_start();
        if keyword.is_empty() {
            // Annotations (`@objc`, `@Test(..)`); Java's `@interface` is itself the keyword.
            if let Some(annotation) = rest.strip_prefix('@')
                && !annotation.starts_with("interface ")
            {
                rest = annotation.trim_start_matches(|c| is_word(c) || c == '.');
                if rest.starts_with('(') {
                    rest = skip_group(rest, '(', ')')?;
                }
                continue;
            }
            rest = rest.strip_prefix('@').unwrap_or(rest);
        } else {
            rest = rest.trim_start_matches(['*', '&']).trim_start();
            // Go receiver `func (r *T) Name`, Kotlin `fun <T> name`.
            if keyword == "func" && rest.starts_with('(') {
                rest = skip_group(rest, '(', ')')?;
                continue;
            }
            if rest.starts_with('<') {
                rest = skip_group(rest, '<', '>')?;
                continue;
            }
        }
        let end = rest.find(|c| !is_word(c)).unwrap_or(rest.len());
        let (word, tail) = rest.split_at(end);
        rest = tail;
        if word.is_empty() {
            return None;
        }
        if KEYWORDS.contains(&word) {
            keyword = word;
        } else if keyword.is_empty() {
            if !MODIFIERS.contains(&word) {
                return None;
            }
            // `pub(crate)`, `private[pkg]`, `template <..>`, `extern "system"`.
            if rest.starts_with('(') {
                rest = skip_group(rest, '(', ')')?;
            } else if rest.starts_with('[') {
                rest = skip_group(rest, '[', ']')?;
            } else if word == "template" && rest.trim_start().starts_with('<') {
                rest = skip_group(rest.trim_start(), '<', '>')?;
            } else if word == "extern"
                && let Some(abi) = rest.trim_start().strip_prefix('"')
            {
                rest = abi.split_once('"')?.1;
            }
        } else if let Some(member) = rest.strip_prefix('.') {
            // `def self.name`, `fun Type.name`: the last segment is the name.
            rest = member;
        } else {
            return (!word.starts_with(|c: char| c.is_ascii_digit())).then(|| word.to_string());
        }
    }
}

/// What follows the bracketed group `s` starts with; `None` if it does not close on this line.
fn skip_group(s: &str, open: char, close: char) -> Option<&str> {
    let mut depth = 0usize;
    for (i, c) in s.char_indices() {
        if c == open {
            depth += 1;
        } else if c == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return s.get(i + c.len_utf8()..);
            }
        }
    }
    None
}

fn parse_git_diff_old_path(rest: &str, strip: bool) -> Option<String> {
    let first = rest.split_whitespace().next()?;
    normalize_diff_header_path(first, strip)
}

/// Undoes git's C-style quoting (`core.quotePath`): `\303\251` is the UTF-8 bytes of one letter.
fn unquote_git_path(quoted: &str) -> String {
    let mut out = Vec::with_capacity(quoted.len());
    let mut bytes = quoted.bytes().peekable();
    while let Some(b) = bytes.next() {
        if b != b'\\' {
            out.push(b);
            continue;
        }
        match bytes.next() {
            Some(b't') => out.push(b'\t'),
            Some(b'n') => out.push(b'\n'),
            Some(b'r') => out.push(b'\r'),
            Some(d @ b'0'..=b'7') => {
                let mut value = u32::from(d - b'0');
                for _ in 0..2 {
                    if let Some(n) = bytes.next_if(|n| (b'0'..=b'7').contains(n)) {
                        value = value * 8 + u32::from(n - b'0');
                    }
                }
                out.push(value as u8);
            }
            Some(other) => out.push(other),
            None => out.push(b'\\'),
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// `strip` drops git's one-character side prefix (`a/`, `b/`, or the `mnemonicPrefix` ones).
fn normalize_diff_header_path(raw: &str, strip: bool) -> Option<String> {
    const PREFIXES: &[&str] = &["a/", "b/", "i/", "w/", "c/", "o/", "1/", "2/"];
    let mut s = raw.trim();
    if let Some((path, label)) = s.split_once('\t') {
        // Subversion marks a path that is absent on this side `(nonexistent)`.
        if label.trim() == "(nonexistent)" {
            return None;
        }
        s = path.trim();
    }
    let unquoted;
    if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
        unquoted = unquote_git_path(&s[1..s.len() - 1]);
        s = &unquoted;
    }
    if s == "/dev/null" || s.is_empty() {
        return None;
    }
    if strip && let Some(stripped) = PREFIXES.iter().find_map(|p| s.strip_prefix(p)) {
        s = stripped;
    } else if let Some(stripped) = s.strip_prefix("./") {
        s = stripped;
    }
    let norm = if cfg!(windows) {
        s.replace('\\', "/")
    } else {
        s.to_string()
    };
    (!norm.is_empty()).then_some(norm)
}

fn parse_hunk_header(line: &str) -> Option<(usize, usize, usize)> {
    let rest = line.strip_prefix("@@ ")?;
    let end_idx = rest.find(" @@")?;
    let header = &rest[..end_idx];
    let mut old_count = 1usize;
    let mut new_spec: Option<&str> = None;
    for part in header.split_whitespace() {
        if let Some(o) = part.strip_prefix('-') {
            old_count = o
                .split_once(',')
                .and_then(|(_, c)| c.parse().ok())
                .unwrap_or(1);
        } else if let Some(n) = part.strip_prefix('+') {
            new_spec = Some(n);
        }
    }
    let new_spec = new_spec?;
    let (new_start, new_count) = match new_spec.split_once(',') {
        Some((s, c)) => (s.parse().ok()?, c.parse().ok()?),
        None => (new_spec.parse().ok()?, 1usize),
    };
    Some((old_count, new_start, new_count))
}

pub fn run_impact_query(
    query: &str,
    root: &Path,
    max_results: usize,
    ceiling: Option<&Path>,
) -> Result<ImpactResult, String> {
    let parsed = parse_impact_query(query, root, ceiling)?;
    let req = ImpactRequest {
        raw_query: query.to_string(),
        inputs: parsed.inputs,
        path: root.to_path_buf(),
        depth: parsed.depth,
        requested_depth: parsed.requested_depth,
        max_results,
        from_diff: parsed.from_diff,
        notes: parsed.notes,
    };
    analyze_impact_with_ceiling(&req, ceiling)
}

pub fn analyze_impact_with_ceiling(
    req: &ImpactRequest,
    ceiling: Option<&Path>,
) -> Result<ImpactResult, String> {
    let root = resolve_impact_root(&req.path, ceiling)?;
    let exts = all_extensions();
    vfs::with_query_cache(|| with_scan_cache(&root, &exts, || analyze_at_root(req, &root, ceiling)))
}

fn resolve_impact_root(path: &Path, ceiling: Option<&Path>) -> Result<PathBuf, String> {
    if vfs::is_unc_or_device_path(path) {
        return Err("access denied: network/UNC paths are not allowed".to_string());
    }
    if !vfs::exists(path) {
        return Err(format!("path does not exist: {}", path.display()));
    }
    let base = if let Some(ceil) = ceiling {
        validate_path_within_root(path, ceil)?
    } else {
        vfs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
    };
    let dir = if vfs::is_file(&base) {
        base.parent()
            .ok_or_else(|| format!("invalid file path `{}`", path.display()))?
            .to_path_buf()
    } else {
        base
    };
    if is_broad_directory(&dir) {
        return Err(format!(
            "refusing to scan broad directory `{}` (home directory or filesystem root); pass a project directory in `path`",
            plain_path(&dir)
        ));
    }
    Ok(dir)
}

#[derive(Debug, Clone)]
struct ResolvedFileInput {
    safe: PathBuf,
    rel: String,
    ranges: Option<Vec<(usize, usize)>>,
}

#[derive(Debug, Clone)]
struct TargetSeed {
    query_name: String,
    kind: &'static str,
    rel_path: Option<String>,
    start_line: Option<usize>,
    end_line: Option<usize>,
}

fn analyze_at_root(
    req: &ImpactRequest,
    root: &Path,
    ceiling: Option<&Path>,
) -> Result<ImpactResult, String> {
    let depth = req.depth.clamp(1, MAX_DEPTH);
    let max_results = req.max_results.clamp(1, 200);
    let mut notes = req.notes.clone();

    let mut symbol_inputs: Vec<String> = Vec::new();
    let mut removed_inputs: Vec<String> = Vec::new();
    let mut file_inputs: Vec<ResolvedFileInput> = Vec::new();
    let mut changed_files: Vec<String> = Vec::new();
    let mut changed_file_set: HashSet<String> = HashSet::new();

    let mut missing_paths: Vec<&str> = Vec::new();
    for inp in &req.inputs {
        match inp {
            ImpactInput::Symbol(s) => symbol_inputs.push(s.clone()),
            ImpactInput::Removed(s) => removed_inputs.push(s.clone()),
            ImpactInput::File { path, ranges } => {
                let candidate = root.join(path);
                let safe = match validate_path_within_root(&candidate, root) {
                    Ok(p) => p,
                    Err(_) if missing_within_root(Path::new(path), root) => {
                        if !missing_paths.contains(&path.as_str()) {
                            missing_paths.push(path);
                        }
                        continue;
                    }
                    Err(e) => {
                        notes.push(format!("skipped `{path}`: {e}"));
                        continue;
                    }
                };
                if let Some(ceil) = ceiling
                    && let Err(e) = validate_path_within_root(&safe, ceil)
                {
                    notes.push(format!("skipped `{path}`: {e}"));
                    continue;
                }
                if !vfs::is_file(&safe) {
                    notes.push(format!("skipped `{path}`: not a regular file"));
                    continue;
                }
                let rel = rel_path_slash(root, &safe);
                if changed_file_set.insert(rel.clone()) {
                    changed_files.push(rel.clone());
                }
                file_inputs.push(ResolvedFileInput {
                    safe,
                    rel,
                    ranges: ranges.clone(),
                });
            }
        }
    }

    if !missing_paths.is_empty() {
        const SHOWN: usize = 5;
        let more = missing_paths.len().saturating_sub(SHOWN);
        notes.push(format!(
            "{} file(s) not found under {}: {}{}{}",
            missing_paths.len(),
            plain_path(root),
            missing_paths
                .iter()
                .take(SHOWN)
                .copied()
                .collect::<Vec<_>>()
                .join(", "),
            if more > 0 {
                format!(" +{more} more")
            } else {
                String::new()
            },
            if req.from_diff {
                " (deleted, or diff made in another directory: set `path` there)"
            } else {
                ""
            }
        ));
    }

    if let Some(repo) = find_repo_root(root, ceiling)
        && repo != root
    {
        notes.push(format!(
            "searched `{}` only; callers elsewhere in the repository `{}` are not included (pass it as `path`)",
            plain_path(root),
            plain_path(&repo)
        ));
    }

    let has_file_inputs = !file_inputs.is_empty();
    let has_symbol_inputs = !symbol_inputs.is_empty();
    let mode = match (has_file_inputs, has_symbol_inputs) {
        (true, false) => {
            if req.from_diff {
                "diff"
            } else {
                "file"
            }
        }
        (false, true) => "symbol",
        (true, true) => "mixed",
        (false, false) => "diff",
    };

    // In mixed diffs (e.g., XML/Markdown docs alongside source code), skip config/doc files so
    // XML tags and shell variables do not starve actual code targets. Config-only diffs still run.
    if req.from_diff {
        let has_code_files = file_inputs.iter().any(|f| is_code_path(&f.safe));
        if has_code_files {
            let before = file_inputs.len();
            file_inputs.retain(|f| is_code_path(&f.safe));
            let skipped_non_code = before.saturating_sub(file_inputs.len());
            if skipped_non_code > 0 {
                notes.push(format!(
                    "skipped {skipped_non_code} config/doc file(s) in diff; pass a file path directly to analyze config keys"
                ));
            }
        }
    }

    const SEED_PARSE_BATCH: usize = 64;

    let mut seeds: Vec<TargetSeed> = Vec::new();
    let mut seen_seeds: HashSet<(String, Option<String>)> = HashSet::new();
    let mut changed_tests: Vec<ChangedTestRef> = Vec::new();
    let mut seen_changed_tests: HashSet<(String, String, usize)> = HashSet::new();

    for batch in file_inputs.chunks(SEED_PARSE_BATCH) {
        if cancelled() {
            break;
        }
        let parse_paths: Vec<PathBuf> = {
            let mut seen = HashSet::new();
            batch
                .iter()
                .filter(|f| for_path(&f.safe).is_some())
                .filter_map(|f| seen.insert(f.safe.clone()).then_some(f.safe.clone()))
                .collect()
        };
        let parsed_map: HashMap<PathBuf, crate::ir::FileFacts> =
            parse_files_parallel(&parse_paths, None)
                .into_iter()
                .map(|(p, _, facts)| (p, facts))
                .collect();

        for ResolvedFileInput { safe, rel, ranges } in batch {
            if for_path(safe).is_none() {
                notes.push(format!("unsupported language (no AST symbols): {rel}"));
                continue;
            }
            let Some(facts) = parsed_map.get(safe) else {
                notes.push(format!("could not parse file: {rel}"));
                continue;
            };
            let is_test_file = is_non_prod_path(Path::new(rel));
            let mut matched_any = false;

            for sym in &facts.symbols {
                if !span_matches_ranges(sym.span.start_line, sym.span.end_line, ranges.as_deref()) {
                    continue;
                }
                // Skip Rust `mod foo;` / `mod foo { ... }` declarations: file-level module
                // declarations are noise as impact targets, and edits inside `mod { ... }` hit the
                // inner functions directly.
                if is_module_decl(sym) {
                    continue;
                }
                // Container symbols indexed as Variable are skipped when the edit only touches
                // a nested function/symbol inside the container.
                if sym.kind == SymbolKind::Variable {
                    let inner: Vec<(usize, usize)> = facts
                        .symbols
                        .iter()
                        .filter(|other| {
                            other.span.start_line >= sym.span.start_line
                                && other.span.end_line <= sym.span.end_line
                                && (other.span.start_line, other.span.end_line)
                                    != (sym.span.start_line, sym.span.end_line)
                        })
                        .map(|other| (other.span.start_line, other.span.end_line))
                        .collect();
                    if !inner.is_empty()
                        && !span_has_uncovered_lines(
                            sym.span.start_line,
                            sym.span.end_line,
                            &inner,
                            ranges.as_deref(),
                        )
                    {
                        continue;
                    }
                }
                matched_any = true;
                let qname = symbol_qualified_name(sym);
                if sym.kind == SymbolKind::Test || is_test_file {
                    if seen_changed_tests.insert((rel.clone(), qname.clone(), sym.span.start_line))
                    {
                        changed_tests.push(ChangedTestRef {
                            path: rel.clone(),
                            name: qname,
                            start_line: sym.span.start_line,
                            end_line: sym.span.end_line,
                        });
                    }
                } else if seen_seeds.insert((qname.clone(), Some(rel.clone()))) {
                    seeds.push(TargetSeed {
                        query_name: qname,
                        kind: symbol_kind_str(sym.kind),
                        rel_path: Some(rel.clone()),
                        start_line: Some(sym.span.start_line),
                        end_line: Some(sym.span.end_line),
                    });
                }
            }

            if !is_test_file {
                for td in &facts.types {
                    let inner: Vec<(usize, usize)> = facts
                        .symbols
                        .iter()
                        .filter(|s| {
                            s.span.start_line >= td.span.start_line
                                && s.span.end_line <= td.span.end_line
                        })
                        .map(|s| (s.span.start_line, s.span.end_line))
                        .collect();
                    if !span_has_uncovered_lines(
                        td.span.start_line,
                        td.span.end_line,
                        &inner,
                        ranges.as_deref(),
                    ) {
                        continue;
                    }
                    matched_any = true;
                    if seen_seeds.insert((td.name.clone(), Some(rel.clone()))) {
                        seeds.push(TargetSeed {
                            query_name: td.name.clone(),
                            kind: type_kind_str(td.kind),
                            rel_path: Some(rel.clone()),
                            start_line: Some(td.span.start_line),
                            end_line: Some(td.span.end_line),
                        });
                    }
                }
            }

            // A bare deletion point (`end < start`) need not sit inside any symbol.
            if !matched_any
                && ranges
                    .as_ref()
                    .is_none_or(|r| r.iter().any(|&(start, end)| start <= end))
            {
                notes.push(format!("no parsed symbols in changed lines of {rel}"));
            }
        }
    }

    for name in removed_inputs {
        if seen_seeds.insert((name.clone(), None)) {
            seeds.push(TargetSeed {
                query_name: name,
                kind: "removed",
                rel_path: None,
                start_line: None,
                end_line: None,
            });
        }
    }
    for sym in symbol_inputs {
        if seen_seeds.insert((sym.clone(), None)) {
            seeds.push(TargetSeed {
                query_name: sym,
                kind: "symbol",
                rel_path: None,
                start_line: None,
                end_line: None,
            });
        }
    }

    // Prioritize callable functions/methods and types ahead of module-level variables/constants
    // so shell or env variables do not fill the target cap before code functions.
    seeds.sort_by_key(|s| s.kind == "variable");

    let total_found_targets = seeds.len();
    let truncated_targets = total_found_targets.saturating_sub(MAX_IMPACT_TARGETS);
    if truncated_targets > 0 {
        seeds.truncate(MAX_IMPACT_TARGETS);
        notes.push(format!(
            "target list capped at {MAX_IMPACT_TARGETS} ({truncated_targets} additional target(s) omitted)"
        ));
    }

    let exts = all_extensions();
    let hop1_pats: Vec<String> = seeds
        .iter()
        .flat_map(|s| patterns_for_target(&s.query_name))
        .collect();
    if !hop1_pats.is_empty() && !cancelled() {
        prescan_patterns(root, &hop1_pats, &exts)?;
    }

    let mut total_expansions = 0usize;
    let mut expansion_capped = false;
    // Callers beyond MAX_EXPAND_PER_HOP are not followed; the report must say so.
    let mut frontier_trimmed = false;
    let mut states: Vec<TargetBfsState> = Vec::with_capacity(seeds.len());
    let mut missing_symbols: Vec<String> = Vec::new();
    let mut ambiguous_errors: Vec<String> = Vec::new();
    // A lookup returns at most PER_LOOKUP_MAX_RESULTS calls; past the first hop that is silent.
    let mut hop_trimmed = false;
    let mut unsearched_files = 0usize;
    let mut failed_lookups: Vec<String> = Vec::new();

    for seed in seeds {
        if cancelled() {
            break;
        }
        let target_name = seed.query_name.clone();
        let removed = seed.kind == "removed";
        let outcome = match init_target_bfs(seed, root, &changed_file_set) {
            Ok(outcome) => outcome,
            Err(e) => {
                failed_lookups.push(format!("`{target_name}`: {e}"));
                continue;
            }
        };
        match outcome {
            TargetInitOutcome::Active(state) => {
                unsearched_files = unsearched_files.max(state.unsearched_files);
                if state.homonyms > 0 {
                    notes.push(format!(
                        "removed `{}`: {} definition(s) with this name remain; some callers may refer to them",
                        state.seed.query_name, state.homonyms
                    ));
                }
                if let Some(n) = state.lookup_total {
                    notes.push(format!(
                        "`{}`: {n} call sites found, the first {PER_LOOKUP_MAX_RESULTS} analyzed; direct and test counts are a lower bound",
                        state.seed.query_name
                    ));
                }
                states.push(*state);
            }
            TargetInitOutcome::Missing if removed => {
                notes.push(format!(
                    "removed `{target_name}`: nothing references it any more"
                ));
            }
            TargetInitOutcome::Missing => missing_symbols.push(target_name),
            TargetInitOutcome::AmbiguousGeneric(_) if removed => {
                notes.push(format!(
                    "removed `{target_name}`: generic name, callers not traced"
                ));
            }
            TargetInitOutcome::AmbiguousGeneric(msg) => ambiguous_errors.push(msg),
        }
    }

    for hop in 2..=depth {
        if cancelled() || states.iter().all(|s| s.frontier.is_empty()) {
            break;
        }
        let mut hop_tasks: Vec<(usize, String, String)> = Vec::new();
        for (idx, state) in states.iter_mut().enumerate() {
            let take_frontier = std::mem::take(&mut state.frontier);
            frontier_trimmed |= take_frontier.len() > MAX_EXPAND_PER_HOP;
            for (caller_sym, caller_path) in take_frontier.into_iter().take(MAX_EXPAND_PER_HOP) {
                if total_expansions >= MAX_TOTAL_EXPANSIONS {
                    expansion_capped = true;
                    break;
                }
                total_expansions += 1;
                hop_tasks.push((idx, caller_sym, caller_path));
            }
            if expansion_capped {
                break;
            }
        }
        if hop_tasks.is_empty() {
            break;
        }

        let hop_pats: Vec<String> = hop_tasks
            .iter()
            .flat_map(|(_, sym, _)| patterns_for_target(sym))
            .collect();
        if !hop_pats.is_empty() && !cancelled() {
            prescan_patterns(root, &hop_pats, &exts)?;
        }

        let mut hop_cache: HashMap<(String, String), ExploreResult> = HashMap::new();
        for (state_idx, caller_sym, caller_path) in hop_tasks {
            if cancelled() {
                break;
            }
            let cache_key = (caller_sym.clone(), caller_path.clone());
            if !hop_cache.contains_key(&cache_key) {
                let hop_query = if !caller_path.contains(char::is_whitespace) {
                    format!("{caller_path} {caller_sym}")
                } else {
                    caller_sym.clone()
                };
                match run_lookup(&hop_query, root) {
                    Ok(res) => {
                        hop_trimmed |= res.total_calls > res.calls.len() + res.test_calls.len();
                        unsearched_files = unsearched_files.max(res.truncated_files);
                        hop_cache.insert(cache_key.clone(), res);
                    }
                    Err(e) => failed_lookups.push(format!("`{caller_sym}`: {e}")),
                }
            }
            if let Some(res) = hop_cache.get(&cache_key) {
                apply_hop_calls(
                    &mut states[state_idx],
                    res,
                    hop,
                    depth,
                    &caller_sym,
                    &caller_path,
                    &changed_file_set,
                );
            }
        }
    }

    let mut target_impacts: Vec<TargetImpact> = Vec::with_capacity(states.len());
    let mut affected_map: HashMap<String, (usize, bool)> = HashMap::new();
    let mut outside_diff_callers = 0usize;
    for state in states {
        for c in state.prod_map.values() {
            let entry = affected_map
                .entry(c.path.clone())
                .or_insert((0, c.outside_diff));
            entry.0 += 1;
            entry.1 = entry.1 || c.outside_diff;
            outside_diff_callers += usize::from(c.outside_diff);
        }
        target_impacts.push(finalize_target_bfs(state, max_results));
    }

    if !failed_lookups.is_empty() {
        if target_impacts.is_empty() && changed_tests.is_empty() {
            return Err(failed_lookups.join("; "));
        }
        notes.extend(
            failed_lookups
                .iter()
                .map(|f| format!("lookup failed, counts are a lower bound: {f}")),
        );
    }
    if hop_trimmed {
        notes.push(format!(
            "a transitive lookup found more than {PER_LOOKUP_MAX_RESULTS} call sites; transitive callers are a lower bound"
        ));
    }
    if unsearched_files > 0 {
        notes.push(format!(
            "candidate file cap reached, {unsearched_files} file(s) not searched; counts are a lower bound"
        ));
    }

    if !missing_symbols.is_empty() {
        if target_impacts.is_empty() && changed_tests.is_empty() && ambiguous_errors.is_empty() {
            let joined = missing_symbols
                .iter()
                .map(|s| format!("`{s}`"))
                .collect::<Vec<_>>()
                .join(", ");
            return Err(format!("symbol not found: {joined}"));
        }
        for sym in missing_symbols {
            notes.push(format!("symbol not found: `{sym}`"));
        }
    }

    if !ambiguous_errors.is_empty() {
        if target_impacts.is_empty() && changed_tests.is_empty() {
            return Err(ambiguous_errors.join("; "));
        }
        notes.extend(ambiguous_errors);
    }

    if expansion_capped {
        notes.push(format!(
            "transitive expansion capped at {MAX_TOTAL_EXPANSIONS} hops to keep query bounded"
        ));
    }
    if frontier_trimmed {
        notes.push(format!(
            "only the first {MAX_EXPAND_PER_HOP} callers per hop were followed; transitive callers are a lower bound"
        ));
    }

    let total_direct_callers: usize = target_impacts.iter().map(|t| t.total_direct).sum();
    let total_transitive_callers: usize = target_impacts.iter().map(|t| t.total_transitive).sum();
    let total_tests: usize = target_impacts.iter().map(|t| t.total_tests).sum();
    let targets_without_nearby_tests: Vec<String> = target_impacts
        .iter()
        .filter(|t| t.total_tests == 0 && t.kind != "variable")
        .map(|t| t.target.clone())
        .collect();

    let mut affected_files: Vec<AffectedFile> = affected_map
        .into_iter()
        .map(|(path, (callers, outside_diff))| AffectedFile {
            path,
            callers,
            outside_diff,
        })
        .collect();
    affected_files.sort_by(|a, b| {
        b.outside_diff
            .cmp(&a.outside_diff)
            .then(b.callers.cmp(&a.callers))
            .then(a.path.cmp(&b.path))
    });

    let total_callers = total_direct_callers + total_transitive_callers;
    let blast_radius = if affected_files.len() > 8
        || total_callers > 20
        || expansion_capped
        || frontier_trimmed
        || hop_trimmed
    {
        "high"
    } else if affected_files.len() > 2 || total_callers > 5 {
        "medium"
    } else {
        "low"
    };

    Ok(ImpactResult {
        query: req.raw_query.clone(),
        mode,
        depth,
        requested_depth: req.requested_depth.filter(|&rd| rd > depth),
        blast_radius,
        total_targets: target_impacts.len(),
        truncated_targets,
        total_direct_callers,
        total_transitive_callers,
        total_tests,
        outside_diff_callers,
        targets_without_nearby_tests,
        changed_files,
        changed_tests,
        affected_files,
        targets: target_impacts,
        notes,
    })
}

struct TargetBfsState {
    seed: TargetSeed,
    prod_map: HashMap<(String, usize, String), CallerRef>,
    test_map: HashMap<(String, usize, String), TestRef>,
    /// Callers already queued, by name and file: same-named functions elsewhere are others.
    visited: HashSet<(String, String)>,
    frontier: Vec<(String, String)>,
    /// Call sites the first lookup found when it returned fewer (the lookup caps its results).
    lookup_total: Option<usize>,
    unsearched_files: usize,
    /// Definitions still carrying the name of a removed target.
    homonyms: usize,
}

enum TargetInitOutcome {
    Active(Box<TargetBfsState>),
    Missing,
    AmbiguousGeneric(String),
}

fn patterns_for_target(query_name: &str) -> Vec<String> {
    if let Some((owner, sym)) = query_name.split_once('.')
        && !sym.contains('.')
    {
        vec![
            format!(r"(?-u)\b{}\b", regex_escape(owner)),
            ident_boundary_pattern(sym),
        ]
    } else {
        vec![ident_boundary_pattern(query_name)]
    }
}

fn init_target_bfs(
    mut seed: TargetSeed,
    root: &Path,
    changed_file_set: &HashSet<String>,
) -> Result<TargetInitOutcome, String> {
    let known_rel = seed.rel_path.clone();
    let hop1_query = match known_rel.as_deref() {
        Some(rel) if !rel.contains(char::is_whitespace) => format!("{rel} {}", seed.query_name),
        _ => seed.query_name.clone(),
    };
    let hop1 = run_lookup(&hop1_query, root)?;

    if known_rel.is_none()
        && hop1.defs.is_empty()
        && hop1.types.is_empty()
        && hop1.calls.is_empty()
        && hop1.test_calls.is_empty()
    {
        return Ok(TargetInitOutcome::Missing);
    }

    let is_generic_bare = known_rel.is_none()
        && !seed.query_name.contains('.')
        && GENERIC_BARE_NAMES.contains(&seed.query_name.as_str());

    if is_generic_bare
        && (hop1.defs.iter().any(|d| d.owner_type.is_some())
            || (hop1.defs.is_empty()
                && hop1.types.is_empty()
                && (!hop1.calls.is_empty() || !hop1.test_calls.is_empty())))
    {
        let mut examples: Vec<String> = Vec::new();
        for d in &hop1.defs {
            let q = match d.owner_type.as_deref() {
                Some(o) => format!("{o}.{}", d.name),
                None => d.name.clone(),
            };
            if !examples.contains(&q) {
                examples.push(q);
            }
            if examples.len() >= 4 {
                break;
            }
        }
        let msg = if examples.is_empty() {
            format!(
                "ambiguous bare generic name `{}` — qualify as `Type.{}` for accurate impact",
                seed.query_name, seed.query_name
            )
        } else {
            format!(
                "ambiguous bare generic name `{}` — qualify as `Type.{}` (matched: {})",
                seed.query_name,
                seed.query_name,
                examples.join(", ")
            )
        };
        return Ok(TargetInitOutcome::AmbiguousGeneric(msg));
    }

    let target_langs: Vec<LangId> = if let Some(ref rel) = known_rel {
        path_lang(rel).into_iter().collect()
    } else {
        let mut langs = Vec::new();
        for p in hop1
            .defs
            .iter()
            .map(|d| d.path.as_str())
            .chain(hop1.types.iter().map(|t| t.path.as_str()))
        {
            if let Some(l) = path_lang(p)
                && !langs.contains(&l)
            {
                langs.push(l);
            }
        }
        langs
    };

    // A removed definition has no location: a survivor of the same name is some other symbol.
    let removed = seed.kind == "removed";
    let homonyms = if removed {
        hop1.defs.len() + hop1.types.len()
    } else {
        0
    };

    if known_rel.is_none() && !is_generic_bare && !removed {
        if hop1.types.len() == 1
            && let Some(t) = hop1.types.first()
        {
            seed.rel_path = Some(t.path.clone());
            seed.start_line = Some(t.start_line);
            seed.end_line = Some(t.end_line);
            seed.kind = t.kind;
        } else if let Some(t) = hop1.types.first() {
            seed.kind = t.kind;
        } else if hop1.defs.len() == 1
            && let Some(d) = hop1.defs.first()
        {
            seed.rel_path = Some(d.path.clone());
            seed.start_line = Some(d.start_line);
            seed.end_line = Some(d.end_line);
            seed.kind = d.kind;
        } else if let Some(d) = hop1.defs.first() {
            seed.kind = d.kind;
        }
    }

    let is_type_target = matches!(
        seed.kind,
        "class" | "interface" | "struct" | "trait" | "enum" | "type_alias"
    );

    let mut prod_map: HashMap<(String, usize, String), CallerRef> = HashMap::new();
    let mut test_map: HashMap<(String, usize, String), TestRef> = HashMap::new();
    let mut visited: HashSet<(String, String)> = HashSet::new();
    visited.insert((
        seed.query_name.clone(),
        seed.rel_path.clone().unwrap_or_default(),
    ));
    let unsearched_files = hop1.truncated_files;
    let mut frontier: Vec<(String, String)> = Vec::new();
    let lookup_total =
        (hop1.total_calls > hop1.calls.len() + hop1.test_calls.len()).then_some(hop1.total_calls);

    for c in hop1.calls.into_iter().chain(hop1.test_calls) {
        if is_inside_seed(&seed, &c.path, c.line) {
            continue;
        }
        if !caller_lang_compatible(&c.path, &target_langs) {
            continue;
        }
        let key = (c.path.clone(), c.line, c.enclosing.clone());
        if c.is_test {
            test_map.entry(key).or_insert_with(|| TestRef {
                path: c.path,
                line: c.line,
                enclosing: c.enclosing,
                depth: 1,
                via: None,
                confidence: c.confidence,
                snippet: c.snippet,
            });
        } else {
            let outside_diff = !changed_file_set.is_empty() && !changed_file_set.contains(&c.path);
            let passive_type_mention =
                is_type_target && matches!(c.reason.as_str(), "return" | "param" | "local");
            let can_expand = !passive_type_mention
                && is_expandable_caller(&c.enclosing, c.confidence)
                && visited.insert((c.enclosing.clone(), c.path.clone()));
            if can_expand {
                frontier.push((c.enclosing.clone(), c.path.clone()));
            }
            prod_map.entry(key).or_insert_with(|| CallerRef {
                path: c.path,
                line: c.line,
                enclosing: c.enclosing,
                depth: 1,
                via: None,
                confidence: c.confidence,
                reason: c.reason,
                snippet: c.snippet,
                outside_diff,
            });
        }
    }

    Ok(TargetInitOutcome::Active(Box::new(TargetBfsState {
        seed,
        prod_map,
        test_map,
        visited,
        frontier,
        lookup_total,
        unsearched_files,
        homonyms,
    })))
}

fn apply_hop_calls(
    state: &mut TargetBfsState,
    res: &ExploreResult,
    hop: usize,
    max_depth: usize,
    caller_sym: &str,
    caller_path: &str,
    changed_file_set: &HashSet<String>,
) {
    let hop_langs: Vec<LangId> = path_lang(caller_path).into_iter().collect();
    for c2 in res.calls.iter().chain(res.test_calls.iter()) {
        if c2.enclosing == caller_sym && c2.path == caller_path {
            continue;
        }
        if is_inside_seed(&state.seed, &c2.path, c2.line) {
            continue;
        }
        if !caller_lang_compatible(&c2.path, &hop_langs) {
            continue;
        }
        let key = (c2.path.clone(), c2.line, c2.enclosing.clone());
        if c2.is_test {
            state.test_map.entry(key).or_insert_with(|| TestRef {
                path: c2.path.clone(),
                line: c2.line,
                enclosing: c2.enclosing.clone(),
                depth: hop,
                via: Some(caller_sym.to_string()),
                confidence: c2.confidence,
                snippet: c2.snippet.clone(),
            });
        } else {
            let outside_diff = !changed_file_set.is_empty() && !changed_file_set.contains(&c2.path);
            let can_expand = hop < max_depth
                && is_expandable_caller(&c2.enclosing, c2.confidence)
                && state
                    .visited
                    .insert((c2.enclosing.clone(), c2.path.clone()));
            if can_expand {
                state.frontier.push((c2.enclosing.clone(), c2.path.clone()));
            }
            state.prod_map.entry(key).or_insert_with(|| CallerRef {
                path: c2.path.clone(),
                line: c2.line,
                enclosing: c2.enclosing.clone(),
                depth: hop,
                via: Some(caller_sym.to_string()),
                confidence: c2.confidence,
                reason: c2.reason.clone(),
                snippet: c2.snippet.clone(),
                outside_diff,
            });
        }
    }
}

fn finalize_target_bfs(state: TargetBfsState, max_results: usize) -> TargetImpact {
    let mut direct_callers: Vec<CallerRef> = Vec::new();
    let mut transitive_callers: Vec<CallerRef> = Vec::new();
    for caller in state.prod_map.into_values() {
        if caller.depth <= 1 {
            direct_callers.push(caller);
        } else {
            transitive_callers.push(caller);
        }
    }
    direct_callers.sort_by(|a, b| {
        b.outside_diff
            .cmp(&a.outside_diff)
            .then(a.path.cmp(&b.path))
            .then(a.line.cmp(&b.line))
            .then(a.enclosing.cmp(&b.enclosing))
    });
    transitive_callers.sort_by(|a, b| {
        a.depth
            .cmp(&b.depth)
            .then(b.outside_diff.cmp(&a.outside_diff))
            .then(a.path.cmp(&b.path))
            .then(a.line.cmp(&b.line))
            .then(a.enclosing.cmp(&b.enclosing))
    });

    let mut tests: Vec<TestRef> = state.test_map.into_values().collect();
    tests.sort_by(|a, b| {
        a.depth
            .cmp(&b.depth)
            .then(a.path.cmp(&b.path))
            .then(a.line.cmp(&b.line))
            .then(a.enclosing.cmp(&b.enclosing))
    });

    let total_direct = direct_callers.len();
    let total_transitive = transitive_callers.len();
    let total_tests = tests.len();

    direct_callers.truncate(max_results);
    transitive_callers.truncate(max_results);
    tests.truncate(max_results);

    TargetImpact {
        target: state.seed.query_name,
        kind: state.seed.kind,
        path: state.seed.rel_path,
        start_line: state.seed.start_line,
        end_line: state.seed.end_line,
        total_direct,
        total_transitive,
        total_tests,
        direct_callers,
        transitive_callers,
        tests,
    }
}

fn path_lang(path: &str) -> Option<LangId> {
    for_path(Path::new(path)).map(|l| l.id())
}

fn caller_lang_compatible(caller_path: &str, target_langs: &[LangId]) -> bool {
    if target_langs.is_empty() {
        return true;
    }
    let Some(cl) = path_lang(caller_path) else {
        return true;
    };
    target_langs.iter().any(|&tl| cl.can_call(tl))
}

fn is_module_decl(sym: &SymbolDef) -> bool {
    sym.kind == SymbolKind::Variable && sym.signature.split_whitespace().take(3).any(|w| w == "mod")
}

fn run_lookup(query: &str, root: &Path) -> Result<ExploreResult, String> {
    let req = ExploreRequest {
        query: query.to_string(),
        path: root.to_path_buf(),
        max_results: PER_LOOKUP_MAX_RESULTS,
        include_source: false,
    };
    explore_in_root(&req)
}

fn is_inside_seed(seed: &TargetSeed, path: &str, line: usize) -> bool {
    let Some(seed_path) = seed.rel_path.as_deref() else {
        return false;
    };
    let (Some(start), Some(end)) = (seed.start_line, seed.end_line) else {
        return false;
    };
    seed_path == path && start <= line && line <= end
}

fn is_expandable_caller(enclosing: &str, confidence: &str) -> bool {
    if confidence == "possible"
        || enclosing.is_empty()
        || enclosing == "<top-level>"
        || enclosing.contains(char::is_whitespace)
    {
        return false;
    }
    let bare = enclosing.rsplit('.').next().unwrap_or(enclosing);
    !GENERIC_BARE_NAMES.contains(&bare)
}

fn span_matches_ranges(start: usize, end: usize, ranges: Option<&[(usize, usize)]>) -> bool {
    match ranges {
        None => true,
        Some(rs) => rs.iter().any(|&(a, b)| start <= b && a <= end),
    }
}

fn span_has_uncovered_lines(
    outer_start: usize,
    outer_end: usize,
    inner_spans: &[(usize, usize)],
    ranges: Option<&[(usize, usize)]>,
) -> bool {
    let covered_ranges = merge_ranges(inner_spans.to_vec());

    match ranges {
        None => covered_ranges.is_empty(),
        Some(rs) => rs.iter().any(|&(a, b)| {
            if outer_start > b || a > outer_end {
                return false;
            }
            let lo = a.max(outer_start);
            let hi = b.min(outer_end);
            if lo > hi {
                return !covered_ranges.iter().any(|&(cs, ce)| cs <= hi && ce >= lo);
            }
            range_has_uncovered_line(lo, hi, &covered_ranges)
        }),
    }
}

fn range_has_uncovered_line(lo: usize, hi: usize, covered: &[(usize, usize)]) -> bool {
    let mut cur = lo;
    for &(cs, ce) in covered {
        if ce < cur {
            continue;
        }
        if cs > cur {
            return true;
        }
        cur = ce.saturating_add(1);
        if cur > hi {
            return false;
        }
    }
    cur <= hi
}

fn symbol_qualified_name(sym: &SymbolDef) -> String {
    match sym.owner_type.as_deref() {
        Some(owner) => format!("{owner}.{}", sym.name),
        None => sym.name.clone(),
    }
}

fn symbol_kind_str(kind: SymbolKind) -> &'static str {
    match kind {
        SymbolKind::Method => "method",
        SymbolKind::Function => "function",
        SymbolKind::Constructor => "constructor",
        SymbolKind::Test => "test",
        SymbolKind::Variable => "variable",
    }
}

fn type_kind_str(kind: TypeKind) -> &'static str {
    match kind {
        TypeKind::Class => "class",
        TypeKind::Interface => "interface",
        TypeKind::Struct => "struct",
        TypeKind::Trait => "trait",
        TypeKind::Enum => "enum",
        TypeKind::TypeAlias => "type_alias",
    }
}

fn rel_path_slash(root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let s = rel.display().to_string();
    if cfg!(windows) {
        s.replace('\\', "/")
    } else {
        s
    }
}

impl ImpactResult {
    pub fn format_text(&self) -> String {
        self.format_text_with_options(true)
    }

    pub fn format_text_with_options(&self, include_source: bool) -> String {
        let mut out = String::new();
        let target_label = if self.targets.len() == 1 {
            self.targets[0].target.clone()
        } else if !self.changed_files.is_empty() {
            format!("{} file(s)", self.changed_files.len())
        } else {
            format!("{} target(s)", self.total_targets)
        };

        let depth_desc = match self.requested_depth {
            Some(req) => format!("depth={}, clamped from {req}", self.depth),
            None => format!("depth={}", self.depth),
        };
        let _ = writeln!(
            out,
            "# Impact: {target_label} ({}, {depth_desc}) — blast radius: {}",
            self.mode, self.blast_radius
        );
        let _ = writeln!(
            out,
            "- Targets: {} | Direct callers: {} | Transitive callers: {} | Tests: {} | Outside diff: {} | No nearby tests: {}",
            self.total_targets,
            self.total_direct_callers,
            self.total_transitive_callers,
            self.total_tests,
            self.outside_diff_callers,
            self.targets_without_nearby_tests.len()
        );

        if !self.targets_without_nearby_tests.is_empty() {
            let _ = writeln!(out, "\n## No Nearby Tests (depth <= {})", self.depth);
            for t in &self.targets_without_nearby_tests {
                let _ = writeln!(
                    out,
                    "- `{t}` (no static test callers within depth {})",
                    self.depth
                );
            }
        }

        let single_target = self.targets.len() == 1;
        let compact_caps = if self.targets.len() > 3 {
            Some((8usize, 6usize, 5usize))
        } else {
            None
        };

        for t in &self.targets {
            let loc = match (&t.path, t.start_line, t.end_line) {
                (Some(p), Some(s), Some(e)) => format!(" ({p}:{s}-{e})"),
                (Some(p), _, _) => format!(" ({p})"),
                _ => String::new(),
            };
            let _ = writeln!(
                out,
                "\n## Target: `{}` [{}]{loc} — {} direct, {} transitive, {} test(s)",
                t.target, t.kind, t.total_direct, t.total_transitive, t.total_tests
            );

            if !t.direct_callers.is_empty() {
                let _ = writeln!(out, "### Direct callers");
                let cap = compact_caps.map_or(t.direct_callers.len(), |(d, _, _)| d);
                let shown = &t.direct_callers[..t.direct_callers.len().min(cap)];
                for c in shown {
                    let tag = if c.outside_diff {
                        " [outside diff]"
                    } else {
                        ""
                    };
                    if single_target && include_source {
                        let _ = writeln!(
                            out,
                            "- `{}`:{} in `{}` [{}: {}]{tag}\n  {}",
                            c.path, c.line, c.enclosing, c.confidence, c.reason, c.snippet
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "- `{}`:{} in `{}` [{}: {}]{tag}",
                            c.path, c.line, c.enclosing, c.confidence, c.reason
                        );
                    }
                }
                if t.total_direct > shown.len() {
                    let _ = writeln!(
                        out,
                        "- ... ({} more direct caller(s) truncated)",
                        t.total_direct - shown.len()
                    );
                }
            }

            if !t.transitive_callers.is_empty() {
                let _ = writeln!(out, "### Transitive callers");
                let cap = compact_caps.map_or(t.transitive_callers.len(), |(_, tr, _)| tr);
                let shown = &t.transitive_callers[..t.transitive_callers.len().min(cap)];
                for c in shown {
                    let tag = if c.outside_diff {
                        " [outside diff]"
                    } else {
                        ""
                    };
                    let via = c.via.as_deref().unwrap_or("?");
                    let _ = writeln!(
                        out,
                        "- `{}`:{} in `{}` (depth {} via `{via}`) [{}: {}]{tag}",
                        c.path, c.line, c.enclosing, c.depth, c.confidence, c.reason
                    );
                }
                if t.total_transitive > shown.len() {
                    let _ = writeln!(
                        out,
                        "- ... ({} more transitive caller(s) truncated)",
                        t.total_transitive - shown.len()
                    );
                }
            }

            if !t.tests.is_empty() {
                let _ = writeln!(out, "### Tests");
                let cap = compact_caps.map_or(t.tests.len(), |(_, _, ts)| ts);
                let shown = &t.tests[..t.tests.len().min(cap)];
                for tc in shown {
                    let hop_info = match &tc.via {
                        Some(v) => format!("depth {} via `{v}`", tc.depth),
                        None => "direct".to_string(),
                    };
                    let _ = writeln!(
                        out,
                        "- `{}`:{} in `{}` ({hop_info}, {})",
                        tc.path, tc.line, tc.enclosing, tc.confidence
                    );
                }
                if t.total_tests > shown.len() {
                    let _ = writeln!(
                        out,
                        "- ... ({} more test(s) truncated)",
                        t.total_tests - shown.len()
                    );
                }
            }
        }

        if !self.changed_tests.is_empty() {
            let _ = writeln!(out, "\n## Changed Tests");
            // A diff touching many test files would otherwise dominate the whole report.
            for ct in self.changed_tests.iter().take(MAX_CHANGED_TESTS_SHOWN) {
                let _ = writeln!(
                    out,
                    "- `{}`:{}-{} `{}`",
                    ct.path, ct.start_line, ct.end_line, ct.name
                );
            }
            if self.changed_tests.len() > MAX_CHANGED_TESTS_SHOWN {
                let _ = writeln!(
                    out,
                    "- ... ({} more changed test(s) omitted)",
                    self.changed_tests.len() - MAX_CHANGED_TESTS_SHOWN
                );
            }
        }

        if !self.affected_files.is_empty() {
            let hdr = if self.changed_files.is_empty() {
                "## Affected Files"
            } else if self.mode == "diff" {
                "## Affected Files Outside Diff"
            } else {
                "## Affected Files Outside Target"
            };
            let shown: Vec<&AffectedFile> = if self.changed_files.is_empty() {
                self.affected_files.iter().collect()
            } else {
                self.affected_files
                    .iter()
                    .filter(|f| f.outside_diff)
                    .collect()
            };
            if !shown.is_empty() {
                let _ = writeln!(out, "\n{hdr}");
                for f in shown.iter().take(25) {
                    let _ = writeln!(out, "- `{}` ({} caller(s))", f.path, f.callers);
                }
                if shown.len() > 25 {
                    let _ = writeln!(out, "- ... ({} more file(s))", shown.len() - 25);
                }
            }
        }

        if !self.notes.is_empty() {
            let _ = writeln!(out, "\n## Notes");
            for n in &self.notes {
                let _ = writeln!(out, "- {n}");
            }
        }

        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_unified_diff_tracks_hunk_lines_without_context_bleed() {
        let diff = "\
diff --git a/src/foo.rs b/src/foo.rs
index 1111111..2222222 100644
--- a/src/foo.rs
+++ b/src/foo.rs
@@ -10,7 +10,8 @@ fn untouched_before() {
     let a = 1;
     let b = 2;
     let c = 3;
+    let added = 4;
-    let removed = 5;
     let d = 6;
     let e = 7;
 }
diff --git a/src/old.rs b/src/old.rs
deleted file mode 100644
--- a/src/old.rs
+++ /dev/null
@@ -1,2 +0,0 @@
-fn gone() {}
";
        let (inputs, notes) = parse_unified_diff(diff);
        assert_eq!(
            inputs,
            vec![
                ImpactInput::File {
                    path: "src/foo.rs".to_string(),
                    ranges: Some(vec![(13, 14)]),
                },
                // The deleted file's definitions are traced by name: its callers break.
                ImpactInput::Removed("gone".to_string()),
            ]
        );
        assert_eq!(notes, vec!["deleted file skipped: src/old.rs"]);
    }

    #[test]
    fn parse_unified_diff_handles_dash_lines_inside_hunk() {
        let diff = "\
--- a/a.rs
+++ b/a.rs
@@ -5,3 +5,2 @@
 keep()
--- comment_removed()
 keep2()
";
        let (inputs, notes) = parse_unified_diff(diff);
        assert!(notes.is_empty());
        assert_eq!(
            inputs,
            vec![ImpactInput::File {
                path: "a.rs".to_string(),
                ranges: Some(vec![(6, 6)]),
            }]
        );
    }

    #[test]
    fn diff_paths_are_unquoted_and_side_prefixes_stripped() {
        let paths = |diff: &str| -> Vec<String> {
            parse_unified_diff(diff)
                .0
                .into_iter()
                .filter_map(|i| match i {
                    ImpactInput::File { path, .. } => Some(path),
                    _ => None,
                })
                .collect()
        };
        let one = "@@ -1 +1 @@\n-a\n+b\n";
        for (header, want) in [
            (
                "diff --git \"a/\\303\\251.rs\" \"b/\\303\\251.rs\"\n--- \"a/\\303\\251.rs\"\n+++ \"b/\\303\\251.rs\"\n",
                "\u{e9}.rs",
            ),
            ("diff --git i/x.rs w/x.rs\n--- i/x.rs\n+++ w/x.rs\n", "x.rs"),
            (
                "diff --git b/my f.rs b/my f.rs\n--- b/my f.rs\n+++ b/my f.rs\n",
                "b/my f.rs",
            ),
            (
                "diff --git b/x.rs b/x.rs\n--- /dev/null\n+++ b/x.rs\n",
                "b/x.rs",
            ),
            (
                "diff --git c/x.rs c/y.rs\n--- c/x.rs\n+++ c/y.rs\n",
                "c/y.rs",
            ),
        ] {
            assert_eq!(paths(&format!("{header}{one}")), [want], "{header}");
        }
    }

    #[test]
    fn deleted_definitions_do_not_mark_neighbours_and_prose_defines_nothing() {
        let ranges = |diff: &str| parse_unified_diff(diff).0;
        let file = |path: &str, r: (usize, usize)| ImpactInput::File {
            path: path.to_string(),
            ranges: Some(vec![r]),
        };
        assert_eq!(
            ranges("--- a/x.rs\n+++ b/x.rs\n@@ -1,3 +1,2 @@\n a\n-fn gone() {}\n b\n"),
            [
                file("x.rs", (2, 1)),
                ImpactInput::Removed("gone".to_string())
            ]
        );
        // `-U0`: `+1,0` is the line before the deletion.
        assert_eq!(
            ranges("--- a/x.rs\n+++ b/x.rs\n@@ -2 +1,0 @@\n-    x();\n"),
            [file("x.rs", (2, 2))]
        );
        assert_eq!(
            ranges("--- a/R.md\n+++ b/R.md\n@@ -1 +1 @@\n-The class beta is.\n+x\n"),
            [file("R.md", (1, 1))]
        );
        for (line, name) in [
            ("pub(crate) async fn a() {", Some("a")),
            ("func (r *T) Run() error {", Some("Run")),
            ("enum class Color {", Some("Color")),
            ("def self.build", Some("build")),
            ("app.get('/', function(req, res) {", None),
            ("self.fun = make()", None),
            ("The class beta is the entry point.", None),
            ("@objc func tapped() {", Some("tapped")),
            ("@Test(timeout = 1) fun slow() {", Some("slow")),
            ("public @interface Ann {", Some("Ann")),
            ("mutating func push() {", Some("push")),
            ("pub extern \"C-unwind\" fn cb() {", Some("cb")),
            (
                "template <typename T = vector<int>> class Vec {",
                Some("Vec"),
            ),
            ("private[pkg] def run() = {", Some("run")),
            ("function &ref() {", Some("ref")),
            ("@property", None),
        ] {
            assert_eq!(defined_name(line).as_deref(), name, "{line}");
        }
    }

    #[test]
    fn parse_impact_query_handles_bare_depth_and_ranges() {
        assert!(!is_impact_query("impact"));
        assert!(!is_impact_query("  impact  "));
        assert!(is_impact_query("impact foo"));

        let tmp = std::env::temp_dir();
        let parsed =
            parse_impact_query("impact depth=9 Foo.bar src/main.rs:10-20,30", &tmp, None).unwrap();
        assert_eq!(parsed.depth, 3);
        assert_eq!(parsed.requested_depth, Some(9));
        assert!(!parsed.from_diff);
        assert_eq!(parsed.notes, vec!["depth clamped from 9 to max 3"]);
        assert_eq!(
            parsed.inputs,
            vec![
                ImpactInput::Symbol("Foo.bar".to_string()),
                ImpactInput::File {
                    path: "src/main.rs".to_string(),
                    ranges: Some(vec![(10, 20), (30, 30)]),
                },
            ]
        );
    }

    #[test]
    fn plain_path_drops_the_windows_verbatim_prefix_only() {
        let p = |s: &str| plain_path(Path::new(s));
        assert_eq!(p(r"\\?\C:\work\proj"), r"C:\work\proj");
        assert_eq!(p(r"\\?\UNC\srv\share"), r"\\?\UNC\srv\share");
        assert_eq!(p("/home/me/proj"), "/home/me/proj");
        assert_eq!(p(r"C:\work"), r"C:\work");
    }

    #[test]
    fn diff_files_in_utf16_or_with_a_bom_are_read() {
        let diff = "diff --git a/x.rs b/x.rs\n--- a/x.rs\n+++ b/x.rs\n@@ -1 +1 @@\n-a\n+b\n";
        let mut le = vec![0xFF, 0xFE];
        le.extend(diff.encode_utf16().flat_map(u16::to_le_bytes));
        let mut be = vec![0xFE, 0xFF];
        be.extend(diff.encode_utf16().flat_map(u16::to_be_bytes));
        let mut u8bom = vec![0xEF, 0xBB, 0xBF];
        u8bom.extend(diff.bytes());
        for bytes in [le, be, u8bom, diff.as_bytes().to_vec()] {
            let text = decode_diff_bytes(bytes);
            assert_eq!(text, diff);
            let (inputs, _) = diff_inputs(&text, "t").expect("a diff");
            assert_eq!(inputs.len(), 1);
        }
        // A BOM that reached the text some other way (stdin) is dropped as well.
        assert!(diff_inputs(&format!("\u{feff}{diff}"), "t").is_ok());
    }

    #[test]
    fn diff_token_is_not_a_range_and_svn_nonexistent_means_deleted() {
        let tmp = std::env::temp_dir();
        let err = parse_impact_query("impact diff:C:\\nope.diff", &tmp, None).unwrap_err();
        assert!(err.contains("does not exist"), "{err}");
        assert_eq!(
            normalize_diff_header_path("src/x.rs\t(nonexistent)", true),
            None
        );
        assert_eq!(
            normalize_diff_header_path("src/x.rs\t(working copy)", true).as_deref(),
            Some("src/x.rs")
        );
    }

    #[test]
    fn parse_impact_query_returns_usage_hint_on_help_and_invalid_queries() {
        let tmp = std::env::temp_dir();
        for q in [
            "impact help",
            "impact ?",
            "impact --depth 3 Foo",
            "impact depth=0 Foo",
            "impact depth=2",
        ] {
            let err = parse_impact_query(q, &tmp, None).expect_err(q);
            assert!(
                err.contains("Usage: `impact [depth=1..3]"),
                "expected usage hint for `{q}`, got: {err}"
            );
        }
    }
}
