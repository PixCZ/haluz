use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use serde::Serialize;

use crate::ir::{FieldDef, LangId, Span, SymbolDef, SymbolKind, TypeKind, eq_ignore_case};
use crate::lang::{all_extensions, for_path, parse_file, parse_files_parallel};
use crate::resolve::{
    CallResult, CalleeDef, DefResult, ExploreRequest, ExploreResult, UNKNOWN_RECEIVER,
    explore_in_root, find_repo_root, ident_boundary_pattern, is_broad_directory,
    own_function_shadows, plain_path, resolve_callees, with_overload_misses, with_removed_defs,
};
use crate::sandbox::{missing_within_root, validate_path_within_root};
use crate::search::{
    cancelled, find_candidate_files, is_non_prod_path, mentioned_words, prescan_patterns,
    with_scan_cache, word_pattern,
};
use crate::vfs;

mod diff;
mod format;
mod overloads;
mod verdict;

use diff::{
    At, Compared, FileDiff, Label, OldSpan, Shape, body_opener, compare_file, is_code_path,
    old_side, pair_across, removed_in_hunks,
};
pub use diff::{ChangeLine, DiffDetail, parse_unified_diff};
use overloads::{
    Arity, Contract, Overloads, arity_of, constructs, ctor_named_apart, declared_arities,
    overloaded, unchanged,
};
use verdict::{Judged, Origin, Use};

pub const DEFAULT_DEPTH: usize = 2;
pub const MAX_DEPTH: usize = 3;
const MAX_IMPACT_TARGETS: usize = 20;
const MAX_EXPAND_PER_HOP: usize = 15;
const MAX_TOTAL_EXPANSIONS: usize = 40;
const PER_LOOKUP_MAX_RESULTS: usize = 50;
const MAX_CHANGED_TESTS_SHOWN: usize = 25;
/// Omitted target names the JSON answer lists.
const MAX_OMITTED_LISTED: usize = 200;
/// Changed lines a target shows, by risk: a removed or re-declared definition's old declaration
/// is what its callers are judged by, a body change needs less, and an added definition is its
/// source, one query away.
const CHANGE_LINES_RISKY: usize = 12;
const CHANGE_LINES_BODY: usize = 8;
/// Changed lines in the whole answer: a big diff stays an overview.
const CHANGE_LINES_TOTAL: usize = 80;
/// For targets named with their diff: the whole change, up to this per target and in all.
const FOCUS_LINES: usize = 200;
const FOCUS_TOTAL: usize = 1000;
/// Starts the note on a capped target list; the text answer lists the omitted targets instead.
const TARGET_CAP_NOTE: &str = "target list capped at";
/// The reason of a removed definition's mention that no lookup resolved.
const UNRESOLVED_MENTION: &str = "mention not resolved";
/// A Go value that may be converted to an interface whose implementors broke.
const MAY_CONVERT: &str = "may pass an implementor to the interface";
/// Functions taking a changed Go interface whose callers get listed.
const MAX_IFACE_TAKERS: usize = 8;
/// A retyped member's literal key whose value type a parse does not tell: listed, not marked.
const VALUE_UNREAD: &str = "literal key, value type not read";
/// Breaking call sites past which a change's blast radius is high: a handful can be fixed by
/// hand in one sitting, more is a migration.
const BREAKING_HIGH: usize = 5;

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
    File {
        path: String,
        ranges: Option<Vec<(usize, usize)>>,
    },
    /// What a diff's lines say beyond their places: tells added, signature and body changes apart.
    Diff(Box<DiffDetail>),
    /// A target given with a diff: only the diff's targets it names, or whose lines overlap its
    /// `ranges` in the file `name`, are analyzed.
    Focus {
        name: String,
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
    /// Empty, and left out, without source.
    #[serde(skip_serializing_if = "String::is_empty")]
    pub snippet: String,
    pub outside_diff: bool,
    /// A direct caller of a removed or re-declared target on a line the diff left alone.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub breaking: bool,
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
    #[serde(skip_serializing_if = "String::is_empty")]
    pub snippet: String,
    /// A direct call the change breaks, as `CallerRef::breaking`.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub breaking: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct ChangedTestRef {
    pub path: String,
    pub name: String,
    pub start_line: usize,
    pub end_line: usize,
}

/// A concrete type implementing an interface, trait or abstract class that now requires a method
/// the type does not define.
#[derive(Debug, Clone, Serialize)]
pub struct ImplementorRef {
    pub path: String,
    pub line: usize,
    pub name: String,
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
    /// Diff only: "added", "signature", "body", "moved" or "removed".
    #[serde(skip_serializing_if = "Option::is_none")]
    pub change: Option<&'static str>,
    pub total_direct: usize,
    pub total_transitive: usize,
    pub total_tests: usize,
    /// Calls of the target's name on a receiver whose type is unknown: not counted above, and
    /// maybe callers after all.
    #[serde(skip_serializing_if = "is_zero")]
    pub unresolved_calls: usize,
    pub direct_callers: Vec<CallerRef>,
    pub transitive_callers: Vec<CallerRef>,
    pub tests: Vec<TestRef>,
    /// Repository definitions the target's changed lines call: the contracts the change uses.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub callees: Vec<CalleeDef>,
    /// For an added abstract method: implementors that do not define it yet.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub implementors: Vec<ImplementorRef>,
    /// Diff only: the target's changed lines, in diff order, as many as its risk allows.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub change_lines: Vec<ChangeLine>,
    /// Its changed lines past that cap.
    #[serde(skip_serializing_if = "is_zero")]
    pub change_lines_omitted: usize,
    /// Where it was in the old file, whose removed lines are its own.
    #[serde(skip)]
    old: Option<OldSpan>,
}

/// A target past `MAX_IMPACT_TARGETS`.
#[derive(Debug, Clone)]
pub struct OmittedTarget {
    pub name: String,
    pub path: Option<String>,
    /// Its span: changed lines in it are not a shown target's.
    pub lines: Option<(usize, usize)>,
    /// Removed or re-declared: its callers may break.
    pub risky: bool,
    /// Where it was in the old file.
    old: Option<OldSpan>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ImpactResult {
    pub query: String,
    pub mode: &'static str,
    pub depth: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requested_depth: Option<usize>,
    /// "high" past 8 files or 20 call sites a change can break, past `BREAKING_HIGH` breaking
    /// ones, or for a contract change whose callers were not all followed; "medium" past 2 files
    /// or 5 call sites, or with any breaking one; else "low".
    pub blast_radius: &'static str,
    /// Targets analyzed. With `truncated_targets` and `unused_targets`, every target the input
    /// gave.
    pub total_targets: usize,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub truncated_targets: usize,
    /// Removed or moved definitions without any use left: named in the notes, not analyzed.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub unused_targets: usize,
    /// Targets past the cap, riskiest first, to ask for in a second query (the first
    /// `MAX_OMITTED_LISTED`; `truncated_targets` counts them all).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub omitted_targets: Vec<String>,
    /// Of `omitted_targets`, the removed and re-declared ones: their callers may break.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub risky_omitted_targets: Vec<String>,
    /// `omitted_targets` with their files, for the text answer.
    #[serde(skip)]
    pub omitted: Vec<OmittedTarget>,
    // The caller totals count distinct call sites (file and line) over all targets: a call
    // reaching an interface method and its implementation, or a header declaration and its
    // definition, counts once. A target's own totals count its own callers.
    /// Call sites calling a target directly.
    pub total_direct_callers: usize,
    /// Call sites reaching a target through other callers, up to `depth`.
    pub total_transitive_callers: usize,
    /// Test call sites, direct or transitive.
    pub total_tests: usize,
    /// Production call sites, direct or transitive, in files the diff did not change.
    pub outside_diff_callers: usize,
    /// Direct call sites, production and test, on lines the diff left alone, that a removed or
    /// re-declared target breaks, plus implementors missing an added abstract method or no
    /// longer implementing a changed one.
    pub breaking_callers: usize,
    /// Of `breaking_callers`, the call sites in tests.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub breaking_tests: usize,
    pub targets_without_nearby_tests: Vec<String>,
    pub changed_files: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub changed_tests: Vec<ChangedTestRef>,
    pub affected_files: Vec<AffectedFile>,
    pub targets: Vec<TargetImpact>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
    /// The query that, followed by target names, shows only those with their whole change.
    #[serde(skip)]
    pub focus: Option<String>,
    /// Targets were named with the diff: their changed lines have the larger cap.
    #[serde(skip)]
    pub focused: bool,
    /// Asked on the command line: the `--path` and `--depth` flags its hints repeat.
    #[serde(skip)]
    pub cli: Option<String>,
}

impl ImpactResult {
    /// Without the changed lines and snippets, as `include_source=false` asks.
    pub fn without_source(mut self) -> Self {
        for t in &mut self.targets {
            t.change_lines.clear();
            t.change_lines_omitted = 0;
            let callers = t.direct_callers.iter_mut().chain(&mut t.transitive_callers);
            callers.for_each(|c| c.snippet.clear());
            t.tests.iter_mut().for_each(|c| c.snippet.clear());
        }
        self
    }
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
        targets.push(target_input(tok, root)?);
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
    let (inputs, notes) = parse_unified_diff(text);
    if inputs.is_empty() && notes.is_empty() {
        return Err(format!("no changed files or hunks found in `{label}`"));
    }
    Ok((inputs, notes))
}

/// The `impact [depth=N] diff:FILE` part of a query: followed by target names, it shows those.
fn focus_query(query: &str) -> Option<String> {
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

fn looks_like_unified_diff(text: &str) -> bool {
    let t = text.trim_start();
    t.starts_with("diff --git ")
        || t.starts_with("Index: ")
        || t.starts_with("--- ")
        || t.contains("\n@@ ")
}

/// `--path` may name a file: its directory is the root that targets are relative to.
fn target_root(root: &Path) -> &Path {
    match vfs::is_file(root) {
        true => root.parent().unwrap_or(root),
        false => root,
    }
}

/// A target token: `file:a-b`, a source file, or else a symbol name.
fn target_input(tok: &str, root: &Path) -> Result<ImpactInput, String> {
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
fn focus_input(input: ImpactInput) -> ImpactInput {
    match input {
        ImpactInput::Symbol(name) => ImpactInput::Focus { name, ranges: None },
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
    vfs::with_query_cache(|| {
        let mut res = with_scan_cache(&root, &exts, || analyze_at_root(req, &root, ceiling))?;
        res.notes.extend(vfs::exclude_note());
        Ok(res)
    })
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
    /// The path the input named, which keys its `DiffDetail` entry.
    key: String,
    ranges: Option<Vec<(usize, usize)>>,
}

impl TargetSeed {
    /// A target named in the query rather than found in a change.
    fn symbol(name: String) -> Self {
        TargetSeed {
            query_name: name,
            kind: "symbol",
            rel_path: None,
            start_line: None,
            end_line: None,
            change: None,
            fallback: None,
            overloads: None,
            contract: None,
            old: None,
            blind: false,
            shape: None,
            variants: Vec::new(),
            overrode: false,
            retyped: None,
            was_type: false,
        }
    }
}

#[derive(Debug, Clone)]
struct TargetSeed {
    query_name: String,
    kind: &'static str,
    rel_path: Option<String>,
    start_line: Option<usize>,
    end_line: Option<usize>,
    /// How a diff changed it: "added", "signature", "body", "moved" or "removed".
    change: Option<&'static str>,
    /// For a field: its type, used when no access of the field resolves.
    fallback: Option<Box<TargetSeed>>,
    /// A method whose owner has overloads the change left alone (a removed one's siblings are
    /// filled in from its lookup).
    overloads: Option<Overloads>,
    /// A changed signature's old and new parameters: which calls it breaks.
    contract: Option<Box<Contract>>,
    /// Where it was in the old file.
    old: Option<OldSpan>,
    /// Removed per a diff that does not match its file, and no owner found: its callers, found
    /// by its bare name, are not judged.
    blind: bool,
    /// A changed type: what its uses take from it. A member's change it falls back for does
    /// not become its own.
    shape: Option<Box<Shape>>,
    /// Unchanged same-named twins of a changed function in its file (`cfg`, `#ifdef`).
    variants: Vec<Contract>,
    /// A removed method that was itself marked as overriding: what overrides it still does.
    overrode: bool,
    /// A retyped field's old and new type: a literal of the old one no longer fits.
    retyped: Option<(String, String)>,
    /// A removed type: every mention of it breaks.
    was_type: bool,
}

fn analyze_at_root(
    req: &ImpactRequest,
    root: &Path,
    ceiling: Option<&Path>,
) -> Result<ImpactResult, String> {
    let depth = req.depth.clamp(1, MAX_DEPTH);
    let max_results = req.max_results.clamp(1, 200);
    let mut notes = req.notes.clone();
    let details: Vec<&DiffDetail> = req
        .inputs
        .iter()
        .filter_map(|i| match i {
            ImpactInput::Diff(d) => Some(d.as_ref()),
            _ => None,
        })
        .collect();
    let focus: Vec<FocusRef> = req
        .inputs
        .iter()
        .filter_map(|i| match i {
            ImpactInput::Focus { name, ranges } => Some((name.as_str(), ranges.as_deref())),
            _ => None,
        })
        .collect();
    let inputs = resolve_inputs(req, root, ceiling, &mut notes);
    let mut set = build_seeds(&inputs.files, &details, inputs.symbols, &mut notes);
    let focused = !focus.is_empty();
    if focused {
        focus_seeds(&mut set, &focus, &details, root, ceiling, &mut notes);
    }
    let unreferenced = unreferenced_removed(&mut set.seeds, root);
    let mut rest = cap_targets(&mut set.seeds);
    let mut run = with_removed_defs(std::mem::take(&mut set.removed_defs), || {
        init_targets(
            std::mem::take(&mut set.seeds),
            &mut rest,
            unreferenced,
            root,
            &inputs.changed_file_set,
            &mut notes,
        )
    })?;
    let omitted = omitted_targets(rest, &mut notes);
    let truncated_targets = omitted.len();
    // `truncated_targets` keeps the total: tens of thousands of names cost an agent too much.
    let listed = || omitted.iter().take(MAX_OMITTED_LISTED);
    let omitted_names = listed().map(|o| o.name.clone()).collect();
    let risky_omitted = listed()
        .filter(|o| o.risky)
        .map(|o| o.name.clone())
        .collect();
    let unused_targets = run.unused;
    expand_hops(&mut run, root, depth, &inputs.changed_file_set)?;
    let BfsRun {
        states,
        type_changes,
        missing_symbols,
        ambiguous_errors,
        failed_lookups,
        unsearched_files,
        hop_trimmed,
        expansion_capped,
        frontier_trimmed,
        ..
    } = run;
    let totals = summarize_targets(
        states,
        &type_changes,
        &set,
        &inputs.files,
        &inputs.changed_file_set,
        root,
        max_results,
    );
    let mut target_impacts = totals.targets;
    attach_change_lines(
        &mut target_impacts,
        &omitted,
        &details,
        &inputs.files,
        &set.parsed,
        focused,
    );
    attach_callees(
        root,
        &inputs.files,
        &mut set.parsed,
        &mut target_impacts,
        &inputs.changed_file_set,
        &mut notes,
    );
    let changed_tests = set.changed_tests;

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

    let targets_without_nearby_tests: Vec<String> = target_impacts
        .iter()
        .filter(|t| t.total_tests == 0 && !matches!(t.kind, "variable" | "field"))
        .map(|t| t.target.clone())
        .collect();

    // A capped expansion means many transitive callers: only a contract change breaks those.
    // Code that breaks on lines the diff left alone is never a low risk.
    let capped = expansion_capped || frontier_trimmed || hop_trimmed;
    let blast_radius = if totals.radius_files > 8
        || totals.radius_callers > 20
        || (capped && totals.contract_change)
        || totals.breaking_callers > BREAKING_HIGH
    {
        "high"
    } else if totals.radius_files > 2 || totals.radius_callers > 5 || totals.breaking_callers > 0 {
        "medium"
    } else {
        "low"
    };

    Ok(ImpactResult {
        query: req.raw_query.clone(),
        mode: inputs.mode,
        depth,
        requested_depth: req.requested_depth.filter(|&rd| rd > depth),
        blast_radius,
        total_targets: target_impacts.len(),
        truncated_targets,
        unused_targets,
        omitted_targets: omitted_names,
        risky_omitted_targets: risky_omitted,
        omitted,
        total_direct_callers: totals.direct,
        total_transitive_callers: totals.transitive,
        total_tests: totals.tests,
        outside_diff_callers: totals.outside_diff_callers,
        breaking_callers: totals.breaking_callers,
        breaking_tests: totals.breaking_tests,
        targets_without_nearby_tests,
        changed_files: inputs.changed_files,
        changed_tests,
        affected_files: totals.affected_files,
        targets: target_impacts,
        notes,
        focus: focus_query(&req.raw_query),
        focused,
        cli: None,
    })
}

/// The request's inputs checked against the root, with notes on the paths skipped.
struct ResolvedInputs {
    symbols: Vec<String>,
    files: Vec<ResolvedFileInput>,
    changed_files: Vec<String>,
    changed_file_set: HashSet<String>,
    mode: &'static str,
}

fn resolve_inputs(
    req: &ImpactRequest,
    root: &Path,
    ceiling: Option<&Path>,
    notes: &mut Vec<String>,
) -> ResolvedInputs {
    let mut symbol_inputs: Vec<String> = Vec::new();
    let mut file_inputs: Vec<ResolvedFileInput> = Vec::new();
    let mut changed_files: Vec<String> = Vec::new();
    let mut changed_file_set: HashSet<String> = HashSet::new();

    let mut missing_paths: Vec<&str> = Vec::new();
    for inp in &req.inputs {
        match inp {
            ImpactInput::Symbol(s) => symbol_inputs.push(s.clone()),
            // A deleted file is part of the diff: callers elsewhere are outside it.
            ImpactInput::Diff(d) => changed_file_set.extend(d.deleted.iter().cloned()),
            ImpactInput::Focus { .. } => {}
            ImpactInput::File { path, ranges } => {
                let input = match resolve_file(path, ranges, root, ceiling) {
                    Ok(input) => input,
                    Err(None) => {
                        if !missing_paths.contains(&path.as_str()) {
                            missing_paths.push(path);
                        }
                        continue;
                    }
                    Err(Some(note)) => {
                        notes.push(note);
                        continue;
                    }
                };
                if changed_file_set.insert(input.rel.clone()) {
                    changed_files.push(input.rel.clone());
                }
                file_inputs.push(input);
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

    ResolvedInputs {
        symbols: symbol_inputs,
        files: file_inputs,
        changed_files,
        changed_file_set,
        mode,
    }
}

/// A file input checked against the root and the ceiling: `Err(None)` when it does not exist
/// there, else `Err` with the note on why it is skipped.
fn resolve_file(
    path: &str,
    ranges: &Option<Vec<(usize, usize)>>,
    root: &Path,
    ceiling: Option<&Path>,
) -> Result<ResolvedFileInput, Option<String>> {
    let safe = match validate_path_within_root(&root.join(path), root) {
        Ok(p) => p,
        Err(_) if missing_within_root(Path::new(path), root) => return Err(None),
        Err(e) => return Err(Some(format!("skipped `{path}`: {e}"))),
    };
    if let Some(ceil) = ceiling
        && let Err(e) = validate_path_within_root(&safe, ceil)
    {
        return Err(Some(format!("skipped `{path}`: {e}")));
    }
    if !vfs::is_file(&safe) {
        return Err(Some(format!("skipped `{path}`: not a regular file")));
    }
    Ok(ResolvedFileInput {
        rel: rel_path_slash(root, &safe),
        safe,
        key: path.to_string(),
        ranges: ranges.clone(),
    })
}

/// The targets the changed files and named symbols seed, before the cap.
#[derive(Default)]
struct SeedSet {
    seeds: Vec<TargetSeed>,
    seen_seeds: HashSet<(String, Option<String>)>,
    changed_tests: Vec<ChangedTestRef>,
    seen_changed_tests: HashSet<(String, String, usize)>,
    // Added or changed methods without a body in an interface, trait or abstract class, by
    // target and file: the owner whose implementors must define them anew.
    abstract_added: HashMap<(String, String), String>,
    /// The seed of each changed symbol by name, file and whether it was added.
    symbol_seeds: HashMap<(String, String, bool), Vec<usize>>,
    /// Changed files kept parsed for the callees of their changed lines.
    parsed: HashMap<PathBuf, (String, crate::ir::FileFacts)>,
    /// What each changed file lost, by its path: put back while targets are looked up
    /// (`with_removed_defs`), so a removed definition's uses resolve as they did.
    removed_defs: HashMap<PathBuf, crate::ir::FileFacts>,
}

fn build_seeds(
    files: &[ResolvedFileInput],
    details: &[&DiffDetail],
    symbols: Vec<String>,
    notes: &mut Vec<String>,
) -> SeedSet {
    const SEED_PARSE_BATCH: usize = 64;
    let mut set = SeedSet::default();
    // Each changed code file's old side, deleted ones included, rebuilt and parsed while the
    // new files parse.
    let diff_of = |key: &str| details.iter().find_map(|d| d.files.get(key));
    let mut jobs: Vec<(&str, &FileDiff, Option<&Path>)> = (files.iter())
        .filter(|f| is_code_path(&f.safe))
        .filter_map(|f| Some((f.key.as_str(), diff_of(&f.key)?, Some(f.safe.as_path()))))
        .collect();
    for d in details {
        jobs.extend(
            (d.deleted.iter())
                .filter(|p| is_code_path(Path::new(p)))
                .filter_map(|p| Some((p.as_str(), d.files.get(p)?, None))),
        );
    }
    let olds = std::thread::scope(|s| {
        let olds = s.spawn(|| par_map(&jobs, |&(key, file, path)| old_side(key, file, path)));
        for batch in files.chunks(SEED_PARSE_BATCH) {
            if cancelled() {
                break;
            }
            let parse_paths: Vec<PathBuf> = {
                let mut seen = HashSet::new();
                (batch.iter())
                    .filter(|f| for_path(&f.safe).is_some() && !set.parsed.contains_key(&f.safe))
                    .filter_map(|f| seen.insert(f.safe.clone()).then_some(f.safe.clone()))
                    .collect()
            };
            set.parsed.extend(
                parse_files_parallel(&parse_paths, None)
                    .into_iter()
                    .map(|(p, src, facts)| (p, (src, facts))),
            );
        }
        olds.join().unwrap_or_default()
    });

    // A diff that does not match its file tells only the definitions its hunks remove whole.
    let mut stale: Vec<&str> = Vec::new();
    let mut fragments: Vec<Compared> = Vec::new();
    let mut pairs = Vec::new();
    let mut now_at: HashMap<&str, &Path> = HashMap::new();
    for (i, &(key, file, path)) in jobs.iter().enumerate() {
        let old = olds
            .get(i)
            .and_then(Option::as_ref)
            .and_then(Option::as_ref);
        let new = path.map(|p| set.parsed.get(p).map(|(s, f)| (s.as_str(), f)));
        match (old, new) {
            (Some(old), None) => pairs.push((key, old, None)),
            (Some(old), Some(Some(new))) => pairs.push((key, old, Some(new))),
            _ => {
                stale.push(key);
                now_at.extend(path.map(|p| (key, p)));
                fragments.extend(removed_in_hunks(key, file));
            }
        }
    }
    if !stale.is_empty() {
        notes.push(format!(
            "the diff does not match {} as it is now; change kinds not determined",
            stale.join(", ")
        ));
    }
    let mut compared: Vec<Compared> =
        par_map(&pairs, |&(key, old, new)| compare_file(key, old, new))
            .into_iter()
            .flatten()
            .collect();
    pair_across(&mut compared, notes);
    for c in &compared {
        let Some(i) = jobs.iter().position(|j| j.0 == c.key) else {
            continue;
        };
        if let (Some(path), Some(Some(Some((_, old))))) = (jobs[i].2, olds.get(i)) {
            let lost = (set.removed_defs.entry(path.to_path_buf()))
                .or_insert_with(|| crate::ir::FileFacts::empty(path, old.lang));
            removed_defs(old, c.gone.iter().map(|g| g.entry.at), lost);
        }
    }
    let by_key: HashMap<&str, &Compared> = compared.iter().map(|c| (c.key.as_str(), c)).collect();

    let mut parsed = std::mem::take(&mut set.parsed);
    for input in files {
        if cancelled() {
            break;
        }
        let ResolvedFileInput { safe, rel, key, .. } = input;
        if for_path(safe).is_none() {
            notes.push(format!("unsupported language (no AST symbols): {rel}"));
            continue;
        }
        let Some((src, facts)) = parsed.get(safe) else {
            notes.push(format!("could not parse file: {rel}"));
            continue;
        };
        let in_diff = diff_of(key).is_some();
        let cmp = by_key.get(key.as_str()).copied();
        seed_file(&mut set, input, src, facts, cmp, in_diff, notes);
    }
    // Changed files stay parsed for the callees of their changed lines.
    parsed.retain(|p, _| files.iter().any(|f| &f.safe == p && f.ranges.is_some()));
    set.parsed = parsed;

    // What the old files defined and the new ones lack: whatever still calls it breaks. A
    // test's deleted helpers and cases break nothing.
    let mut removed: HashMap<String, usize> = HashMap::new();
    let tagged = (compared.iter().map(|c| (c, false))).chain(fragments.iter().map(|c| (c, true)));
    for (c, is_stale) in tagged {
        let vb = path_lang(&c.key) == Some(LangId::VisualBasic);
        // The file as it is now, for a diff that does not match it.
        let now = (now_at.get(c.key.as_str()))
            .filter(|_| is_stale)
            .and_then(|p| set.parsed.get(*p))
            .map(|(_, f)| f);
        for g in &c.gone {
            let e = &g.entry;
            if e.test || is_non_prod_path(Path::new(&g.old.key)) {
                continue;
            }
            // Still defined there: the diff is older or newer than the file, not a removal.
            if now.is_some_and(|f| f.symbols.iter().any(|s| s.name == e.name)) {
                continue;
            }
            // A hunk alone does not show the type it is in; the file's type around it does.
            let owner = (now.into_iter().flat_map(|f| &f.types))
                .filter(|t| t.span.start_line <= g.old.at && g.old.at <= t.span.end_line)
                .max_by_key(|t| t.span.start_line)
                .filter(|_| is_stale && !e.qname.contains('.'));
            let qname = match owner {
                Some(t) => format!("{}.{}", t.name, e.qname),
                None => e.qname.clone(),
            };
            let arity = declared_arities(e.head(), &e.name, vb).and_then(|a| a.first().copied());
            let overrode =
                e.head().contains("@Override") || verdict::has_word(e.head(), "override");
            if let Some(&i) = removed.get(&qname) {
                set.seeds[i].overrode &= overrode;
                let o = &mut set.seeds[i].overloads;
                *o = o.take().zip(arity).map(|(mut o, a)| {
                    o.touched.push(a);
                    o
                });
            } else if set.seen_seeds.insert((qname.clone(), None)) {
                removed.insert(qname.clone(), set.seeds.len());
                set.seeds.push(TargetSeed {
                    kind: "removed",
                    change: Some("removed"),
                    overloads: arity.map(|a| Overloads {
                        touched: vec![a],
                        untouched: Vec::new(),
                        rank: change_rank(Some("removed")),
                    }),
                    old: Some(g.old.clone()),
                    blind: is_stale && !qname.contains('.'),
                    overrode,
                    was_type: matches!(e.at, At::Type(_)),
                    ..TargetSeed::symbol(qname)
                });
            }
        }
    }
    // C++: the header's declaration holds the default arguments an out-of-line definition may
    // not repeat; its calls are judged by the declaration.
    let header = |p: &str| p.ends_with(".h") || p.ends_with(".hh") || p.ends_with(".hpp");
    // Overloads are told apart by their parameter count.
    let key = |s: &TargetSeed| Some((s.query_name.clone(), s.contract.as_ref()?.arity()));
    let declared: HashMap<(String, Option<usize>), Box<Contract>> = (set.seeds.iter())
        .filter(|s| s.rel_path.as_deref().is_some_and(header))
        .filter_map(|s| Some((key(s)?, s.contract.clone()?)))
        .collect();
    for s in &mut set.seeds {
        let cpp = s
            .rel_path
            .as_deref()
            .is_some_and(|p| path_lang(p) == Some(LangId::Cpp));
        if cpp
            && let Some(k) = key(s)
            && let Some(c) = declared.get(&k)
        {
            s.contract = Some(c.clone());
        }
    }
    for sym in symbols {
        if set.seen_seeds.insert((sym.clone(), None)) {
            set.seeds.push(TargetSeed::symbol(sym));
        }
    }
    set
}

/// Adds the definitions of `old` at `gone` to `lost`, placed where no use can sit in them (line
/// 0, past any byte): put back in the new file, they must not hold its calls.
fn removed_defs(
    old: &crate::ir::FileFacts,
    gone: impl Iterator<Item = At>,
    lost: &mut crate::ir::FileFacts,
) {
    let nowhere = |mut s: Span| {
        (s.start_line, s.end_line) = (0, 0);
        (s.start_byte, s.end_byte) = (usize::MAX / 2, usize::MAX / 2);
        s
    };
    let mut gone: Vec<At> = gone.collect();
    // A removed type first, so its removed fields join it.
    gone.sort_by_key(|a| !matches!(a, At::Type(_)));
    for at in gone {
        match at {
            At::Sym(i) => lost.symbols.extend(old.symbols.get(i).map(|d| SymbolDef {
                span: nowhere(d.span),
                locals: Vec::new(),
                ..d.clone()
            })),
            At::Type(i) => lost.types.extend(old.types.get(i).map(|t| {
                crate::ir::TypeDef {
                    span: nowhere(t.span),
                    fields: (t.fields.iter())
                        .map(|f| FieldDef {
                            span: nowhere(f.span),
                            ..f.clone()
                        })
                        .collect(),
                    ..t.clone()
                }
            })),
            At::Field(t, f) => {
                let Some((td, fd)) = old
                    .types
                    .get(t)
                    .and_then(|td| Some((td, td.fields.get(f)?)))
                else {
                    continue;
                };
                let fd = FieldDef {
                    span: nowhere(fd.span),
                    ..fd.clone()
                };
                match lost.types.iter_mut().find(|g| g.name == td.name) {
                    Some(g) if g.fields.iter().any(|f| f.name == fd.name) => {}
                    Some(g) => g.fields.push(fd),
                    None => lost.types.push(crate::ir::TypeDef {
                        span: nowhere(td.span),
                        fields: vec![fd],
                        ..td.clone()
                    }),
                }
            }
        }
    }
}

/// `f` of each item on the worker threads; `None` where a worker panicked.
fn par_map<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<Option<R>> {
    let chunk = items
        .len()
        .div_ceil(crate::search::worker_threads().max(1))
        .max(1);
    std::thread::scope(|s| {
        let handles: Vec<_> = (items.chunks(chunk))
            .map(|c| {
                (
                    s.spawn(|| c.iter().map(&f).map(Some).collect::<Vec<_>>()),
                    c.len(),
                )
            })
            .collect();
        (handles.into_iter())
            .flat_map(|(h, n)| h.join().unwrap_or_else(|_| (0..n).map(|_| None).collect()))
            .collect()
    })
}

/// A target given with a diff: a name or path, and the lines of a `file:a-b`.
type FocusRef<'a> = (&'a str, Option<&'a [(usize, usize)]>);

/// Keeps the seeds and changed tests that the targets given with a diff single out: `Type.method`,
/// `method`, `Type` with its members, every one in a named file, or those overlapping `file:a-b`.
/// A target the diff does not change is a plain target, as without a diff, and its file stays out
/// of the changed files.
fn focus_seeds(
    set: &mut SeedSet,
    focus: &[FocusRef],
    details: &[&DiffDetail],
    root: &Path,
    ceiling: Option<&Path>,
    notes: &mut Vec<String>,
) {
    let ci = |p: &str| path_lang(p).is_some_and(LangId::is_case_insensitive);
    // `Type.method`, `method` or `Type` (with its members), in any case where the language
    // ignores it.
    let named = |f: &str, name: &str, ci: bool| {
        let eq = |a: &str, b: &str| a == b || (ci && eq_ignore_case(a, b));
        let cut = |at: usize| name.get(..at).zip(name.get(at..));
        eq(name, f)
            || name
                .len()
                .checked_sub(f.len())
                .and_then(cut)
                .is_some_and(|(owner, m)| owner.ends_with('.') && eq(m, f))
            || cut(f.len()).is_some_and(|(t, m)| m.starts_with('.') && eq(t, f))
    };
    struct Item<'a> {
        label: String,
        f: String,
        ranges: Option<&'a [(usize, usize)]>,
        file: Option<ResolvedFileInput>,
        path_like: bool,
    }
    let items: Vec<Item> = focus
        .iter()
        .map(|&(name, ranges)| {
            let f = name.trim_start_matches("./").replace('\\', "/");
            // `Main.go` is a file only if there is one: else Java's `Main.go()`.
            let in_diff = details
                .iter()
                .any(|d| d.files.contains_key(&f) || d.lines.contains_key(&f));
            let path_like = ranges.is_some()
                || f.contains('/')
                || for_path(Path::new(&f)).is_some() && (in_diff || vfs::exists(&root.join(&f)));
            let label = match ranges {
                Some(r) => {
                    let r: Vec<String> = r
                        .iter()
                        .map(|&(a, b)| match a == b {
                            true => a.to_string(),
                            false => format!("{a}-{b}"),
                        })
                        .collect();
                    format!("{name}:{}", r.join(","))
                }
                None => name.to_string(),
            };
            let file = path_like
                .then(|| resolve_file(name, &ranges.map(<[_]>::to_vec), root, ceiling).ok())
                .flatten();
            Item {
                label,
                f,
                ranges,
                file,
                path_like,
            }
        })
        .collect();
    let overlaps = |it: &Item, a: usize, b: usize| span_matches_ranges(a, b, it.ranges);
    let in_file = |it: &Item, p: &str| p == it.f || it.file.as_ref().is_some_and(|i| i.rel == p);
    let seed_hit = |it: &Item, s: &TargetSeed| match s.rel_path.as_deref() {
        Some(p) => {
            (in_file(it, p)
                && s.start_line
                    .zip(s.end_line)
                    .is_some_and(|(a, b)| overlaps(it, a, b)))
                || (it.ranges.is_none() && named(&it.f, &s.query_name, ci(p)))
        }
        // A removed definition is in the file its old lines are in, at the new file's line
        // after them.
        None => match &s.old {
            Some(o) => {
                (in_file(it, &o.key) && overlaps(it, o.at, o.at))
                    || (it.ranges.is_none() && named(&it.f, &s.query_name, ci(&o.key)))
            }
            None => it.ranges.is_none() && named(&it.f, &s.query_name, false),
        },
    };
    let test_hit = |it: &Item, t: &ChangedTestRef| {
        (in_file(it, &t.path) && overlaps(it, t.start_line, t.end_line))
            || (it.ranges.is_none() && named(&it.f, &t.name, ci(&t.path)))
    };
    set.seeds.retain(|s| items.iter().any(|it| seed_hit(it, s)));
    set.changed_tests
        .retain(|t| items.iter().any(|it| test_hit(it, t)));
    let in_diff = |it: &Item| {
        details.iter().any(|d| {
            let has = |k: &str| d.files.contains_key(k) || d.lines.contains_key(k);
            has(&it.f) || it.file.as_ref().is_some_and(|i| has(&i.rel))
        })
    };
    for it in &items {
        if set.seeds.iter().any(|s| seed_hit(it, s))
            || set.changed_tests.iter().any(|t| test_hit(it, t))
        {
            continue;
        }
        let label = &it.label;
        match &it.file {
            // A range, or a file the diff leaves alone, is analyzed as without a diff.
            Some(input) if it.ranges.is_some() || !in_diff(it) => {
                notes.push(format!(
                    "`{label}`: the diff does not change it; analyzed as a plain target"
                ));
                let parsed = parse_files_parallel(std::slice::from_ref(&input.safe), None);
                match parsed.first() {
                    Some((_, src, facts)) => seed_file(set, input, src, facts, None, false, notes),
                    None => notes.push(format!("could not parse file: {}", input.rel)),
                }
            }
            _ if it.path_like => {
                notes.push(format!("`{label}`: no target of the diff there"));
            }
            _ => {
                if set.seen_seeds.insert((it.f.clone(), None)) {
                    notes.push(format!(
                        "`{label}`: the diff does not change it; analyzed as a plain target"
                    ));
                    set.seeds.push(TargetSeed::symbol(it.f.clone()));
                }
            }
        }
    }
}

/// `span` widened over the decorator lines right above it (`@property`), which a parser may
/// leave out (Python's): they change how the symbol is called.
fn decorated(mut span: Span, src: &str) -> Span {
    let mut at = src
        .get(..span.start_byte)
        .map_or(0, |b| b.rfind('\n').map_or(0, |i| i + 1));
    while at > 0 && span.start_line > 1 {
        let prev = src[..at - 1].rfind('\n').map_or(0, |i| i + 1);
        let line = src[prev..at - 1].trim_start();
        if !line.starts_with('@') || line.trim_end().ends_with(';') {
            break;
        }
        span.start_line -= 1;
        span.start_byte = prev;
        at = prev;
    }
    span
}

/// Seeds the targets of a changed file and records its changed tests: with `cmp`, those the diff
/// changed or added; without (no diff, or one that does not match the file), those on its changed
/// lines, their change unknown. `in_diff`: its lines are a diff's.
fn seed_file(
    set: &mut SeedSet,
    input: &ResolvedFileInput,
    src: &str,
    facts: &crate::ir::FileFacts,
    cmp: Option<&Compared>,
    in_diff: bool,
    notes: &mut Vec<String>,
) {
    let ResolvedFileInput { rel, ranges, .. } = input;
    let SeedSet {
        seeds,
        seen_seeds,
        changed_tests,
        seen_changed_tests,
        abstract_added,
        symbol_seeds,
        ..
    } = set;
    let is_test_file = is_non_prod_path(Path::new(rel));
    let mut matched_any = cmp.is_some_and(|c| !c.gone.is_empty());
    let label = |at: At| cmp.and_then(|c| c.labels.get(&at));
    // What a target of a comparison carries over.
    let carry = |l: &Label| (Some(l.kind), l.contract.clone(), l.old.clone());
    // Symbol spans by start, with the furthest end reached so far: what holds a span is a
    // search, in files of thousands of members.
    let mut by_start: Vec<(usize, usize)> = (facts.symbols.iter())
        .filter(|s| !is_synthetic(s))
        .map(|s| decorated(s.span, src))
        .map(|s| (s.start_line, s.end_line))
        .collect();
    by_start.sort_unstable();
    let reach: Vec<usize> = (by_start.iter())
        .scan(0, |m, &(_, b)| {
            *m = b.max(*m);
            Some(*m)
        })
        .collect();
    let held = |start: usize, end: usize| {
        let i = by_start.partition_point(|&(a, _)| a <= start);
        i > 0 && reach[i - 1] >= end
    };
    // The symbol spans inside `start..=end`, one of that very span too when `same`.
    let inner = |start: usize, end: usize, same: bool| {
        let lo = by_start.partition_point(|&(a, _)| a < start);
        (by_start[lo..].iter())
            .take_while(|&&(a, _)| a <= end)
            .filter(|&&(a, b)| b <= end && (same || (a, b) != (start, end)))
            .copied()
            .collect::<Vec<_>>()
    };
    // Changed methods and functions: their index, definition and seed.
    let mut touched: Vec<(usize, &SymbolDef, usize)> = Vec::new();

    for (i, sym) in facts.symbols.iter().enumerate() {
        // Lombok's generated accessors sit on their field, whose target finds their calls. Rust
        // `mod foo;` / `mod foo { ... }` declarations are noise: edits inside hit the inner
        // functions directly.
        if is_synthetic(sym) || is_module_decl(sym) {
            continue;
        }
        let (kind, contract, old) = match cmp {
            Some(_) => match label(At::Sym(i)) {
                Some(l) => carry(l),
                None => continue,
            },
            None => {
                let span = decorated(sym.span, src);
                if !span_matches_ranges(span.start_line, span.end_line, ranges.as_deref()) {
                    continue;
                }
                // A container indexed as a variable is no target when the edit only touches
                // the symbols it holds.
                let (a, b) = (sym.span.start_line, sym.span.end_line);
                let inner = inner(a, b, false);
                if sym.kind == SymbolKind::Variable
                    && !inner.is_empty()
                    && !span_has_uncovered_lines(a, b, &inner, ranges.as_deref())
                {
                    continue;
                }
                (None, None, None)
            }
        };
        matched_any = true;
        let qname = symbol_qualified_name(sym);
        if sym.kind == SymbolKind::Test || is_test_file {
            if seen_changed_tests.insert((rel.clone(), qname.clone(), sym.span.start_line)) {
                changed_tests.push(ChangedTestRef {
                    path: rel.clone(),
                    name: qname,
                    start_line: sym.span.start_line,
                    end_line: sym.span.end_line,
                });
            }
            continue;
        }
        let callable = matches!(
            sym.kind,
            SymbolKind::Method | SymbolKind::Function | SymbolKind::Constructor
        );
        // An added abstract method its implementors lack, or a changed one they still define
        // in its old form.
        // A body taken away (a default method made required) is one they must now define.
        if (matches!(kind, Some("added" | "body"))
            || kind == Some("signature") && contract.is_some())
            && let Some(owner) = abstract_owner(sym, facts, src)
        {
            abstract_added.insert((qname.clone(), rel.clone()), owner);
        }
        // Callers are found by name: a name's definitions changed alike share one target
        // (Pascal's declaration and its implementation, overloads with one change), the
        // riskiest change speaking for them where overloads are not told apart. In a language
        // that tells them apart by their arguments, each differently changed overload is a
        // target of its own, and the calls are split among them below. An added one is
        // always apart.
        let slot = (qname.clone(), rel.clone(), kind == Some("added"));
        let apart = overloaded(facts.lang);
        let same = (symbol_seeds.get(&slot).into_iter().flatten())
            .copied()
            .find(|&k| !apart || (seeds[k].change == kind && seeds[k].contract == contract));
        match same {
            Some(k) => {
                let s = &mut seeds[k];
                let was = s.change;
                if change_rank(kind) < change_rank(s.change) {
                    s.change = kind;
                }
                // A body change beside a changed signature (a `cfg` twin) keeps its contract;
                // two different contracts keep none.
                let sig = |k: Option<&str>| k == Some("signature");
                if kind != Some("added") && s.contract != contract {
                    s.contract = match (sig(was), sig(kind)) {
                        (true, false) => s.contract.take(),
                        (false, true) => contract,
                        _ => None,
                    };
                }
                if !sig(s.change) {
                    s.contract = None;
                }
                if callable {
                    touched.push((i, sym, k));
                }
            }
            None => {
                seen_seeds.insert((qname.clone(), Some(rel.clone())));
                if callable {
                    touched.push((i, sym, seeds.len()));
                }
                symbol_seeds.entry(slot).or_default().push(seeds.len());
                seeds.push(TargetSeed {
                    query_name: qname,
                    kind: symbol_kind(
                        sym.kind,
                        sym.owner_type.is_some() && !facts.lang.is_config(),
                    ),
                    rel_path: Some(rel.clone()),
                    start_line: Some(sym.span.start_line),
                    end_line: Some(sym.span.end_line),
                    change: kind,
                    contract,
                    old,
                    ..TargetSeed::symbol(String::new())
                });
            }
        }
    }

    // Elsewhere one name defined twice in a file is a `cfg` or `#ifdef` twin: a call the
    // unchanged one takes may mean it.
    if cmp.is_some() && !overloaded(facts.lang) && !touched.is_empty() {
        let lang = facts.lang;
        let mut names: HashMap<String, Vec<usize>> = HashMap::new();
        let mine: HashSet<(usize, usize)> = (touched.iter())
            .map(|&(_, t, k)| {
                names.entry(symbol_qualified_name(t)).or_default().push(k);
                (t.span.start_byte, t.span.end_byte)
            })
            .collect();
        let callable = |s: &&SymbolDef| {
            matches!(s.kind, SymbolKind::Method | SymbolKind::Function)
                && !mine.contains(&(s.span.start_byte, s.span.end_byte))
        };
        for sym in facts.symbols.iter().filter(callable) {
            let Some(ks) = names.get(&symbol_qualified_name(sym)) else {
                continue;
            };
            if let Some(c) = unchanged_contract(src, sym, lang) {
                for &k in ks {
                    seeds[k].variants.push(c.clone());
                }
            }
        }
    }

    // A call is one overload's: the one whose arguments it fits, else the riskiest change. Each
    // name's definitions (the old ones the diff removed included) are grouped once, so thousands
    // of methods in a file cost no square.
    if overloaded(facts.lang) {
        let vb = facts.lang == LangId::VisualBasic;
        // A definition: the seed it belongs to (`None`: unchanged or removed), its change's
        // rank, and its arities, old ones included (`None`: not read).
        type Def = (Option<usize>, u8, Option<Vec<Arity>>);
        let mut by_name: HashMap<String, Vec<Def>> = HashMap::new();
        let mut seed_of: HashMap<(usize, usize), usize> = HashMap::new();
        for &(i, t, k) in &touched {
            seed_of.insert((t.span.start_byte, t.span.end_byte), k);
            let mut ar: Option<Vec<Arity>> = arity_of(src, t, vb).map(|a| vec![a]);
            if let Some(l) = label(At::Sym(i)).filter(|l| l.kind == "signature") {
                let before = declared_arities(&l.old_head, &t.name, vb).filter(|b| !b.is_empty());
                ar = ar.zip(before).map(|(mut a, b)| {
                    a.extend(b);
                    a
                });
            }
            let rank = change_rank(seeds[k].change);
            by_name
                .entry(symbol_qualified_name(t))
                .or_default()
                .push((Some(k), rank, ar));
        }
        let names: HashSet<String> = by_name.keys().cloned().collect();
        for s in facts.symbols.iter().filter(|s| {
            !seed_of.contains_key(&(s.span.start_byte, s.span.end_byte))
                && names.contains(&symbol_qualified_name(s))
        }) {
            let ar = arity_of(src, s, vb).map(|a| vec![a]);
            let defs = by_name.entry(symbol_qualified_name(s)).or_default();
            // An untouched sibling takes the calls that fit it and not the old declaration; only
            // a changed contract judges calls by it.
            let judging: Vec<usize> = (defs.iter().filter_map(|d| d.0))
                .filter(|&k| seeds[k].contract.is_some())
                .collect();
            if let Some(c) = (!judging.is_empty())
                .then(|| unchanged_contract(src, s, facts.lang))
                .flatten()
            {
                for k in judging {
                    seeds[k].variants.push(c.clone());
                }
            }
            defs.push((None, 4, ar));
        }
        for g in cmp.map_or(&[][..], |c| c.gone.as_slice()) {
            if let Some(defs) = by_name.get_mut(&g.entry.qname) {
                defs.push((None, 0, declared_arities(g.entry.head(), &g.entry.name, vb)));
            }
        }
        for defs in by_name.values() {
            let mut ks: Vec<usize> = defs.iter().filter_map(|d| d.0).collect();
            ks.sort_unstable();
            ks.dedup();
            for k in ks {
                let (mine, others): (Vec<&Def>, Vec<&Def>) =
                    defs.iter().partition(|d| d.0 == Some(k));
                let flat = |ds: &[&Def]| -> Option<Vec<(Arity, u8)>> {
                    let mut out = Vec::new();
                    for d in ds {
                        out.extend(d.2.as_ref()?.iter().map(|&a| (a, d.1)));
                    }
                    Some(out)
                };
                if others.is_empty() || seeds[k].overloads.is_some() {
                    continue;
                }
                if let (Some(touched), Some(untouched)) = (flat(&mine), flat(&others)) {
                    seeds[k].overloads = Some(Overloads {
                        touched: touched.into_iter().map(|(a, _)| a).collect(),
                        untouched,
                        rank: change_rank(seeds[k].change),
                    });
                }
            }
        }
    }

    if !is_test_file {
        for (t, td) in facts.types.iter().enumerate() {
            let type_label = match cmp {
                Some(_) => label(At::Type(t)).map(carry),
                None => Some((None, None, None)),
            };
            let (change, contract, old) = type_label.clone().unwrap_or_default();
            let type_seed = TargetSeed {
                query_name: td.name.clone(),
                kind: type_kind_str(td.kind),
                rel_path: Some(rel.clone()),
                start_line: Some(td.span.start_line),
                end_line: Some(td.span.end_line),
                change,
                fallback: None,
                overloads: None,
                contract,
                old,
                blind: false,
                shape: cmp
                    .and_then(|c| c.shapes.get(&At::Type(t)))
                    .cloned()
                    .map(Box::new),
                variants: Vec::new(),
                overrode: false,
                retyped: None,
                was_type: false,
            };
            // A changed field, property or enum member is a target of its own: its
            // accesses resolve, while its type reports every mention of the type. A
            // member sharing the header line (record components, one-line enums) or
            // one in a language whose accesses do not resolve stays with its type.
            let fields: Vec<(usize, &FieldDef)> = (td.fields.iter().enumerate())
                .filter(|(_, f)| {
                    ranges.is_some()
                        && field_targets(facts.lang, td.kind)
                        && f.span.start_line > td.span.start_line
                        && f.span.end_line <= td.span.end_line
                })
                .collect();
            for &(fi, f) in &fields {
                let (start, end) = (f.span.start_line, f.span.end_line);
                let mut retyped = None;
                let (change, contract, old) = match cmp {
                    Some(_) => match label(At::Field(t, fi)) {
                        Some(l) => {
                            retyped = (l.kind == "signature")
                                .then(|| verdict::declared_type(&l.old_head, &f.name))
                                .flatten()
                                .zip(f.type_ref.as_ref().map(|r| r.raw.clone()));
                            carry(l)
                        }
                        None => continue,
                    },
                    // A property with accessors, a Python `self.x` in `__init__`, a
                    // TypeScript constructor parameter: the enclosing symbol is the target.
                    None if !span_matches_ranges(start, end, ranges.as_deref())
                        || held(start, end) =>
                    {
                        continue;
                    }
                    None => (None, None, None),
                };
                matched_any = true;
                let qname = format!("{}.{}", td.name, f.name);
                if !seen_seeds.insert((qname.clone(), Some(rel.clone()))) {
                    continue;
                }
                seeds.push(TargetSeed {
                    query_name: qname,
                    kind: "field",
                    rel_path: Some(rel.clone()),
                    start_line: Some(start),
                    end_line: Some(end),
                    change,
                    // Nothing calls an added field yet: zero callers is the answer.
                    fallback: (change != Some("added")).then(|| Box::new(type_seed.clone())),
                    overloads: None,
                    contract,
                    old,
                    blind: false,
                    shape: None,
                    variants: Vec::new(),
                    overrode: false,
                    retyped,
                    was_type: false,
                });
            }
            match cmp {
                Some(_) if type_label.is_none() => continue,
                Some(_) => {}
                None => {
                    let (a, b) = (td.span.start_line, td.span.end_line);
                    let mut covered = inner(a, b, true);
                    covered.extend(
                        fields
                            .iter()
                            .map(|(_, f)| (f.span.start_line, f.span.end_line)),
                    );
                    if !span_has_uncovered_lines(a, b, &covered, ranges.as_deref()) {
                        continue;
                    }
                }
            }
            matched_any = true;
            if seen_seeds.insert((td.name.clone(), Some(rel.clone()))) {
                seeds.push(type_seed);
            }
        }
    }

    // A bare deletion point (`end < start`) need not sit inside any symbol.
    if !matched_any
        && ranges
            .as_ref()
            .is_none_or(|r| r.iter().any(|&(start, end)| start <= end))
    {
        let lines = if in_diff { "changed" } else { "the given" };
        notes.push(format!("no parsed symbols in {lines} lines of {rel}"));
    }
}

/// Removed definitions that no file mentions any more: nothing can break, so they take no target
/// slot. One pass over the files decides for all of them; a name it cannot judge is kept.
fn unreferenced_removed(seeds: &mut Vec<TargetSeed>, root: &Path) -> Vec<String> {
    // A name only its own word pattern finds: the lookup searches for nothing else.
    let key = |s: &TargetSeed| {
        let k = s.query_name.rsplit('.').next().unwrap_or(&s.query_name);
        (s.kind == "removed"
            && !k.is_empty()
            && k.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            && ident_boundary_pattern(k) == word_pattern(k))
        .then(|| k.to_ascii_lowercase())
    };
    let keys: HashSet<String> = seeds.iter().filter_map(key).collect();
    if keys.is_empty() {
        return Vec::new();
    }
    let Some(found) = mentioned_words(root, &all_extensions(), &keys) else {
        return Vec::new();
    };
    let mut gone = Vec::new();
    seeds.retain(|s| match key(s) {
        Some(k) if !found.contains(k.as_str()) => {
            gone.push(s.query_name.clone());
            false
        }
        _ => true,
    });
    gone
}

/// Keeps the riskiest `MAX_IMPACT_TARGETS` seeds and returns the rest, in the order they fill a
/// slot a kept one leaves.
fn cap_targets(seeds: &mut Vec<TargetSeed>) -> Vec<TargetSeed> {
    // The cap drops the least risky: removed and re-declared definitions first, added last, and
    // within each, variables and fields after code so shell or env variables do not crowd out
    // functions.
    seeds.sort_by_key(|s| {
        (
            change_rank(s.change),
            matches!(s.kind, "variable" | "field"),
        )
    });
    if seeds.len() <= MAX_IMPACT_TARGETS {
        return Vec::new();
    }
    // Removed definitions (sorted first) get at most half the slots others want: a mass
    // deletion must not crowd out every signature and body change.
    let removed = seeds
        .iter()
        .take_while(|s| s.change == Some("removed"))
        .count();
    let others = seeds.len() - removed;
    let keep_removed = removed.min(
        MAX_IMPACT_TARGETS
            .saturating_sub(others)
            .max(MAX_IMPACT_TARGETS / 2),
    );
    let keep_others = MAX_IMPACT_TARGETS - keep_removed;
    let mut rest = seeds.split_off(keep_removed);
    let mut dropped: Vec<TargetSeed> = rest.drain(..removed - keep_removed).collect();
    seeds.extend(rest.drain(..keep_others.min(rest.len())));
    dropped.extend(rest);
    dropped
}

/// The targets past the cap, and the note naming the first of them.
fn omitted_targets(rest: Vec<TargetSeed>, notes: &mut Vec<String>) -> Vec<OmittedTarget> {
    let omitted: Vec<OmittedTarget> = (rest.into_iter())
        .map(|s| OmittedTarget {
            risky: matches!(s.change, Some("removed" | "signature")),
            name: s.query_name,
            path: s.rel_path,
            lines: s.start_line.zip(s.end_line),
            old: s.old,
        })
        .collect();
    if !omitted.is_empty() {
        const SHOWN: usize = 5;
        let names: Vec<String> = omitted
            .iter()
            .take(SHOWN)
            .map(|o| format!("`{}`", o.name))
            .collect();
        notes.push(format!(
            "{TARGET_CAP_NOTE} {MAX_IMPACT_TARGETS} ({} additional target(s) omitted: {}{}); ask for them by name",
            omitted.len(),
            names.join(", "),
            if omitted.len() > SHOWN { ", ..." } else { "" }
        ));
    }
    omitted
}

/// The targets' traversal state and what went wrong looking them up.
#[derive(Default)]
struct BfsRun {
    states: Vec<TargetBfsState>,
    // Changes a field passed on to a type target it fell back to.
    type_changes: Vec<((String, Option<String>), &'static str)>,
    missing_symbols: Vec<String>,
    ambiguous_errors: Vec<String>,
    failed_lookups: Vec<String>,
    unsearched_files: usize,
    // A lookup returns at most PER_LOOKUP_MAX_RESULTS calls; past the first hop that is silent.
    hop_trimmed: bool,
    expansion_capped: bool,
    // Callers beyond MAX_EXPAND_PER_HOP are not followed; the report must say so.
    frontier_trimmed: bool,
    /// Removed and moved definitions without any use left: noted, not analyzed.
    unused: usize,
}

/// Looks each seed up (its first hop), falling back from an unresolved field to its type. A
/// removed or moved definition with no use left takes no slot: the next of `rest` (the seeds
/// past the cap, in order) that is neither is looked up in its place.
fn init_targets(
    seeds: Vec<TargetSeed>,
    rest: &mut Vec<TargetSeed>,
    unreferenced: Vec<String>,
    root: &Path,
    changed_file_set: &HashSet<String>,
    notes: &mut Vec<String>,
) -> Result<BfsRun, String> {
    let mut run = BfsRun::default();
    // Removed and moved names still written somewhere (a comment, a string, a use not parsed),
    // or only defined elsewhere.
    let mut unfound: Vec<String> = Vec::new();
    let mut unused_moved: Vec<String> = Vec::new();
    let key = |s: &TargetSeed| (s.query_name.clone(), s.rel_path.clone());
    let mut seed_keys: HashSet<(String, Option<String>)> = HashSet::new();
    let exts = all_extensions();
    // The changed files whose removed members `add_mentions` reads accesses of, read once.
    let mut homes: HashMap<PathBuf, Option<Rc<str>>> = HashMap::new();
    let mut batch = seeds;
    while !batch.is_empty() && !cancelled() {
        seed_keys.extend(batch.iter().map(key));
        let hop1_pats: Vec<String> = batch
            .iter()
            .flat_map(|s| patterns_for_target(&s.query_name))
            .collect();
        if !hop1_pats.is_empty() {
            prescan_patterns(root, &hop1_pats, &exts)?;
        }
        let mut freed = 0usize;
        for seed in std::mem::take(&mut batch) {
            if cancelled() {
                break;
            }
            let target_name = seed.query_name.clone();
            let removed = seed.kind == "removed";
            let change = seed.change;
            let contract = seed.contract.clone();
            let fallback = seed.fallback.clone();
            let mut keys = member_literals(&seed, root, changed_file_set);
            keys.extend(use_lines(&seed, root, changed_file_set));
            let mut outcome = init_target_bfs(seed, root, changed_file_set);
            if let Ok(TargetInitOutcome::Active(state)) = &mut outcome {
                for c in keys {
                    let key = (c.path.clone(), c.line, String::new());
                    if is_non_prod_path(Path::new(&c.path)) {
                        // A test's unread value stays unmarked as a mention does.
                        let unread = c.reason == VALUE_UNREAD;
                        state.test_map.entry(key).or_insert_with(|| TestRef {
                            path: c.path,
                            line: c.line,
                            enclosing: if unread { String::new() } else { c.enclosing },
                            depth: 1,
                            via: None,
                            confidence: if unread { "possible" } else { c.confidence },
                            snippet: c.snippet,
                            breaking: false,
                        });
                    } else {
                        state.prod_map.entry(key).or_insert(c);
                    }
                }
            }
            if let Ok(TargetInitOutcome::Active(state)) = &mut outcome
                && removed
            {
                // Nothing resolved, or a Go type, whose lookup lists one use per function and
                // none in a signature it shapes (`type Rule func(money.Cents)`), while its
                // package names it: every mention; else a member's accesses in its own file,
                // which lookups leave out (`u.Age` in a method of `User`).
                let go =
                    (state.seed.old.as_ref()).and_then(|o| path_lang(&o.key)) == Some(LangId::Go);
                let none = state.seed.was_type && go
                    || state.prod_map.is_empty()
                        && state.test_map.is_empty()
                        && state.unresolved_calls == 0;
                if none || state.seed.query_name.contains('.') {
                    let homes = (!none).then_some(&mut homes);
                    add_mentions(state, root, changed_file_set, homes);
                }
            }
            // No access of the field resolved (an untyped receiver, `Mode::Fast`): its type
            // stands for it rather than a false zero.
            if let Ok(TargetInitOutcome::Active(state)) = &outcome
                && state.prod_map.is_empty()
                && state.test_map.is_empty()
                && let Some(mut ty) = fallback
            {
                let key = (ty.query_name.clone(), ty.rel_path.clone());
                if !seed_keys.insert(key.clone()) {
                    run.type_changes.extend(change.map(|c| (key, c)));
                    continue;
                }
                // A changed type speaks for itself: what changed in the field is the field's.
                match ty.shape {
                    Some(_) => ty.change = ty.change.or(Some("body")),
                    None => (ty.change, ty.contract) = (change, contract),
                }
                outcome = init_target_bfs(*ty, root, changed_file_set);
            }
            let outcome = match outcome {
                Ok(outcome) => outcome,
                Err(e) => {
                    run.failed_lookups.push(format!("`{target_name}`: {e}"));
                    continue;
                }
            };
            match outcome {
                // Nothing left uses it: a note, and its slot goes to the next target. A removed
                // method its hierarchy still names may leave an override overriding nothing.
                TargetInitOutcome::Active(state)
                    if matches!(change, Some("removed" | "moved"))
                        && state.prod_map.is_empty()
                        && state.test_map.is_empty()
                        && state.unresolved_calls == 0
                        && !(removed
                            && !state.seed.overrode
                            && state.homonyms > 0
                            && state.seed.query_name.contains('.')) =>
                {
                    freed += 1;
                    match removed {
                        true => unfound.push(target_name),
                        false => unused_moved.push(target_name),
                    }
                }
                TargetInitOutcome::Active(state) => {
                    run.unsearched_files = run.unsearched_files.max(state.unsearched_files);
                    if state.homonyms > 0 {
                        notes.push(format!(
                            "removed `{}`: {} definition(s) with this name remain; some callers may refer to them",
                            state.seed.query_name, state.homonyms
                        ));
                    }
                    if state.overload_calls > 0 {
                        notes.push(format!(
                            "`{}`: {} call(s) left out whose argument count fits another overload",
                            state.seed.query_name, state.overload_calls
                        ));
                    }
                    if let Some(note) = &state.uses_note {
                        notes.push(format!("`{}`: {note}", state.seed.query_name));
                    }
                    if let Some(n) = state.lookup_total {
                        notes.push(format!(
                            "`{}`: {n} call sites found, the first {PER_LOOKUP_MAX_RESULTS} analyzed; direct and test counts are a lower bound",
                            state.seed.query_name
                        ));
                    }
                    run.states.push(*state);
                }
                TargetInitOutcome::Missing if removed => {
                    freed += 1;
                    unfound.push(target_name);
                }
                TargetInitOutcome::Missing => run.missing_symbols.push(target_name),
                TargetInitOutcome::AmbiguousGeneric(_) if removed => {
                    notes.push(format!(
                        "removed `{target_name}`: generic name, callers not traced"
                    ));
                }
                TargetInitOutcome::AmbiguousGeneric(msg) => run.ambiguous_errors.push(msg),
            }
        }
        // Refilled by targets that keep their slot, so one more round fills them: each round
        // scans the corpus again.
        let mut at = 0;
        while batch.len() < freed && at < rest.len() {
            match rest[at].change {
                Some("removed" | "moved") => at += 1,
                _ => batch.push(rest.remove(at)),
            }
        }
    }

    run.unused = unreferenced.len() + unfound.len() + unused_moved.len();
    for (names, what) in [
        (unreferenced, "removed, nothing references it any more"),
        (unfound, "removed, no call or use of it found"),
        (unused_moved, "moved, no call or use of it found"),
    ] {
        if names.is_empty() {
            continue;
        }
        const SHOWN: usize = 8;
        let shown: Vec<String> = names.iter().take(SHOWN).map(|n| format!("`{n}`")).collect();
        let more = names.len().saturating_sub(SHOWN);
        notes.push(format!(
            "{what}: {}{}",
            shown.join(", "),
            if more > 0 {
                format!(" +{more} more")
            } else {
                String::new()
            }
        ));
    }
    Ok(run)
}

/// Lists, unconfirmed, the lines of code its language can call that still write the name of a
/// removed definition none of whose uses a lookup found (a string, a macro, a homonym, a form the
/// resolver does not read): a name still written is never "no use".
fn add_mentions(
    state: &mut TargetBfsState,
    root: &Path,
    changed: &HashSet<String>,
    homes: Option<&mut HashMap<PathBuf, Option<Rc<str>>>>,
) {
    let home_accesses = homes.is_some();
    let name = (state.seed.query_name.rsplit('.').next()).unwrap_or_default();
    let Some(old) = state.seed.old.clone() else {
        return;
    };
    let Some(lang) = path_lang(&old.key) else {
        return;
    };
    let files = match home_accesses {
        true => vec![root.join(&old.key)],
        false => {
            let pat = ident_boundary_pattern(name);
            match find_candidate_files(root, &pat, &all_extensions(), PER_LOOKUP_MAX_RESULTS) {
                Ok(scan) => scan.files,
                Err(_) => return,
            }
        }
    };
    let mut left = PER_LOOKUP_MAX_RESULTS;
    let mut homes = homes;
    for file in files {
        let path = rel_path_slash(root, &file);
        if !path_lang(&path).is_some_and(|l| l.can_call(lang)) {
            continue;
        }
        let read = || crate::lang::read_source_utf8_or_cp1250(&file).map(Rc::from);
        let src: Option<Rc<str>> = match homes.as_deref_mut() {
            Some(h) => h.entry(file.clone()).or_insert_with(read).clone(),
            None => read(),
        };
        let Some(src) = src else {
            continue;
        };
        // An owner's member read off it names it right after a dot.
        if home_accesses && !src.contains(&format!(".{name}")) {
            continue;
        }
        let facts = std::cell::OnceCell::new();
        let parsed = || (facts.get_or_init(|| parse_file(&file, src.as_bytes()))).as_ref();
        // In its own file a member is read off its owner's receiver inside the owner: `this.x`,
        // `self.x`, Go's `u.x` in `func (u *User)`; an owner gone from the file has no such reads.
        let owner = (state.seed.query_name.rsplit_once('.')).map_or("", |(o, _)| o);
        let owner_name = owner.rsplit('.').next().unwrap_or_default();
        let last = |n: &str| n.rsplit('.').next() == Some(owner_name);
        let home_facts = parsed().filter(|_| home_accesses);
        let scope: Vec<(usize, usize)> = match home_facts {
            Some(f) if f.types.iter().any(|t| last(&t.name)) => {
                let types = (f.types.iter()).filter(|t| last(&t.name)).map(|t| t.span);
                let methods = (f.symbols.iter())
                    .filter(|s| s.owner_type.as_deref().is_some_and(last))
                    .map(|s| s.span);
                (types.chain(methods))
                    .map(|s| (s.start_line, s.end_line))
                    .collect()
            }
            _ => Vec::new(),
        };
        if home_accesses && scope.is_empty() {
            continue;
        }
        // A removed method whose owner keeps a field of its name (Rust's `fn store(&self)` over
        // `store: S`): only a call reads the method, `self.store` reads the field.
        let calls_only = home_facts.is_some_and(|f| kept_field(f, owner_name, name));
        let mut receivers = vec!["this", "self"];
        receivers.extend(src.lines().filter_map(|l| {
            let recv = l.strip_prefix("func (")?.split(')').next()?;
            let (var, ty) = recv.split_once(' ')?;
            (ty.trim_start_matches('*') == owner).then_some(var)
        }));
        let needles: Vec<String> = receivers.iter().map(|r| format!("{r}.{name}")).collect();
        // A member is written after its owner's name (a free one after its module's), or bare
        // where the owner is in reach; `b.name` on another receiver is the lookup's to judge,
        // and it found no use.
        let qualifier = match owner.is_empty() {
            true => verdict::module_name(&old.key, lang),
            false => owner_name.to_string(),
        };
        // Go writes a free name bare only inside its own package (directory).
        let own_pkg = lang != LangId::Go || file.parent() == root.join(&old.key).parent();
        let owner_in_reach = match owner.is_empty() {
            true => own_pkg,
            false => verdict::has_word(&src, owner_name),
        };
        // The lines where the file declares the name (a definition, parameter or local), which
        // use nothing.
        let def_lines = std::cell::OnceCell::new();
        let defines = |line: usize| {
            let lines = def_lines.get_or_init(|| {
                let Some(f) = parsed() else {
                    return Vec::new();
                };
                let fields = f.types.iter().flat_map(|t| &t.fields);
                let declares =
                    |s: &&SymbolDef| s.name == name || s.params.iter().any(|p| p.name == name);
                let spans = (f.symbols.iter().filter(declares).map(|s| s.span))
                    .chain(f.types.iter().filter(|t| t.name == name).map(|t| t.span))
                    .chain(fields.filter(|d| d.name == name).map(|d| d.span));
                let locals = (f
                    .symbols
                    .iter()
                    .flat_map(|s| &s.locals)
                    .chain(&f.top_locals))
                .filter(|l| l.name == name)
                .filter_map(|l| Some(src.get(..l.decl_byte)?.matches('\n').count() + 1));
                spans
                    .filter_map(|s| {
                        let rows = src.lines().enumerate().skip(s.start_line.saturating_sub(1));
                        let mut rows = rows.take(s.end_line + 1 - s.start_line.min(s.end_line));
                        rows.find(|(_, l)| verdict::has_word(l, name))
                            .map(|(i, _)| i + 1)
                    })
                    .chain(locals)
                    .collect::<Vec<usize>>()
            });
            lines.contains(&line)
        };
        let word = |c: char| c.is_alphanumeric() || c == '_';
        let member_named = |row: &str| {
            row.match_indices(name).any(|(i, _)| {
                let (before, after) = (&row[..i], &row[i + name.len()..]);
                if before.chars().next_back().is_some_and(word)
                    || after.chars().next().is_some_and(word)
                {
                    return false;
                }
                // A property key or type member (`{ format: "x" }`, `label?: string`).
                let rest = after.trim_start().trim_start_matches('?').trim_start();
                if rest.starts_with(':') && !rest.starts_with("::") {
                    return false;
                }
                let before = before.trim_end();
                match [".", "::", "->"]
                    .iter()
                    .find_map(|s| before.strip_suffix(s))
                {
                    Some(q) => q
                        .trim_end()
                        .strip_suffix(qualifier.as_str())
                        .is_some_and(|rest| !rest.chars().next_back().is_some_and(word)),
                    None => owner_in_reach,
                }
            })
        };
        let comment = |t: &str| {
            ["//", "#", "*", "/*", "--"]
                .iter()
                .any(|c| t.starts_with(c))
        };
        for (i, row) in src.lines().enumerate() {
            if left == 0 {
                return;
            }
            let line = i + 1;
            let named = match home_accesses {
                true => {
                    needles.iter().any(|n| match calls_only {
                        true => called(row, n),
                        false => verdict::has_word(row, n),
                    }) && scope.iter().any(|&(a, b)| a <= line && line <= b)
                }
                false => member_named(row) && !defines(line),
            };
            let listed = |k: &(String, usize, String)| k.0 == path && k.1 == line;
            if comment(row.trim_start())
                || !named
                || state.prod_map.keys().any(listed)
                || state.test_map.keys().any(listed)
            {
                continue;
            }
            left -= 1;
            let snippet = format::trim_snippet(row);
            let key = (path.clone(), line, String::new());
            if is_non_prod_path(Path::new(&path)) {
                state.test_map.entry(key).or_insert_with(|| TestRef {
                    path: path.clone(),
                    line,
                    enclosing: String::new(),
                    depth: 1,
                    via: None,
                    confidence: "possible",
                    snippet,
                    breaking: false,
                });
            } else {
                state.prod_map.entry(key).or_insert_with(|| CallerRef {
                    path: path.clone(),
                    line,
                    enclosing: String::new(),
                    depth: 1,
                    via: None,
                    confidence: "possible",
                    reason: match home_accesses {
                        true => "read off its owner in its own file".to_string(),
                        false => UNRESOLVED_MENTION.to_string(),
                    },
                    snippet,
                    outside_diff: !changed.is_empty() && !changed.contains(&path),
                    breaking: false,
                });
            }
        }
    }
}

/// Follows the targets' callers up to `depth` hops.
fn expand_hops(
    run: &mut BfsRun,
    root: &Path,
    depth: usize,
    changed_file_set: &HashSet<String>,
) -> Result<(), String> {
    let exts = all_extensions();
    let mut total_expansions = 0usize;
    for hop in 2..=depth {
        if cancelled() || run.states.iter().all(|s| s.frontier.is_empty()) {
            break;
        }
        let mut hop_tasks: Vec<(usize, String, String)> = Vec::new();
        for (idx, state) in run.states.iter_mut().enumerate() {
            let take_frontier = std::mem::take(&mut state.frontier);
            run.frontier_trimmed |= take_frontier.len() > MAX_EXPAND_PER_HOP;
            for (caller_sym, caller_path) in take_frontier.into_iter().take(MAX_EXPAND_PER_HOP) {
                if total_expansions >= MAX_TOTAL_EXPANSIONS {
                    run.expansion_capped = true;
                    break;
                }
                total_expansions += 1;
                hop_tasks.push((idx, caller_sym, caller_path));
            }
            if run.expansion_capped {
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
                        run.hop_trimmed |= res.total_calls > res.calls.len() + res.test_calls.len();
                        run.unsearched_files = run.unsearched_files.max(res.truncated_files);
                        hop_cache.insert(cache_key.clone(), res);
                    }
                    Err(e) => run.failed_lookups.push(format!("`{caller_sym}`: {e}")),
                }
            }
            if let Some(res) = hop_cache.get(&cache_key) {
                apply_hop_calls(
                    &mut run.states[state_idx],
                    res,
                    hop,
                    depth,
                    &caller_sym,
                    &caller_path,
                    changed_file_set,
                );
            }
        }
    }
    Ok(())
}

/// What the targets add up to: each total counts distinct call sites (a file and line), so a
/// call that reaches several targets (an interface method and its implementation, a header's
/// declaration and its definition) counts once.
struct Totals {
    targets: Vec<TargetImpact>,
    affected_files: Vec<AffectedFile>,
    direct: usize,
    transitive: usize,
    tests: usize,
    outside_diff_callers: usize,
    breaking_callers: usize,
    breaking_tests: usize,
    radius_callers: usize,
    radius_files: usize,
    contract_change: bool,
}

fn summarize_targets(
    states: Vec<TargetBfsState>,
    type_changes: &[((String, Option<String>), &'static str)],
    set: &SeedSet,
    files: &[ResolvedFileInput],
    changed_file_set: &HashSet<String>,
    root: &Path,
    max_results: usize,
) -> Totals {
    type Site = (String, usize);
    let mut target_impacts: Vec<TargetImpact> = Vec::with_capacity(states.len());
    // A type's direct subtypes, looked up once for all its changed methods.
    let mut subtypes: HashMap<(String, String), Vec<(String, String)>> = HashMap::new();
    let mut affected_map: HashMap<String, (HashSet<usize>, bool)> = HashMap::new();
    let [mut direct, mut transitive, mut tests, mut outside]: [HashSet<Site>; 4] =
        Default::default();
    // Breaking call sites, each with whether it is a test's, and implementors.
    let mut breaking: HashMap<Site, bool> = HashMap::new();
    let mut implementors: HashSet<Site> = HashSet::new();
    // Blast radius counts the callers a change can break: none for an added definition, the
    // direct ones for a body change, all of them for a changed signature, a removed definition
    // or a plain symbol query.
    let mut radius: HashSet<Site> = HashSet::new();
    let mut contract_change = false;
    // Changed lines (and source) per changed file: a call there may sit on an unchanged line.
    let changed_inputs: HashMap<&str, &ResolvedFileInput> =
        files.iter().map(|f| (f.rel.as_str(), f)).collect();
    let edited = |path: &str, line: usize| {
        let outside = !changed_file_set.is_empty() && !changed_file_set.contains(path);
        let unchanged_line = changed_inputs.get(path).is_some_and(|f| {
            let src = set.parsed.get(&f.safe).map(|(s, _)| s.as_str());
            f.ranges
                .as_deref()
                .is_some_and(|r| !call_touches_ranges(line, src, r))
        });
        !(outside || unchanged_line)
    };
    // A call whose arguments run past its line is judged through its closing parenthesis; a
    // calling file is parsed when what it imports matters.
    // Shared, not copied: every judged use reads its file.
    let mut sources: HashMap<String, Option<Rc<str>>> = HashMap::new();
    let mut facts: HashMap<String, Option<crate::ir::FileFacts>> = HashMap::new();
    let mut source = |path: &str| -> Option<Rc<str>> {
        let src = (sources.entry(path.to_string())).or_insert_with(|| {
            crate::lang::read_source_utf8_or_cp1250(&root.join(path)).map(Rc::from)
        });
        src.clone()
    };
    let call_text = |line: usize, snippet: &str, src: Option<&str>| {
        // A chained call's snippet may be its statement's first line, not the use's own.
        let row = src.and_then(|s| s.lines().nth(line.saturating_sub(1)));
        let snippet = match row {
            Some(row) if !row.contains(snippet.trim()) => row,
            _ => snippet,
        };
        if snippet.matches('(').count() <= snippet.matches(')').count() {
            return snippet.to_string();
        }
        match src {
            Some(src) => {
                let end = call_end_line(src, line);
                let lines = src.lines().skip(line.saturating_sub(1));
                lines.take(end + 1 - line).collect::<Vec<_>>().join(" ")
            }
            None => snippet.to_string(),
        }
    };
    for mut state in states {
        for (key, c) in type_changes {
            if (&state.seed.query_name, &state.seed.rel_path) == (&key.0, &key.1)
                && state.seed.shape.is_none()
                && change_rank(Some(c)) < change_rank(state.seed.change)
            {
                state.seed.change = Some(c);
                state.seed.contract = None;
            }
        }
        let change = state.seed.change;
        let is_type = matches!(
            state.seed.kind,
            "class" | "interface" | "struct" | "trait" | "enum" | "type_alias"
        );
        let name = state.seed.query_name.clone();
        // A removed free function is reached through its old module only.
        let origin = (state.seed.old.as_ref())
            .filter(|_| change == Some("removed") && !name.contains('.'))
            .and_then(|o| {
                let lang = path_lang(&o.key).filter(|&l| own_function_shadows(l))?;
                Some(Origin::new(&name, &o.key, lang, source(&o.key).as_deref()))
            });
        let contract = state.seed.contract.clone();
        // A removed definition's file as it is now, and whether a use sits in it.
        let home_key = (state.seed.old.as_ref())
            .filter(|_| change == Some("removed"))
            .map(|o| o.key.clone());
        let own_file = |p: &str| !name.contains('.') && home_key.as_deref() == Some(p);
        // A mention naming the member through its owner (`UserService::describe`) means it.
        // A removed free definition's old module names it too (`text::upper`, Go's `util.Pad`).
        let module =
            (home_key.as_deref()).and_then(|k| Some(verdict::module_name(k, path_lang(k)?)));
        let qualified = |text: &str| {
            let owner = match name.rsplit_once('.') {
                Some((o, m)) => Some((o.rsplit('.').next().unwrap_or(o), m)),
                None => module.as_deref().map(|o| (o, name.as_str())),
            };
            owner.is_some_and(|(o, m)| {
                verdict::has_word(text, &format!("{o}::{m}"))
                    || verdict::has_word(text, &format!("{o}.{m}"))
            })
        };
        let (shape, variants) = (
            state.seed.shape.take(),
            std::mem::take(&mut state.seed.variants),
        );
        let rel = state.seed.rel_path.clone();
        let overrode = state.seed.overrode;
        let judged = Judged {
            change,
            contract: contract.as_deref(),
            owner: match is_type {
                true => Some(name.as_str()),
                false => name.rsplit_once('.').map(|(o, _)| o),
            },
            is_type,
            shape: shape.as_deref(),
            variants: &variants,
            file: rel.as_deref(),
            lang: rel.as_deref().and_then(path_lang),
            origin: origin.as_ref(),
            blind: state.seed.blind,
        };
        let reach = match change {
            Some("added" | "moved") => 0,
            Some("body") => 1,
            _ => usize::MAX,
        };
        contract_change |= reach == usize::MAX;
        // Judges a direct use, prod or test, by the one rule.
        let mut judge = |path: &str, line: usize, enclosing: &str, snippet: &str| {
            if !judged.judges_calls() || edited(path, line) {
                return false;
            }
            // The source around a use: its whole call, a literal or match it opens, the
            // declaration of an argument.
            let src = source(path);
            let text = call_text(line, snippet, src.as_deref());
            // Parsed when the target's origin or its arguments' declared types matter.
            let parse =
                judged.origin.is_some() || judged.contract.is_some_and(|k| k.changes_params());
            let file = match (parse, &src) {
                (true, Some(src)) => (facts.entry(path.to_string()))
                    .or_insert_with(|| crate::lang::parse_file(Path::new(path), src.as_bytes()))
                    .as_ref(),
                _ => None,
            };
            let file = file.map(|f| f as &crate::ir::FileFacts);
            verdict::breaks(
                &judged,
                &Use::Call {
                    text: &text,
                    path,
                    line,
                    enclosing,
                    edited: false,
                    file,
                    src: src.as_deref(),
                    edited_at: &|n| edited(path, n),
                },
            )
        };
        for c in state.prod_map.values_mut() {
            let site = (c.path.clone(), c.line);
            let entry = affected_map
                .entry(c.path.clone())
                .or_insert((HashSet::new(), c.outside_diff));
            entry.0.insert(c.line);
            entry.1 = entry.1 || c.outside_diff;
            if c.outside_diff {
                outside.insert(site.clone());
            }
            if c.depth <= reach {
                radius.insert(site.clone());
            }
            // A mention no lookup resolved breaks only where the name was defined or when it
            // names the owner.
            c.breaking = c.depth == 1
                && (c.reason != UNRESOLVED_MENTION || own_file(&c.path) || qualified(&c.snippet))
                && c.reason != VALUE_UNREAD
                && c.reason != UNKNOWN_RECEIVER
                && judge(&c.path, c.line, &c.enclosing, &c.snippet);
            if !c.breaking && c.depth == 1 && contract.as_ref().is_some_and(|k| k.returns_only()) {
                c.reason = "return type changed".to_string();
            }
            if c.breaking {
                breaking.entry(site.clone()).or_insert(false);
            }
            match c.depth {
                1 => direct.insert(site),
                _ => transitive.insert(site),
            };
        }
        for t in state.test_map.values_mut() {
            let site = (t.path.clone(), t.line);
            let mention =
                t.confidence == "possible" && t.enclosing.is_empty() && !qualified(&t.snippet);
            // A receiver of unknown type is listed, never proven.
            t.breaking = t.depth == 1
                && !mention
                && t.confidence != "unresolved"
                && judge(&t.path, t.line, &t.enclosing, &t.snippet);
            if t.breaking {
                breaking.entry(site.clone()).or_insert(true);
            }
            tests.insert(site);
        }
        let abstract_owner = state.seed.rel_path.as_ref().and_then(|rel| {
            let key = (state.seed.query_name.clone(), rel.clone());
            Some((rel.clone(), set.abstract_added.get(&key)?.clone()))
        });
        let mut impact = finalize_target_bfs(state, max_results);
        if (matches!(change, Some("added" | "body"))
            || change == Some("signature") && contract.is_some())
            && let Some((rel, owner)) = abstract_owner
            && !cancelled()
        {
            let method = impact.target.rsplit('.').next().unwrap_or("");
            let (found, maybe) = implementors_missing(root, &rel, &owner, method, &judged);
            impact.implementors = found;
            // Values that may reach the interface: listed, the reader decides.
            for c in maybe {
                let at = |p: &String, l: usize| (p, l) == (&c.path, c.line);
                if (impact.direct_callers.iter()).any(|r| at(&r.path, r.line))
                    || (impact.tests.iter()).any(|r| at(&r.path, r.line))
                    || (impact.implementors.iter()).any(|r| at(&r.path, r.line))
                {
                    continue;
                }
                if c.is_test {
                    impact.total_tests += 1;
                    if impact.tests.len() >= max_results {
                        continue;
                    }
                    tests.insert((c.path.clone(), c.line));
                    impact.tests.push(TestRef {
                        path: c.path,
                        line: c.line,
                        enclosing: c.enclosing,
                        depth: 1,
                        via: None,
                        confidence: "possible",
                        snippet: c.snippet,
                        breaking: false,
                    });
                } else {
                    impact.total_direct += 1;
                    if impact.direct_callers.len() >= max_results {
                        continue;
                    }
                    direct.insert((c.path.clone(), c.line));
                    let outside_diff =
                        !changed_file_set.is_empty() && !changed_file_set.contains(&c.path);
                    impact.direct_callers.push(CallerRef {
                        path: c.path,
                        line: c.line,
                        enclosing: c.enclosing,
                        depth: 1,
                        via: None,
                        confidence: "possible",
                        reason: MAY_CONVERT.to_string(),
                        snippet: c.snippet,
                        outside_diff,
                        breaking: false,
                    });
                }
            }
            // A C++ class lacking a pure virtual method fails where it is built.
            if matches!(path_lang(&rel), Some(LangId::Cpp | LangId::C)) {
                for c in std::mem::take(&mut impact.implementors) {
                    impact
                        .implementors
                        .extend(
                            cpp_builds(root, &c.name)
                                .into_iter()
                                .map(|b| ImplementorRef {
                                    path: b.path,
                                    line: b.line,
                                    name: c.name.clone(),
                                }),
                        );
                }
            }
        }
        // A method removed or given new parameters: what overrode it overrides nothing now.
        let retyped = contract.as_ref().is_some_and(|k| k.changes_params());
        if (change == Some("removed") && !overrode || change == Some("signature") && retyped)
            && let Some((owner, method)) = name.rsplit_once('.')
            && let Some(at) = rel.as_deref().or(home_key.as_deref())
            && !is_type
            && !cancelled()
        {
            let subs = (subtypes.entry((at.to_string(), owner.to_string())))
                .or_insert_with(|| direct_subtypes(root, at, owner));
            for i in overriders(root, at, owner, method, subs, &judged, &mut source) {
                if !(impact.implementors.iter()).any(|o| (&o.path, o.line) == (&i.path, i.line)) {
                    impact.implementors.push(i);
                }
            }
        }
        for i in &impact.implementors {
            implementors.insert((i.path.clone(), i.line));
            radius.insert((i.path.clone(), i.line));
        }
        target_impacts.push(impact);
    }
    let mut affected_files: Vec<AffectedFile> = affected_map
        .into_iter()
        .map(|(path, (lines, outside_diff))| AffectedFile {
            path,
            callers: lines.len(),
            outside_diff,
        })
        .collect();
    affected_files.sort_by(|a, b| {
        b.outside_diff
            .cmp(&a.outside_diff)
            .then(b.callers.cmp(&a.callers))
            .then(a.path.cmp(&b.path))
    });
    let radius_files: HashSet<&str> = radius.iter().map(|(p, _)| p.as_str()).collect();
    Totals {
        targets: target_impacts,
        affected_files,
        direct: direct.len(),
        transitive: transitive.len(),
        tests: tests.len(),
        outside_diff_callers: outside.len(),
        breaking_callers: breaking.len() + implementors.len(),
        breaking_tests: breaking.values().filter(|&&t| t).count(),
        radius_callers: radius.len(),
        radius_files: radius_files.len(),
        contract_change,
    }
}

/// Gives each target the diff's lines that fall in it, capped by its risk and then by the answer's
/// total, riskiest targets first. A line is the innermost target's that holds it, overloads
/// included: a `-` line's in the old file, else at its place, the line after it. An omitted
/// target's lines show nowhere.
fn attach_change_lines(
    targets: &mut [TargetImpact],
    omitted: &[OmittedTarget],
    details: &[&DiffDetail],
    files: &[ResolvedFileInput],
    parsed: &HashMap<PathBuf, (String, crate::ir::FileFacts)>,
    focused: bool,
) {
    let caps: Vec<usize> = targets
        .iter()
        .map(|t| match (focused, t.change) {
            (true, Some(_)) => FOCUS_LINES,
            (false, Some("removed" | "signature")) => CHANGE_LINES_RISKY,
            (false, Some("body")) => CHANGE_LINES_BODY,
            _ => 0,
        })
        .collect();
    let mut found: Vec<Vec<&ChangeLine>> = vec![Vec::new(); targets.len()];
    let by_key: HashMap<&str, &ResolvedFileInput> =
        files.iter().map(|f| (f.key.as_str(), f)).collect();
    let mut omitted_in: HashMap<&str, Vec<(usize, usize)>> = HashMap::new();
    for o in omitted {
        if let (Some(p), Some(lines)) = (&o.path, o.lines) {
            omitted_in.entry(p).or_default().push(lines);
        }
    }
    // Old spans by the diff's path: a target's (or an omitted one's) removed lines are its own.
    let mut old_in: HashMap<&str, Vec<LineSpan>> = HashMap::new();
    let olds = (targets.iter().enumerate()).filter_map(|(i, t)| Some((t.old.as_ref()?, Some(i))));
    for (o, i) in olds.chain(omitted.iter().filter_map(|o| Some((o.old.as_ref()?, None)))) {
        old_in.entry(&o.key).or_default().push((o.start, o.end, i));
    }
    for d in details {
        for (key, lines) in &d.lines {
            let rel = by_key.get(key.as_str()).map(|f| (&f.rel, &f.safe));
            // This file's spans: a shown target's (each of its overloads) or an omitted one's.
            let mut spans: Vec<LineSpan> = Vec::new();
            if let Some((rel, safe)) = rel {
                let symbols = parsed.get(safe).map_or(&[][..], |(_, f)| &f.symbols);
                // An overload that is a target of its own owns its lines.
                let starts: HashSet<usize> = (targets.iter())
                    .filter(|t| t.path.as_ref() == Some(rel))
                    .filter_map(|t| t.start_line)
                    .collect();
                // A target the diff did not change (a plain one named with it) owns no line.
                for (i, t) in targets.iter().enumerate() {
                    if t.path.as_ref() != Some(rel) || t.change.is_none() {
                        continue;
                    }
                    spans.extend(t.start_line.zip(t.end_line).map(|(a, b)| (a, b, Some(i))));
                    spans.extend(
                        symbols
                            .iter()
                            .filter(|s| {
                                !starts.contains(&s.span.start_line)
                                    && symbol_qualified_name(s) == t.target
                            })
                            .map(|s| (s.span.start_line, s.span.end_line, Some(i))),
                    );
                }
                let here = omitted_in.get(rel.as_str()).map_or(&[][..], Vec::as_slice);
                spans.extend(here.iter().map(|&(a, b)| (a, b, None)));
            }
            // A changed line's place, and for a removed one the line before (a deletion at the
            // end of a file sits after its last line); a removed line's old place first.
            let new_at = innermost(
                &spans,
                lines.iter().flat_map(|dl| [dl.at, dl.at.saturating_sub(1)]),
            );
            let old_spans = old_in.get(key.as_str()).map_or(&[][..], Vec::as_slice);
            let removed = lines.iter().filter(|dl| dl.change.op == "-");
            let old_at = innermost(old_spans, removed.map(|dl| dl.change.line));
            for dl in lines {
                let owner = match dl.change.op {
                    "-" => (old_at(dl.change.line))
                        .or_else(|| new_at(dl.at))
                        .or_else(|| new_at(dl.at.saturating_sub(1))),
                    _ => new_at(dl.at),
                };
                if let Some(Some(i)) = owner {
                    found[i].push(&dl.change);
                }
            }
        }
    }
    let mut left = if focused {
        FOCUS_TOTAL
    } else {
        CHANGE_LINES_TOTAL
    };
    for ((t, all), cap) in targets.iter_mut().zip(found).zip(caps) {
        let shown = share_sides(&all, cap.min(left));
        left -= shown.len();
        t.change_lines_omitted = all.len() - shown.len();
        t.change_lines = shown;
    }
}

/// The innermost of `spans` (the first of equal ones) holding each line `asked`, found span by
/// span: a file of thousands of targets and changed lines costs the lines times their nesting
/// depth, not their product. `Some(None)`: an omitted target's.
/// A target's first and last line, and its index among the shown targets (`None`: omitted).
type LineSpan = (usize, usize, Option<usize>);

fn innermost(
    spans: &[LineSpan],
    asked: impl Iterator<Item = usize>,
) -> impl Fn(usize) -> Option<Option<usize>> {
    let mut asked: Vec<usize> = asked.collect();
    asked.sort_unstable();
    asked.dedup();
    let mut best: Vec<Option<(usize, Option<usize>)>> = vec![None; asked.len()];
    for &(a, b, i) in spans {
        let from = asked.partition_point(|&q| q < a);
        for (q, slot) in asked[from..].iter().zip(&mut best[from..]) {
            if *q > b {
                break;
            }
            if slot.is_none_or(|(len, _)| b - a < len) {
                *slot = Some((b - a, i));
            }
        }
    }
    move |at| Some(best[asked.binary_search(&at).ok()?]?.1)
}

/// At most `cap` of `lines`, in order. A diff lists a block's `-` run before its `+` run, so a
/// cut shares the room between the sides: the first removed lines with the first added ones
/// that replaced them, not removed lines alone.
fn share_sides(lines: &[&ChangeLine], cap: usize) -> Vec<ChangeLine> {
    let removed = lines.iter().filter(|l| l.op == "-").count();
    let added = lines.len() - removed;
    let mut take_removed = removed.min(cap / 2).max(cap.saturating_sub(added));
    let mut take_added = cap - take_removed.min(cap);
    lines
        .iter()
        .filter(|l| {
            let left = if l.op == "-" {
                &mut take_removed
            } else {
                &mut take_added
            };
            let keep = *left > 0;
            *left = left.saturating_sub(1);
            keep
        })
        .map(|l| (*l).clone())
        .collect()
}

/// Lists under each target the definitions its changed lines call.
fn attach_callees(
    root: &Path,
    files: &[ResolvedFileInput],
    parsed: &mut HashMap<PathBuf, (String, crate::ir::FileFacts)>,
    target_impacts: &mut [TargetImpact],
    changed_file_set: &HashSet<String>,
    notes: &mut Vec<String>,
) {
    // Changed lines only: a symbol or a whole file has `code_explore` for its callees.
    let callee_files: Vec<crate::resolve::ChangedFile> = files
        .iter()
        .filter(|f| {
            target_impacts
                .iter()
                .any(|t| t.path.as_ref() == Some(&f.rel))
        })
        .filter_map(|f| {
            let (src, facts) = parsed.remove(&f.safe)?;
            Some((src, facts, f.ranges.clone()?))
        })
        .collect();
    if !callee_files.is_empty() && !cancelled() {
        let (found, capped) = resolve_callees(root, callee_files);
        if capped {
            notes.push(format!(
                "calls from changed lines: only the first {} distinct callees were looked up",
                crate::resolve::MAX_CALLEE_LOOKUPS
            ));
        }
        for (caller, mut def) in found {
            let Some(rel) = files.iter().find(|f| f.safe == caller).map(|f| &f.rel) else {
                continue;
            };
            // The innermost target holding the call line.
            let Some(t) = target_impacts
                .iter_mut()
                .filter(|t| {
                    t.path.as_ref() == Some(rel)
                        && t.start_line
                            .zip(t.end_line)
                            .is_some_and(|(a, b)| a <= def.line && def.line <= b)
                })
                .min_by_key(|t| t.end_line.zip(t.start_line).map(|(b, a)| b - a))
            else {
                continue;
            };
            if t.callees
                .iter()
                .any(|c| c.path == def.path && c.start_line == def.start_line)
            {
                continue;
            }
            def.outside_diff = Some(!changed_file_set.contains(&def.path));
            t.callees.push(def);
        }
    }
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
    unresolved_calls: usize,
    /// The lookup did not search uses of the name (`ExploreResult::uses_note`).
    uses_note: Option<String>,
    /// Calls left out because their argument count fits only an overload the change left alone.
    overload_calls: usize,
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
        vec![word_pattern(owner), ident_boundary_pattern(sym)]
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
    // A constructor named apart from its type is called as the type: `new Cart(..)`, `Cart(..)`.
    let lang = known_rel.as_deref().and_then(path_lang);
    let ctor_owner = (seed.query_name.rsplit_once('.'))
        .filter(|(_, name)| lang.is_some_and(|l| ctor_named_apart(name, l)))
        .map(|(owner, _)| owner);
    let name = ctor_owner.unwrap_or(&seed.query_name);
    // A removed definition is put back in its file (`with_removed_defs`): asked there, its
    // uses resolve to it.
    let home = (seed.old.as_ref().filter(|_| seed.kind == "removed"))
        .map(|o| o.key.as_str())
        .filter(|k| vfs::is_file(&root.join(k)));
    let hop1_query = match known_rel.as_deref().or(home) {
        Some(rel) if !rel.contains(char::is_whitespace) => format!("{rel} {name}"),
        _ => name.to_string(),
    };
    let ctor = ctor_owner.is_some();
    // A removed overload's broken calls are those no surviving sibling accepts; a changed
    // signature's, those the new one no longer accepts.
    let removed_overload = seed.kind == "removed" && seed.overloads.is_some();
    let signature = seed.change == Some("signature");
    let mut hop1 = match removed_overload || signature {
        true => with_overload_misses(|| run_lookup(&hop1_query, root))?,
        false => run_lookup(&hop1_query, root)?,
    };
    // A C++ constructor is called through its type: `User u(..)`, `T x{..}`, `make_unique<T>(..)`.
    if let (Some(LangId::Cpp | LangId::C), Some((owner, member))) =
        (lang, seed.query_name.rsplit_once('.'))
        && owner.rsplit('.').next() == Some(member)
        && let Some(rel) = known_rel.as_deref()
        && let Ok(uses) = run_lookup(&format!("{rel} {member}"), root)
    {
        let builds = |c: &CallResult| constructs(&c.snippet, member);
        hop1.calls.extend(uses.calls.into_iter().filter(builds));
        hop1.test_calls
            .extend(uses.test_calls.into_iter().filter(builds));
        for c in cpp_builds(root, member) {
            let seen = |k: &CallResult| (&k.path, k.line) == (&c.path, c.line);
            if !hop1.calls.iter().chain(&hop1.test_calls).any(seen) {
                match c.is_test {
                    true => hop1.test_calls.push(c),
                    false => hop1.calls.push(c),
                }
            }
        }
    }
    // The removed definitions put back sit on line 0: no survivor.
    let lost_type = hop1.types.iter().any(|t| t.start_line == 0);
    hop1.defs.retain(|d| d.start_line > 0);
    hop1.types.retain(|t| t.start_line > 0);
    // A use inside a removed definition went with it.
    hop1.calls.retain(|c| c.line > 0);
    hop1.test_calls.retain(|c| c.line > 0);
    // A removed field's accessor its file still writes (`setAge`) is a method of its own: its
    // calls do not use the field.
    if let (Some(home), Some((_, field))) = (home, seed.query_name.rsplit_once('.'))
        && let Some(src) = crate::lang::read_source_utf8_or_cp1250(&root.join(home))
    {
        let own = |c: &CallResult| {
            verdict::has_word(&c.snippet, field) || !verdict::accessor_kept(&src, &c.snippet, field)
        };
        hop1.calls.retain(own);
        hop1.test_calls.retain(own);
    }
    // Rust keeps a field and a method of one name apart: `t.title()` calls the method, only
    // `t.title` reads the field.
    if lang == Some(LangId::Rust)
        && seed.kind == "field"
        && let Some((owner, field)) = seed.query_name.rsplit_once('.')
        && (hop1.defs.iter()).any(|d| {
            d.kind == "method"
                && d.name == field
                && (d.owner_type.as_deref()).and_then(|o| o.rsplit('.').next())
                    == owner.rsplit('.').next()
        })
    {
        let reads = |c: &CallResult| {
            let pat = format!(".{field}");
            c.snippet.match_indices(&pat).any(|(i, _)| {
                let after = &c.snippet[i + pat.len()..];
                !after.starts_with(|ch: char| ch.is_alphanumeric() || ch == '_')
                    && !after.trim_start().starts_with(['(', ':'])
            })
        };
        let before = hop1.calls.len() + hop1.test_calls.len();
        hop1.calls.retain(reads);
        hop1.test_calls.retain(reads);
        let dropped = before - hop1.calls.len() - hop1.test_calls.len();
        hop1.total_calls = hop1.total_calls.saturating_sub(dropped);
    }
    // A removed type's methods declared apart (Go receivers, Rust `impl`) still name it; Rust
    // names it once, in the `impl` header that holds them.
    let mut receivers: Vec<CallerRef> = Vec::new();
    for d in (hop1.defs.iter())
        .filter(|d| lost_type && d.owner_type.as_deref() == Some(seed.query_name.as_str()))
    {
        let header = (path_lang(&d.path) == Some(LangId::Rust))
            .then(|| crate::lang::read_source_utf8_or_cp1250(&root.join(&d.path)))
            .flatten()
            .and_then(|src| {
                let rows = src.lines().take(d.start_line.saturating_sub(1)).enumerate();
                let (i, l) = rows
                    .filter(|(_, l)| l.trim_start().starts_with("impl"))
                    .last()?;
                Some((i + 1, l.trim().to_string()))
            });
        let (line, enclosing, snippet, reason) = match header {
            Some((line, l)) => (line, seed.query_name.clone(), l, "impl of the removed type"),
            None => (
                d.start_line,
                format!("{}.{}", seed.query_name, d.name),
                d.signature.clone(),
                "method of the removed type",
            ),
        };
        if !(receivers.iter()).any(|r| (&r.path, r.line) == (&d.path, line)) {
            receivers.push(CallerRef {
                path: d.path.clone(),
                line,
                enclosing,
                depth: 1,
                via: None,
                confidence: "exact",
                reason: reason.to_string(),
                snippet: format::trim_snippet(&snippet),
                outside_diff: false,
                breaking: false,
            });
        }
    }
    let resolved = |r: &CallerRef| {
        let at = |c: &CallResult| (&c.path, c.line) == (&r.path, r.line);
        hop1.calls.iter().chain(&hop1.test_calls).any(at)
    };
    let literals: Vec<CallerRef> = own_literals(&seed, root, lang);
    let receivers = receivers
        .into_iter()
        .chain(literals.into_iter().filter(|r| !resolved(r)))
        .collect::<Vec<_>>();

    if known_rel.is_none()
        && home.is_none()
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
    let own_name = seed.query_name.rsplit('.').next().unwrap_or_default();
    let homonyms = match removed {
        true => {
            (hop1.defs.iter().filter(|d| d.name == own_name).count())
                + (hop1.types.iter().filter(|t| t.name == own_name).count())
        }
        false => 0,
    };
    // A file still defining a removed function's name calls its own one without a receiver.
    let survivor_files: HashSet<String> = hop1
        .defs
        .iter()
        .filter(|d| {
            removed
                && d.owner_type.is_none()
                && d.kind == "function"
                && path_lang(&d.path).is_some_and(own_function_shadows)
        })
        .map(|d| d.path.clone())
        .collect();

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
            seed.kind = def_kind(d);
        } else if let Some(d) = hop1.defs.first() {
            seed.kind = def_kind(d);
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
    let unresolved_calls = hop1.unresolved_out;
    let mut frontier: Vec<(String, String)> = Vec::new();
    let lookup_total =
        (hop1.total_calls > hop1.calls.len() + hop1.test_calls.len()).then_some(hop1.total_calls);

    // A removed overload: the lookup's definitions of the name are its surviving siblings.
    if removed && let Some(ov) = &mut seed.overloads {
        let owner = seed.query_name.rsplit_once('.').map(|(o, _)| o);
        let siblings: Option<Vec<_>> = hop1
            .defs
            .iter()
            .filter(|d| owner.is_none_or(|o| d.owner_type.as_deref() == Some(o)))
            .map(|d| {
                let lang = path_lang(&d.path).filter(|l| overloaded(*l))?;
                let vb = lang == LangId::VisualBasic;
                declared_arities(&d.signature, &d.name, vb)?
                    .first()
                    .copied()
            })
            .collect();
        match siblings {
            // Siblings the diff left alone, as far as this lookup tells.
            Some(s) if !s.is_empty() => ov.untouched = s.into_iter().map(|a| (a, 4)).collect(),
            _ => seed.overloads = None,
        }
    }
    let misses = hop1
        .overload_misses
        .into_iter()
        .filter(|c| match seed.overloads.as_ref() {
            Some(ov) => c.arity.is_some_and(|n| ov.touched_fits(n)),
            None => signature,
        });
    for r in receivers {
        prod_map.insert((r.path.clone(), r.line, r.enclosing.clone()), r);
    }
    let mut overload_calls = 0usize;
    for mut c in hop1.calls.into_iter().chain(hop1.test_calls).chain(misses) {
        // A type constructing itself in its own body (`new Order(..)` in `withStatus`) uses it.
        let own_new = c.reason == "new" && matches!(seed.kind, "class" | "struct");
        if is_inside_seed(&seed, &c.path, c.line) && !own_new || (ctor && c.reason != "new") {
            continue;
        }
        // A call that fits a sibling as well goes to the riskiest change, marked as a guess.
        if let (Some(ov), Some(n)) = (&seed.overloads, c.arity) {
            match ov.claims(n) {
                None => {
                    overload_calls += 1;
                    continue;
                }
                Some(true) => {
                    c.confidence = "probable";
                    c.reason = "argument count fits another overload too".to_string();
                }
                Some(false) => {}
            }
        }
        if !caller_lang_compatible(&c.path, &target_langs)
            || (c.reason == "direct call" && survivor_files.contains(&c.path))
        {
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
                breaking: false,
            });
        } else {
            let outside_diff = !changed_file_set.is_empty() && !changed_file_set.contains(&c.path);
            let passive_type_mention =
                is_type_target && matches!(c.reason.as_str(), "return" | "param" | "local");
            // A receiver of unknown type is a guess: its callers are not the change's.
            let can_expand = !passive_type_mention
                && c.reason != UNKNOWN_RECEIVER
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
                breaking: false,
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
        unresolved_calls,
        uses_note: hop1.uses_note,
        overload_calls,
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
                breaking: false,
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
                breaking: false,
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
        change: state.seed.change,
        total_direct,
        total_transitive,
        total_tests,
        unresolved_calls: state.unresolved_calls,
        direct_callers,
        transitive_callers,
        tests,
        callees: Vec::new(),
        implementors: Vec::new(),
        change_lines: Vec::new(),
        change_lines_omitted: 0,
        old: state.seed.old,
    }
}

/// The owner of `sym` when `sym` is a method without a body that its owner's implementors must
/// define: one in a Java/C#/TypeScript/Kotlin/Go interface, a Rust trait, or one marked `abstract`.
fn abstract_owner(sym: &SymbolDef, facts: &crate::ir::FileFacts, src: &str) -> Option<String> {
    let owner = sym.owner_type.as_deref()?;
    let lang = facts.lang;
    if sym.kind != SymbolKind::Method
        || !matches!(
            lang,
            LangId::Java
                | LangId::CSharp
                | LangId::TypeScript
                | LangId::Rust
                | LangId::Kotlin
                | LangId::Cpp
                | LangId::C
                | LangId::Go
        )
        // `perim?(): number` is optional.
        || sym.signature.contains(&format!("{}?", sym.name))
    {
        return None;
    }
    let text = src.get(sym.span.start_byte..sym.span.end_byte)?;
    let has_body = body_opener(text, false, false, true)
        .and_then(|i| text.get(i..))
        .is_some_and(|t| !t.starts_with(';'));
    let interface = facts.types.iter().any(|t| {
        t.name == owner
            && matches!(t.kind, TypeKind::Interface | TypeKind::Trait)
            && t.span.start_line <= sym.span.start_line
            && sym.span.end_line <= t.span.end_line
    });
    // C++'s pure virtual: `virtual size_t size() const = 0;`.
    let pure = text
        .trim_end()
        .trim_end_matches(';')
        .trim_end()
        .ends_with("= 0");
    let is_abstract = sym.signature.split_whitespace().any(|w| w == "abstract");
    (pure || !has_body && (interface || is_abstract)).then(|| owner.to_string())
}

/// The types implementing `owner` (defined in `rel`) that define no `method`, or with `stale` (its
/// changed signature) still define it in its old form. Direct implementors only, and none when a
/// lookup was capped: a subclass of an abstract implementor, an anonymous class or a lambda is not
/// followed.
fn implementors_missing(
    root: &Path,
    rel: &str,
    owner: &str,
    method: &str,
    judged: &Judged,
) -> (Vec<ImplementorRef>, Vec<CallResult>) {
    let (Ok(types), Ok(defs)) = (
        run_lookup(&format!("{rel} {owner}"), root),
        run_lookup(&format!("{rel} {owner}.{method}"), root),
    ) else {
        return Default::default();
    };
    if defs.total_defs > defs.defs.len() {
        return Default::default();
    }
    if path_lang(rel) == Some(LangId::Go) {
        return go_implementors(root, owner, method, judged, &types);
    }
    let langs: Vec<LangId> = path_lang(rel).into_iter().collect();
    let mut out: Vec<ImplementorRef> = Vec::new();
    for c in types.calls.iter().chain(&types.test_calls) {
        let declared_abstract = c
            .snippet
            .split(|ch: char| !ch.is_alphanumeric())
            .any(|w| matches!(w, "abstract" | "interface" | "trait"));
        if c.reason != "implements"
            || declared_abstract
            || !caller_lang_compatible(&c.path, &langs)
            || out
                .iter()
                .any(|i| i.name == c.enclosing && i.path == c.path)
        {
            continue;
        }
        let decls: Vec<String> = (defs.defs.iter())
            .filter(|d| d.owner_type.as_deref() == Some(&c.enclosing))
            .map(|d| d.signature.clone())
            .collect();
        if verdict::breaks(judged, &Use::Implementor { decls: &decls }) {
            out.push(ImplementorRef {
                path: c.path.clone(),
                line: c.line,
                name: c.enclosing.clone(),
            });
        }
    }
    (out, Vec::new())
}

/// Go types satisfy an interface by their methods alone: the types declaring every method
/// `owner` had (by name) that now lack `method` or define it in its old form. Each breaks where
/// the code converts one it builds to the interface (`iface` its lookup): a variable declared as
/// it, an argument of a function taking it, a return of one returning it, a field holding it;
/// with no such line, its declaration stands for it. Also the uses that may convert one (a value
/// built elsewhere, a call of a function taking the interface): listed, not proven.
fn go_implementors(
    root: &Path,
    owner: &str,
    method: &str,
    judged: &Judged,
    iface: &ExploreResult,
) -> (Vec<ImplementorRef>, Vec<CallResult>) {
    let dir = |p: &str| Path::new(p).parent().map(Path::to_path_buf);
    // The concrete methods named `name`, by their type and package.
    let methods = |name: &str| -> Vec<DefResult> {
        let Ok(found) = run_lookup(name, root) else {
            return Vec::new();
        };
        (found.defs.into_iter())
            .filter(|d| d.signature.starts_with("func") && d.path.ends_with(".go"))
            .filter(|d| d.owner_type.as_deref().is_some_and(|o| o != owner))
            .collect()
    };
    let key = |d: &DefResult| (d.owner_type.clone().unwrap_or_default(), dir(&d.path));
    let mut slots: Vec<CallResult> = (iface.calls.iter().chain(&iface.test_calls))
        .cloned()
        .collect();
    // An interface embedding `owner` (`Store` of `Reader`) takes its implementors as well.
    for u in (iface.calls.iter()).filter(|u| u.reason == "implements") {
        if let Ok(sub) = run_lookup(&format!("{} {}", u.path, u.enclosing), root)
            && (sub.types.iter()).any(|t| t.name == u.enclosing && t.kind == "interface")
        {
            slots.extend(sub.calls.into_iter().chain(sub.test_calls));
        }
    }
    let mut maybe: Vec<CallResult> = Vec::new();
    // Calls of the functions taking the interface may pass an implementor that broke.
    if judged.change != Some("body") {
        let takers: BTreeSet<(String, String)> = (slots.iter())
            .filter(|u| u.reason.contains("param"))
            .map(|u| (u.path.clone(), u.enclosing.clone()))
            .collect();
        for (path, f) in takers.into_iter().take(MAX_IFACE_TAKERS) {
            if let Ok(c) = run_lookup(&format!("{path} {f}"), root) {
                maybe.extend(c.calls.into_iter().chain(c.test_calls));
            }
        }
    }
    // Each type with a file declaring one of its methods.
    let mut types: Option<BTreeMap<(String, Option<PathBuf>), String>> = None;
    for m in (iface.defs.iter()).filter(|d| d.owner_type.as_deref() == Some(owner)) {
        if judged.change == Some("added") && m.name == method {
            continue;
        }
        let have: BTreeMap<_, _> = (methods(&m.name).iter())
            .map(|d| (key(d), d.path.clone()))
            .collect();
        let kept = match types.take() {
            Some(mut t) => {
                t.retain(|k, _| have.contains_key(k));
                t
            }
            None => have,
        };
        if kept.is_empty() {
            return (Vec::new(), maybe);
        }
        types = Some(kept);
    }
    let own = methods(method);
    let last = |e: &str| e.rsplit('.').next().unwrap_or(e).to_string();
    let mut out = Vec::new();
    for ((ty, at), file) in types.unwrap_or_default() {
        let decls: Vec<String> = (own.iter())
            .filter(|d| key(d) == (ty.clone(), at.clone()))
            .map(|d| d.signature.clone())
            .collect();
        if !verdict::breaks(judged, &Use::Implementor { decls: &decls }) {
            continue;
        }
        let Ok(built) = run_lookup(&format!("{file} {ty}"), root) else {
            continue;
        };
        let converted = |b: &CallResult| {
            slots.iter().any(|u| {
                let f = last(&u.enclosing);
                let field = u.snippet.split_whitespace().next().unwrap_or("");
                u.reason.contains("local") && (&u.path, u.line) == (&b.path, b.line)
                    || u.reason.contains("param") && b.snippet.contains(&format!("{f}("))
                    || u.reason.contains("return")
                        && u.enclosing == b.enclosing
                        && b.snippet.trim_start().starts_with("return")
                    || u.reason == "field"
                        && (b.snippet.contains(&format!("{field}:"))
                            || b.snippet.contains(&format!(".{field} =")))
            })
        };
        let mut builds: Vec<CallResult> = (built.calls.iter().chain(&built.test_calls))
            .filter(|b| b.reason == "new")
            .cloned()
            .collect();
        // `func NewMem() *Mem`: its callers build one too.
        let ctors: Vec<&CallResult> = (built.calls.iter())
            .filter(|b| b.reason == "return" && !b.enclosing.contains('.'))
            .collect();
        for f in &ctors {
            if let Ok(c) = run_lookup(&format!("{} {}", f.path, f.enclosing), root) {
                builds.extend(c.calls.into_iter().chain(c.test_calls));
            }
        }
        builds.retain(|b| !(ctors.iter()).any(|f| f.enclosing == b.enclosing && f.path == b.path));
        let (sites, rest): (Vec<CallResult>, Vec<CallResult>) =
            builds.into_iter().partition(|b| converted(b));
        maybe.extend(rest);
        let sites: Vec<ImplementorRef> = (sites.iter())
            .map(|b| ImplementorRef {
                path: b.path.clone(),
                line: b.line,
                name: ty.clone(),
            })
            .collect();
        match (sites.is_empty(), built.types.iter().find(|t| t.name == ty)) {
            (false, _) => out.extend(sites),
            (true, Some(t)) => out.push(ImplementorRef {
                path: t.path.clone(),
                line: t.start_line,
                name: ty.clone(),
            }),
            (true, None) => {}
        }
    }
    (out, maybe)
}

/// The lines building a C++ `name` (`User u(..)`, `Repo r;`, `make_unique<User>(..)`), read as
/// text with no enclosing function. shortcut: lookups miss such declarations; drop this once
/// the resolver reports them.
fn cpp_builds(root: &Path, name: &str) -> Vec<CallResult> {
    let pat = ident_boundary_pattern(name);
    let Ok(scan) = find_candidate_files(root, &pat, &all_extensions(), PER_LOOKUP_MAX_RESULTS)
    else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for file in scan.files {
        let path = rel_path_slash(root, &file);
        if !path_lang(&path).is_some_and(|l| matches!(l, LangId::Cpp | LangId::C)) {
            continue;
        }
        let Some(src) = crate::lang::read_source_utf8_or_cp1250(&file) else {
            continue;
        };
        let is_test = is_non_prod_path(Path::new(&path));
        out.extend(
            (src.lines().enumerate())
                .filter(|(_, row)| constructs(row, name))
                .map(|(i, row)| CallResult {
                    path: path.clone(),
                    line: i + 1,
                    enclosing: String::new(),
                    confidence: "possible",
                    reason: "new".to_string(),
                    snippet: format::trim_snippet(row),
                    is_test,
                    arity: None,
                }),
        );
    }
    out
}

/// Whether type `owner` in `f` declares a field `name`.
fn kept_field(f: &crate::ir::FileFacts, owner: &str, name: &str) -> bool {
    (f.types.iter())
        .filter(|t| t.name.rsplit('.').next() == Some(owner))
        .any(|t| t.fields.iter().any(|d| d.name == name))
}

/// Whether `row` calls `needle` (`self.store(`, `self.get::<T>(`), not only reads it.
fn called(row: &str, needle: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    row.match_indices(needle).any(|(i, _)| {
        let after = &row[i + needle.len()..];
        !row[..i].ends_with(word) && after.trim_start().starts_with(['(', ':'])
    })
}

/// The lines of a Rust or Go struct's own file that may build it by a literal (`User { .. }`,
/// `Self { .. }` in its `impl`), whose members changed: lookups leave a type's own file out.
fn own_literals(seed: &TargetSeed, root: &Path, lang: Option<LangId>) -> Vec<CallerRef> {
    let (Some(rel), Some(shape), Some(lang)) = (&seed.rel_path, &seed.shape, lang) else {
        return Vec::new();
    };
    let rust = lang == LangId::Rust;
    // A literal breaks on its own line only by a member it must now name or a new order; one
    // naming a lost member breaks on that member's line, which this line scan cannot tell.
    let fresh = !shape.fresh.is_empty() || shape.reordered;
    if seed.kind != "struct" || !matches!(lang, LangId::Rust | LangId::Go) || !fresh {
        return Vec::new();
    }
    let Some(src) = crate::lang::read_source_utf8_or_cp1250(&root.join(rel)) else {
        return Vec::new();
    };
    let name = seed.query_name.as_str();
    (literal_lines(&src, name, rust).into_iter())
        .filter(|&(line, _)| !is_inside_seed(seed, rel, line))
        .map(|(line, l)| CallerRef {
            path: rel.clone(),
            line,
            enclosing: String::new(),
            depth: 1,
            via: None,
            confidence: "exact",
            reason: "new".to_string(),
            snippet: format::trim_snippet(l),
            outside_diff: false,
            breaking: false,
        })
        .collect()
}

/// The lines of `src`, a Rust or Go struct `name`'s own file, that may open a literal of it
/// (`Self { .. }` in its own `impl` too), with their text.
fn literal_lines<'s>(src: &'s str, name: &str, rust: bool) -> Vec<(usize, &'s str)> {
    let decl = [
        "impl", "pub", "struct", "enum", "trait", "type", "fn", "func",
    ];
    (src.lines().enumerate())
        .filter(|&(i, l)| {
            let first = l.split_whitespace().next().unwrap_or("");
            let named = verdict::has_word(l, name)
                || rust && verdict::has_word(l, "Self") && {
                    // `Self` is this type only inside its own `impl`.
                    let header = src.lines().take(i).filter(|h| h.starts_with("impl")).last();
                    header.is_some_and(|h| {
                        let h = h.split_once('{').map_or(h, |(h, _)| h);
                        verdict::has_word(h.rsplit(" for ").next().unwrap_or(h), name)
                    })
                };
            named && l.contains('{') && !decl.contains(&first)
        })
        .map(|(i, l)| (i + 1, l))
        .collect()
}

/// The `use` lines of Rust files importing removed definition `name` (`pub use model::Book;`,
/// `use crate::{Book, Member};`): one no longer resolves, a re-export's too.
fn use_lines(seed: &TargetSeed, root: &Path, changed: &HashSet<String>) -> Vec<CallerRef> {
    let name = seed.query_name.as_str();
    let rust = (seed.old.as_ref()).is_some_and(|o| path_lang(&o.key) == Some(LangId::Rust));
    if seed.change != Some("removed") || name.contains('.') || !rust {
        return Vec::new();
    }
    let pat = ident_boundary_pattern(name);
    let Ok(scan) = find_candidate_files(root, &pat, &["rs"], PER_LOOKUP_MAX_RESULTS) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for file in scan.files {
        let Some(src) = crate::lang::read_source_utf8_or_cp1250(&file) else {
            continue;
        };
        let imported = parse_file(&file, src.as_bytes())
            .is_some_and(|f| f.imports.iter().any(|i| i.original_name == name));
        if !imported {
            continue;
        }
        let path = rel_path_slash(root, &file);
        let mut within = false;
        for (i, l) in src.lines().enumerate() {
            let t = l.trim_start();
            let t = t.strip_prefix("pub").map_or(t, |r| {
                let r = r.trim_start();
                r.strip_prefix('(')
                    .and_then(|r| Some(r[r.find(')')? + 1..].trim_start()))
                    .unwrap_or(r)
            });
            within |= t.starts_with("use ");
            if within && verdict::has_word(l, name) {
                out.push(CallerRef {
                    path: path.clone(),
                    line: i + 1,
                    enclosing: String::new(),
                    depth: 1,
                    via: None,
                    confidence: "exact",
                    reason: "import".to_string(),
                    snippet: format::trim_snippet(l),
                    outside_diff: !changed.is_empty() && !changed.contains(&path),
                    breaking: false,
                });
            }
            within &= !l.contains(';');
        }
    }
    out
}

/// The lines naming changed member `m` of a Rust or Go struct as a key of a literal of it (`Book
/// { pages: 10, .. }`, `Self { genre }`, Go's `Book{Pages: 10}`): in its own file and where its
/// lookup builds one. A removed member breaks each; a retyped one only a literal value of a kind
/// its old type took and its new one does not.
fn member_literals(seed: &TargetSeed, root: &Path, changed: &HashSet<String>) -> Vec<CallerRef> {
    let rel = (seed.rel_path.as_ref()).or(seed.old.as_ref().map(|o| &o.key));
    let (Some(rel), Some((owner, member))) = (rel, seed.query_name.rsplit_once('.')) else {
        return Vec::new();
    };
    let lang = path_lang(rel);
    let rust = lang == Some(LangId::Rust);
    if !matches!(lang, Some(LangId::Rust | LangId::Go))
        || !matches!(seed.change, Some("removed"))
            && !(seed.change == Some("signature") && seed.retyped.is_some())
    {
        return Vec::new();
    }
    let mut sources: HashMap<String, Option<String>> = HashMap::new();
    let mut read = |p: &str| {
        (sources.entry(p.to_string()))
            .or_insert_with(|| crate::lang::read_source_utf8_or_cp1250(&root.join(p)))
            .clone()
    };
    let mut sites: Vec<(String, usize, String, &str)> = Vec::new();
    let src = read(rel);
    // A removed method beside a kept field of its name: the literal keys set the field.
    let owner_name = owner.rsplit('.').next().unwrap_or(owner);
    if seed.change == Some("removed")
        && let Some(src) = &src
        && parse_file(&root.join(rel), src.as_bytes())
            .is_some_and(|f| kept_field(&f, owner_name, member))
    {
        return Vec::new();
    }
    if let Some(src) = src {
        sites.extend(
            (literal_lines(&src, owner, rust).into_iter()).flat_map(|(n, _)| {
                [
                    (rel.clone(), n, String::new(), owner),
                    (rel.clone(), n, String::new(), "Self"),
                ]
            }),
        );
    }
    if let Ok(found) = run_lookup(&format!("{rel} {owner}"), root) {
        sites.extend(
            (found.calls.iter().chain(&found.test_calls))
                .filter(|c| c.reason == "new" && c.path != *rel)
                .map(|c| (c.path.clone(), c.line, c.enclosing.clone(), owner)),
        );
    }
    let mut out: Vec<CallerRef> = Vec::new();
    for (path, line, enclosing, name) in sites {
        let Some(src) = read(&path) else {
            continue;
        };
        for (_, at, value) in verdict::literal_keys(&src, line, name)
            .into_iter()
            .filter(|k| k.0 == member)
        {
            if out.iter().any(|c| (&c.path, c.line) == (&path, at)) {
                continue;
            }
            let fits = (seed.retyped.as_ref()).is_none_or(|(old, new)| {
                verdict::retyped_literal(&value, old, new, lang.unwrap_or(LangId::Rust))
            });
            out.push(CallerRef {
                path: path.clone(),
                line: at,
                enclosing: enclosing.clone(),
                depth: 1,
                via: None,
                confidence: "exact",
                reason: (if fits { "literal key" } else { VALUE_UNREAD }).to_string(),
                snippet: format::trim_snippet(src.lines().nth(at - 1).unwrap_or("")),
                outside_diff: !changed.is_empty() && !changed.contains(&path),
                breaking: false,
            });
        }
    }
    out
}

/// The methods of `owner`'s direct subtypes that override its `method` (defined in `rel`) by
/// mark (`@Override`, `override`, a Rust `impl Trait for`) and that its removal or new
/// parameters leave overriding nothing: a compile error. An unmarked namesake still compiles.
fn overriders(
    root: &Path,
    rel: &str,
    owner: &str,
    method: &str,
    subs: &[(String, String)],
    judged: &Judged,
    source: &mut dyn FnMut(&str) -> Option<Rc<str>>,
) -> Vec<ImplementorRef> {
    if subs.is_empty() {
        return Vec::new();
    }
    let Ok(defs) = run_lookup(&format!("{rel} {owner}.{method}"), root) else {
        return Vec::new();
    };
    let mut out: Vec<ImplementorRef> = Vec::new();
    for (path, sub) in subs {
        for d in (defs.defs.iter())
            .filter(|d| &d.path == path && d.owner_type.as_deref() == Some(sub.as_str()))
        {
            let marked = source(&d.path).is_some_and(|src| overrides(&src, d.start_line, owner));
            let decls = [d.signature.clone()];
            if marked && verdict::breaks(judged, &Use::Implementor { decls: &decls }) {
                out.push(ImplementorRef {
                    path: d.path.clone(),
                    line: d.start_line,
                    name: sub.clone(),
                });
            }
        }
    }
    // Still declared above `owner`, it is still overridden.
    if !out.is_empty() && inherited(root, rel, owner, method, source) {
        out.clear();
    }
    out
}

/// Whether a type above `owner` (defined in `rel`), as the code is now, declares `method`, or may:
/// one outside the repository cannot be told, and a Java class extends `Object`.
fn inherited(
    root: &Path,
    rel: &str,
    owner: &str,
    method: &str,
    source: &mut dyn FnMut(&str) -> Option<Rc<str>>,
) -> bool {
    let object = ["equals", "hashCode", "toString", "clone", "finalize"];
    if path_lang(rel) == Some(LangId::Java) && object.contains(&method) {
        return true;
    }
    let base = |t: &str| {
        let t = t.split('<').next().unwrap_or(t).trim();
        t.rsplit(['.', ':']).next().unwrap_or(t).to_string()
    };
    let owner = base(owner);
    let mut queue = vec![(rel.to_string(), owner.clone())];
    let mut seen: HashSet<String> = HashSet::new();
    while let Some((path, ty)) = queue.pop() {
        if !seen.insert(ty.clone()) {
            continue;
        }
        let Ok(found) = run_lookup(&format!("{path} {ty}"), root) else {
            return true;
        };
        let Some(t) = found.types.iter().find(|t| base(&t.name) == ty) else {
            return true;
        };
        if ty != owner {
            let file = source(&t.path).and_then(|s| parse_file(Path::new(&t.path), s.as_bytes()));
            let Some(file) = file else {
                return true;
            };
            let owned = |s: &&SymbolDef| s.owner_type.as_deref().map(base) == Some(ty.clone());
            if file.symbols.iter().filter(owned).any(|s| s.name == method) {
                return true;
            }
        }
        queue.extend(t.supertypes.iter().map(|s| (t.path.clone(), base(s))));
    }
    false
}

/// The types that extend or implement `owner` (defined in `rel`): (path, name).
fn direct_subtypes(root: &Path, rel: &str, owner: &str) -> Vec<(String, String)> {
    let Ok(types) = run_lookup(&format!("{rel} {owner}"), root) else {
        return Vec::new();
    };
    (types.calls.into_iter().chain(types.test_calls))
        .filter(|c| c.reason == "implements")
        .map(|c| (c.path, c.enclosing))
        .collect()
}

/// Whether the method declared on `line` of `src` says it overrides: `@Override` or `override`
/// on the line or the one above, or a Rust `impl` block for trait `owner` holding it.
fn overrides(src: &str, line: usize, owner: &str) -> bool {
    let lines: Vec<&str> = src.lines().collect();
    let at = line.saturating_sub(1);
    let near = lines.get(at.saturating_sub(1)..=at).unwrap_or_default();
    let marked = near
        .iter()
        .any(|l| l.contains("@Override") || verdict::has_word(l, "override"));
    let rust_impl = (lines.get(..at).unwrap_or_default().iter().rev())
        .find(|l| l.trim_start().starts_with("impl"))
        .is_some_and(|l| l.contains(" for ") && verdict::has_word(l, owner));
    marked || rust_impl && line > 0
}

/// Whether the call on `line`, through its closing parenthesis when `src` is known, touches a
/// changed line: a call the diff edited (or one of its argument lines) may fit the new form.
fn call_touches_ranges(line: usize, src: Option<&str>, ranges: &[(usize, usize)]) -> bool {
    let end = src.map_or(line, |s| call_end_line(s, line));
    ranges.iter().any(|&(a, b)| {
        if b < a {
            // A deletion point: lines went missing between `a - 1` and `a`.
            line < a && a <= end
        } else {
            a <= end && line <= b
        }
    })
}

/// The line closing the parentheses opened from `line` on (at most 30 lines; else `line`).
fn call_end_line(src: &str, line: usize) -> usize {
    let (mut open, mut close) = (0usize, 0usize);
    for (i, text) in src
        .lines()
        .skip(line.saturating_sub(1))
        .take(30)
        .enumerate()
    {
        open += text.matches('(').count();
        close += text.matches(')').count();
        if close >= open {
            return line + i;
        }
    }
    line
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

/// Whether `start..=end` overlaps one of `ranges`, which are sorted and disjoint (as
/// `merge_ranges` and `code_ranges` leave them), so that their ends rise too: a search, not a
/// scan, for a file with thousands of them.
fn span_matches_ranges(start: usize, end: usize, ranges: Option<&[(usize, usize)]>) -> bool {
    match ranges {
        None => true,
        Some(rs) => {
            let i = rs.partition_point(|&(_, b)| b < start);
            rs.get(i).is_some_and(|&(a, _)| a <= end)
        }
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

/// The contract of a declaration the diff left alone: the calls it takes as it is.
fn unchanged_contract(src: &str, sym: &SymbolDef, lang: LangId) -> Option<Contract> {
    let text = src.get(sym.span.start_byte..sym.span.end_byte)?;
    let colon = lang == LangId::Python;
    let eol = matches!(lang, LangId::Ruby | LangId::Lua | LangId::Elixir);
    let head = text.get(..body_opener(text, colon, eol, true).unwrap_or(text.len()))?;
    unchanged(head, &sym.name, lang)
}

fn symbol_qualified_name(sym: &SymbolDef) -> String {
    match sym.owner_type.as_deref() {
        Some(owner) => format!("{owner}.{}", sym.name),
        None => sym.name.clone(),
    }
}

/// A variable a type owns in code is a field, property or enum member; a config key stays one.
fn symbol_kind(kind: SymbolKind, owned: bool) -> &'static str {
    match kind {
        SymbolKind::Method => "method",
        SymbolKind::Function => "function",
        SymbolKind::Constructor => "constructor",
        SymbolKind::Test => "test",
        SymbolKind::Variable if owned => "field",
        SymbolKind::Variable => "variable",
    }
}

fn def_kind(d: &DefResult) -> &'static str {
    let code = path_lang(&d.path).is_some_and(|l| !l.is_config());
    if d.kind == "variable" && d.owner_type.is_some() && code {
        "field"
    } else {
        d.kind
    }
}

/// Lombok's generated members (`getName()` on the field's line, `log` on `@Slf4j`).
fn is_synthetic(sym: &SymbolDef) -> bool {
    sym.signature.ends_with("// lombok")
}

/// Languages whose field accesses (`x.field`) the resolver types. Elsewhere, and for Rust enum
/// variants (`Mode::Fast` is no field access), a changed member stands for its type.
fn field_targets(lang: LangId, kind: TypeKind) -> bool {
    match lang {
        LangId::Rust => kind != TypeKind::Enum,
        LangId::CSharp
        | LangId::Java
        | LangId::TypeScript
        | LangId::JavaScript
        | LangId::Python
        | LangId::Go
        | LangId::Kotlin
        | LangId::Scala => true,
        _ => false,
    }
}

/// Removed first, added last: the order the target cap keeps them in.
fn change_rank(change: Option<&str>) -> u8 {
    match change {
        Some("removed") => 0,
        Some("signature") => 1,
        Some("added" | "moved") => 3,
        _ => 2,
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

#[cfg(test)]
mod tests {
    use super::diff::normalize_diff_header_path;
    use super::*;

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
            assert!(matches!(
                inputs[..],
                [ImpactInput::File { .. }, ImpactInput::Diff(_)]
            ));
        }
        // A BOM that reached the text some other way (stdin) is dropped as well.
        assert!(diff_inputs(&format!("\u{feff}{diff}"), "t").is_ok());
        // A cp1250 file's lines read as the file does; UTF-8 lines of other files stay UTF-8.
        let mixed = [&b"-void Ulo\x9Eit()\r\n"[..], "+é\n".as_bytes()].concat();
        assert_eq!(decode_diff_bytes(mixed), "-void Uložit()\r\n+é\n");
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
