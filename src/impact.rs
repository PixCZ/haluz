use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

use serde::Serialize;

use crate::ir::{FieldDef, LangId, Span, SymbolDef, SymbolKind, TypeDef, TypeKind, eq_ignore_case};
use crate::lang::{all_extensions, for_path, parse_files_parallel};
use crate::resolve::{
    CalleeDef, DefResult, ExploreRequest, ExploreResult, explore_in_root, find_repo_root,
    ident_boundary_pattern, is_broad_directory, own_function_shadows, plain_path, resolve_callees,
    with_overload_misses,
};
use crate::sandbox::{missing_within_root, validate_path_within_root};
use crate::search::{
    cancelled, is_non_prod_path, mentioned_words, prescan_patterns, with_scan_cache, word_pattern,
};
use crate::vfs;

mod diff;
mod format;
mod overloads;

pub use diff::{ChangeLine, DiffDetail, parse_unified_diff};
use diff::{body_opener, change_kind, code_ranges, is_code_path, removed_field};
use overloads::{Contract, Overloads, ctor_named_apart, declared_arities, overloaded, split};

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
    /// Diff only: "added", "signature", "body" or "removed".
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
    /// Targets past the cap, riskiest first, to ask for in a second query (the first
    /// `MAX_OMITTED_LISTED`; `truncated_targets` counts them all).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub omitted_targets: Vec<String>,
    /// `omitted_targets` with their files, for the text answer.
    #[serde(skip)]
    pub omitted: Vec<OmittedTarget>,
    pub total_direct_callers: usize,
    pub total_transitive_callers: usize,
    pub total_tests: usize,
    pub outside_diff_callers: usize,
    /// Direct callers, on lines the diff did not touch, of targets whose signature changed or
    /// that were removed, plus implementors missing an added abstract method.
    pub breaking_callers: usize,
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
    /// How a diff changed it: "added", "signature", "body" or "removed".
    change: Option<&'static str>,
    /// For a field: its type, used when no access of the field resolves.
    fallback: Option<Box<TargetSeed>>,
    /// A method whose owner has overloads the change left alone (a removed one's siblings are
    /// filled in from its lookup).
    overloads: Option<Overloads>,
    /// A changed signature's old and new parameters: which calls it breaks.
    contract: Option<Box<Contract>>,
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
    let mut set = build_seeds(
        &inputs.files,
        &details,
        inputs.removed,
        inputs.symbols,
        &mut notes,
    );
    let focused = !focus.is_empty();
    if focused {
        focus_seeds(&mut set, &focus, &details, root, ceiling, &mut notes);
    }
    let unreferenced = unreferenced_removed(&mut set.seeds, root);
    let omitted = cap_targets(&mut set.seeds, &mut notes);
    removed_overloads(&mut set.seeds, &details);
    let truncated_targets = omitted.len();
    // `truncated_targets` keeps the total: tens of thousands of names cost an agent too much.
    let omitted_targets = omitted
        .iter()
        .take(MAX_OMITTED_LISTED)
        .map(|o| o.name.clone())
        .collect();
    let mut run = init_targets(
        std::mem::take(&mut set.seeds),
        unreferenced,
        root,
        &inputs.changed_file_set,
        &mut notes,
    )?;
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
    } = run;
    let totals = summarize_targets(
        states,
        &type_changes,
        &set,
        &inputs.files,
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

    let total_direct_callers: usize = target_impacts.iter().map(|t| t.total_direct).sum();
    let total_transitive_callers: usize = target_impacts.iter().map(|t| t.total_transitive).sum();
    let total_tests: usize = target_impacts.iter().map(|t| t.total_tests).sum();
    let targets_without_nearby_tests: Vec<String> = target_impacts
        .iter()
        .filter(|t| t.total_tests == 0 && !matches!(t.kind, "variable" | "field"))
        .map(|t| t.target.clone())
        .collect();

    // A capped expansion means many transitive callers: only a contract change breaks those.
    let capped = expansion_capped || frontier_trimmed || hop_trimmed;
    let blast_radius = if totals.radius_files > 8
        || totals.radius_callers > 20
        || (capped && totals.contract_change)
    {
        "high"
    } else if totals.radius_files > 2 || totals.radius_callers > 5 {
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
        omitted_targets,
        omitted,
        total_direct_callers,
        total_transitive_callers,
        total_tests,
        outside_diff_callers: totals.outside_diff_callers,
        breaking_callers: totals.breaking_callers,
        targets_without_nearby_tests,
        changed_files: inputs.changed_files,
        changed_tests,
        affected_files: totals.affected_files,
        targets: target_impacts,
        notes,
        focus: focus_query(&req.raw_query),
        focused,
    })
}

/// The request's inputs checked against the root, with notes on the paths skipped.
struct ResolvedInputs {
    symbols: Vec<String>,
    removed: Vec<String>,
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
    let mut removed_inputs: Vec<String> = Vec::new();
    let mut file_inputs: Vec<ResolvedFileInput> = Vec::new();
    let mut changed_files: Vec<String> = Vec::new();
    let mut changed_file_set: HashSet<String> = HashSet::new();

    let mut missing_paths: Vec<&str> = Vec::new();
    for inp in &req.inputs {
        match inp {
            ImpactInput::Symbol(s) => symbol_inputs.push(s.clone()),
            ImpactInput::Removed(s) => removed_inputs.push(s.clone()),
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
        removed: removed_inputs,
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
    // Added methods without a body in an interface, trait or abstract class, by target and file:
    // the owner their implementors must now define them in.
    abstract_added: HashMap<(String, String), String>,
    /// Changed files kept parsed for the callees of their changed lines.
    parsed: HashMap<PathBuf, (String, crate::ir::FileFacts)>,
}

fn build_seeds(
    files: &[ResolvedFileInput],
    details: &[&DiffDetail],
    removed: Vec<String>,
    symbols: Vec<String>,
    notes: &mut Vec<String>,
) -> SeedSet {
    const SEED_PARSE_BATCH: usize = 64;
    let mut set = SeedSet::default();
    for batch in files.chunks(SEED_PARSE_BATCH) {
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
        let parsed_map: HashMap<PathBuf, (String, crate::ir::FileFacts)> =
            parse_files_parallel(&parse_paths, None)
                .into_iter()
                .map(|(p, src, facts)| (p, (src, facts)))
                .collect();

        for input in batch {
            let ResolvedFileInput { safe, rel, .. } = input;
            if for_path(safe).is_none() {
                notes.push(format!("unsupported language (no AST symbols): {rel}"));
                continue;
            }
            let Some((src, facts)) = parsed_map.get(safe) else {
                notes.push(format!("could not parse file: {rel}"));
                continue;
            };
            seed_file(&mut set, input, src, facts, details, notes);
        }
        set.parsed.extend(
            parsed_map
                .into_iter()
                .filter(|(p, _)| batch.iter().any(|f| &f.safe == p && f.ranges.is_some())),
        );
    }

    // A name the changed lines still define (a declaration re-wrapped over lines the diff
    // does not read as one) is no removal.
    let defined: HashSet<String> = set.seeds.iter().map(|s| s.query_name.clone()).collect();
    for name in removed {
        if !defined.contains(&name) && set.seen_seeds.insert((name.clone(), None)) {
            set.seeds.push(TargetSeed {
                kind: "removed",
                rel_path: None,
                start_line: None,
                end_line: None,
                change: Some("removed"),
                fallback: None,
                overloads: None,
                contract: None,
                query_name: name,
            });
        }
    }
    for sym in symbols {
        if set.seen_seeds.insert((sym.clone(), None)) {
            set.seeds.push(TargetSeed::symbol(sym));
        }
    }
    set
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
    // A removed definition is in the file its old lines are in, at the new file's lines after them.
    let mut removed_at: HashMap<&str, Vec<(&str, usize)>> = HashMap::new();
    for d in details {
        for (file, ls) in &d.lines {
            for l in ls {
                if let Some(q) = l.def.and_then(|k| d.defs.get(k)) {
                    removed_at.entry(q).or_default().push((file, l.at));
                }
            }
        }
    }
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
    }
    let items: Vec<Item> = focus
        .iter()
        .map(|&(name, ranges)| {
            let f = name.trim_start_matches("./").replace('\\', "/");
            let path_like =
                ranges.is_some() || f.contains('/') || for_path(Path::new(&f)).is_some();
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
        None => {
            let at = removed_at
                .get(s.query_name.as_str())
                .map_or(&[][..], Vec::as_slice);
            at.iter()
                .any(|&(p, l)| in_file(it, p) && overlaps(it, l, l))
                || (it.ranges.is_none()
                    && named(&it.f, &s.query_name, at.iter().any(|&(p, _)| ci(p))))
        }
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
                    Some((_, src, facts)) => seed_file(set, input, src, facts, &[], notes),
                    None => notes.push(format!("could not parse file: {}", input.rel)),
                }
            }
            _ if it.ranges.is_some()
                || it.f.contains('/')
                || for_path(Path::new(&it.f)).is_some() =>
            {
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

fn indent_len(line: &str) -> usize {
    line.len() - line.trim_start().len()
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

/// Seeds the targets a changed file defines on its changed lines and records its changed tests.
fn seed_file(
    set: &mut SeedSet,
    input: &ResolvedFileInput,
    src: &str,
    facts: &crate::ir::FileFacts,
    details: &[&DiffDetail],
    notes: &mut Vec<String>,
) {
    let ResolvedFileInput {
        safe,
        rel,
        key,
        ranges,
    } = input;
    let SeedSet {
        seeds,
        seen_seeds,
        changed_tests,
        seen_changed_tests,
        abstract_added,
        ..
    } = set;
    let is_test_file = is_non_prod_path(Path::new(rel));
    let mut matched_any = false;
    let mut touched: Vec<&SymbolDef> = Vec::new();
    // Config keys have no signature to tell from a body.
    let diff = details
        .iter()
        .find_map(|d| d.files.get(key).map(|f| (f, *d)))
        .filter(|_| is_code_path(safe));
    let raw_change = |name: &str, span: &Span, member: bool, whole: bool| match diff {
        Some((file, d)) => {
            let (kind, contract) = change_kind(name, span, src, facts.lang, member, whole, file, d);
            (Some(kind), contract)
        }
        None => (None, None),
    };
    let whole = |td: &TypeDef| matches!(td.kind, TypeKind::TypeAlias | TypeKind::Enum);
    let added_types: Vec<(usize, usize)> = facts
        .types
        .iter()
        .filter(|td| raw_change(&td.name, &td.span, false, whole(td)).0 == Some("added"))
        .map(|td| (td.span.start_line, td.span.end_line))
        .collect();
    // A member of an added type is new, even when its name was used before elsewhere.
    let change = |name: &str, span: &Span, member: bool, whole: bool| {
        if added_types
            .iter()
            .any(|&(a, b)| a <= span.start_line && span.end_line <= b)
        {
            return (Some("added"), None);
        }
        raw_change(name, span, member, whole)
    };
    let type_ranges = match (ranges, diff) {
        (Some(r), Some((file, _))) => Some(code_ranges(r, src, file, facts.lang)),
        _ => ranges.clone(),
    };

    for sym in &facts.symbols {
        let span = decorated(sym.span, src);
        if !span_matches_ranges(span.start_line, span.end_line, ranges.as_deref()) {
            continue;
        }
        // Lombok's generated accessors sit on their field, whose target finds their calls.
        if is_synthetic(sym) {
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
            if seen_changed_tests.insert((rel.clone(), qname.clone(), sym.span.start_line)) {
                changed_tests.push(ChangedTestRef {
                    path: rel.clone(),
                    name: qname,
                    start_line: sym.span.start_line,
                    end_line: sym.span.end_line,
                });
            }
        } else {
            if matches!(
                sym.kind,
                SymbolKind::Method | SymbolKind::Function | SymbolKind::Constructor
            ) {
                touched.push(sym);
            }
            let member = sym.kind == SymbolKind::Variable;
            let (kind, contract) = change(&sym.name, &span, member, false);
            if kind == Some("added")
                && let Some(owner) = abstract_owner(sym, facts, src)
            {
                abstract_added.insert((qname.clone(), rel.clone()), owner);
            }
            if seen_seeds.insert((qname.clone(), Some(rel.clone()))) {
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
                    fallback: None,
                    overloads: None,
                    contract,
                });
            } else if let Some(s) = seeds
                .iter_mut()
                .rev()
                .find(|s| s.query_name == qname && s.rel_path.as_deref() == Some(rel.as_str()))
            {
                // Overloads share one target (callers are found by name): the riskiest
                // change speaks for them, and one contract cannot judge their calls unless
                // they changed alike (Pascal's declaration and its implementation).
                if change_rank(kind) < change_rank(s.change) {
                    s.change = kind;
                }
                if kind != Some("added") && s.contract != contract {
                    s.contract = None;
                }
            }
        }
    }

    // Overloads the diff left alone (same owner, same file) are other targets' business.
    if overloaded(facts.lang) {
        // Each name's definitions, grouped once: thousands of methods in a file cost no square.
        let mut by_name: HashMap<String, (Vec<&SymbolDef>, Vec<&SymbolDef>)> = HashMap::new();
        let here_spans: HashSet<(usize, usize)> = touched
            .iter()
            .map(|t| (t.span.start_byte, t.span.end_byte))
            .collect();
        for t in &touched {
            by_name
                .entry(symbol_qualified_name(t))
                .or_default()
                .0
                .push(t);
        }
        for s in facts
            .symbols
            .iter()
            .filter(|s| !here_spans.contains(&(s.span.start_byte, s.span.end_byte)))
        {
            by_name
                .entry(symbol_qualified_name(s))
                .or_default()
                .1
                .push(s);
        }
        for seed in seeds
            .iter_mut()
            .filter(|s| s.rel_path.as_deref() == Some(rel.as_str()) && s.overloads.is_none())
        {
            let Some((here, others)) = by_name.get(&seed.query_name) else {
                continue;
            };
            let old = diff.map(|(file, _)| file.removed_text());
            let vb = facts.lang == LangId::VisualBasic;
            seed.overloads = split(src, here, others, seed.change == Some("signature"), old, vb);
        }
    }

    if !is_test_file {
        for td in &facts.types {
            let inner: Vec<(usize, usize)> = facts
                .symbols
                .iter()
                .filter(|s| {
                    !is_synthetic(s)
                        && s.span.start_line >= td.span.start_line
                        && s.span.end_line <= td.span.end_line
                })
                .map(|s| decorated(s.span, src))
                .map(|s| (s.start_line, s.end_line))
                .collect();
            let type_change = change(&td.name, &td.span, false, whole(td));
            let type_seed = TargetSeed {
                query_name: td.name.clone(),
                kind: type_kind_str(td.kind),
                rel_path: Some(rel.clone()),
                start_line: Some(td.span.start_line),
                end_line: Some(td.span.end_line),
                change: type_change.0,
                fallback: None,
                overloads: None,
                contract: type_change.1,
            };
            // A changed field, property or enum member is a target of its own: its
            // accesses resolve, while its type reports every mention of the type. A
            // member sharing the header line (record components, one-line enums) or
            // one in a language whose accesses do not resolve stays with its type.
            let fields: Vec<&FieldDef> = td
                .fields
                .iter()
                .filter(|f| {
                    ranges.is_some()
                        && field_targets(facts.lang, td.kind)
                        && f.span.start_line > td.span.start_line
                        && f.span.end_line <= td.span.end_line
                })
                .collect();
            // Whether a symbol holds a span: the furthest end among the symbols starting by its
            // start reaches its end. A search per field, for types of thousands of members.
            let mut by_start = inner.clone();
            by_start.sort_unstable();
            let reach: Vec<usize> = by_start
                .iter()
                .scan(0, |m, &(_, b)| {
                    *m = b.max(*m);
                    Some(*m)
                })
                .collect();
            let held = |start: usize, end: usize| {
                let i = by_start.partition_point(|&(a, _)| a <= start);
                i > 0 && reach[i - 1] >= end
            };
            for f in &fields {
                let (start, end) = (f.span.start_line, f.span.end_line);
                // A property with accessors, a Python `self.x` in `__init__`, a
                // TypeScript constructor parameter: the enclosing symbol is the target.
                if !span_matches_ranges(start, end, type_ranges.as_deref()) || held(start, end) {
                    continue;
                }
                matched_any = true;
                let qname = format!("{}.{}", td.name, f.name);
                if !seen_seeds.insert((qname.clone(), Some(rel.clone()))) {
                    continue;
                }
                let (change, contract) = change(&f.name, &f.span, true, false);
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
                });
            }
            // A field the diff removed from the type's body (not from a member's): its
            // accesses break.
            if let Some((file, _)) = diff
                && field_targets(facts.lang, td.kind)
                && ranges.is_some()
            {
                // The indent of the type's members, and the names it still declares, its
                // lines too (a field the parser does not list); in lower case where case is
                // ignored.
                let ci = facts.lang.is_case_insensitive();
                let fold = |n: &str| if ci { n.to_lowercase() } else { n.to_string() };
                let mut body: Option<(usize, Option<&str>, HashSet<String>)> = None;
                for (at, text) in file.removed_runs() {
                    // Inside a member (a removed method's statements are no fields).
                    let i = by_start.partition_point(|&(a, _)| a < at);
                    let held = i > 0 && reach[i - 1] >= at;
                    if at <= td.span.start_line || at > td.span.end_line || held {
                        continue;
                    }
                    let (head, indent, kept) = body.get_or_insert_with(|| {
                        let lines = src.lines().skip(td.span.start_line.saturating_sub(1));
                        let lines: Vec<&str> = lines
                            .take(td.span.end_line + 1 - td.span.start_line)
                            .collect();
                        let head = lines.first().map_or(0, |l| indent_len(l));
                        let indent = (lines.iter().skip(1))
                            .find(|l| !matches!(l.trim(), "" | "{") && indent_len(l) > head)
                            .map(|l| &l[..indent_len(l)]);
                        let kept = (lines.iter())
                            .filter_map(|l| removed_field(l, facts.lang))
                            .chain(td.fields.iter().map(|f| f.name.clone()))
                            .chain(facts.symbols.iter().map(|s| s.name.clone()))
                            .map(|n| fold(&n))
                            .collect();
                        (head, indent, kept)
                    });
                    // A member's own line: not a statement of a removed method, not a string.
                    let own = |l: &&str| match indent {
                        Some(i) => l.get(..i.len()) == Some(*i) && indent_len(l) == i.len(),
                        None => indent_len(l) > *head,
                    };
                    let names = (text.lines().filter(own))
                        .filter_map(|l| removed_field(l, facts.lang))
                        .filter(|n| !kept.contains(&fold(n)));
                    for name in names {
                        let qname = format!("{}.{name}", td.name);
                        if seen_seeds.insert((qname.clone(), None)) {
                            seeds.push(TargetSeed {
                                kind: "removed",
                                change: Some("removed"),
                                ..TargetSeed::symbol(qname)
                            });
                        }
                    }
                }
            }
            let mut covered = inner;
            covered.extend(fields.iter().map(|f| (f.span.start_line, f.span.end_line)));
            if !span_has_uncovered_lines(
                td.span.start_line,
                td.span.end_line,
                &covered,
                type_ranges.as_deref(),
            ) {
                continue;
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
        let changed = details.iter().any(|d| d.files.contains_key(key));
        let lines = if changed { "changed" } else { "the given" };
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

/// Keeps the riskiest `MAX_IMPACT_TARGETS` seeds and returns the rest.
fn cap_targets(seeds: &mut Vec<TargetSeed>, notes: &mut Vec<String>) -> Vec<OmittedTarget> {
    // The cap drops the least risky: removed and re-declared definitions first, added last, and
    // within each, variables and fields after code so shell or env variables do not crowd out
    // functions.
    seeds.sort_by_key(|s| {
        (
            change_rank(s.change),
            matches!(s.kind, "variable" | "field"),
        )
    });

    let omitted: Vec<OmittedTarget> = if seeds.len() > MAX_IMPACT_TARGETS {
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
            .into_iter()
            .map(|s| OmittedTarget {
                risky: matches!(s.change, Some("removed" | "signature")),
                name: s.query_name,
                path: s.rel_path,
                lines: s.start_line.zip(s.end_line),
            })
            .collect()
    } else {
        Vec::new()
    };
    let truncated_targets = omitted.len();
    if truncated_targets > 0 {
        const SHOWN: usize = 5;
        let names: Vec<String> = omitted
            .iter()
            .take(SHOWN)
            .map(|o| format!("`{}`", o.name))
            .collect();
        notes.push(format!(
            "{TARGET_CAP_NOTE} {MAX_IMPACT_TARGETS} ({truncated_targets} additional target(s) omitted: {}{}); ask for them by name",
            names.join(", "),
            if truncated_targets > SHOWN { ", ..." } else { "" }
        ));
    }
    omitted
}

/// The parameter lists of the removed declarations of the removed targets left after the cap; the
/// survivors come with their lookup.
fn removed_overloads(seeds: &mut [TargetSeed], details: &[&DiffDetail]) {
    for seed in seeds.iter_mut().filter(|s| s.kind == "removed") {
        let name = &seed.query_name;
        let method = name.rsplit('.').next().unwrap_or(name);
        let old: Option<Vec<_>> = details
            .iter()
            .flat_map(|d| d.files.iter())
            .map(|(p, f)| {
                let vb = path_lang(p) == Some(LangId::VisualBasic);
                declared_arities(f.removed_text(), method, vb)
            })
            .collect::<Option<Vec<_>>>()
            .map(|runs| runs.concat());
        seed.overloads = old.filter(|o| !o.is_empty()).map(|touched| Overloads {
            touched,
            untouched: Vec::new(),
        });
    }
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
}

/// Looks each seed up (its first hop), falling back from an unresolved field to its type.
fn init_targets(
    seeds: Vec<TargetSeed>,
    unreferenced: Vec<String>,
    root: &Path,
    changed_file_set: &HashSet<String>,
    notes: &mut Vec<String>,
) -> Result<BfsRun, String> {
    let mut run = BfsRun::default();
    // Removed names still written somewhere (a comment, a string, a use not parsed).
    let mut unfound: Vec<String> = Vec::new();
    let mut seed_keys: HashSet<(String, Option<String>)> = seeds
        .iter()
        .map(|s| (s.query_name.clone(), s.rel_path.clone()))
        .collect();

    let exts = all_extensions();
    let hop1_pats: Vec<String> = seeds
        .iter()
        .flat_map(|s| patterns_for_target(&s.query_name))
        .collect();
    if !hop1_pats.is_empty() && !cancelled() {
        prescan_patterns(root, &hop1_pats, &exts)?;
    }

    for seed in seeds {
        if cancelled() {
            break;
        }
        let target_name = seed.query_name.clone();
        let removed = seed.kind == "removed";
        let change = seed.change;
        let contract = seed.contract.clone();
        let fallback = seed.fallback.clone();
        let mut outcome = init_target_bfs(seed, root, changed_file_set);
        // No access of the field resolved (an untyped receiver, `Mode::Fast`): its type stands
        // for it rather than a false zero.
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
            ty.change = change;
            ty.contract = contract;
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
                        "`{}`: {} call(s) left out whose argument count fits only an unchanged overload",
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
            TargetInitOutcome::Missing if removed => unfound.push(target_name),
            TargetInitOutcome::Missing => run.missing_symbols.push(target_name),
            TargetInitOutcome::AmbiguousGeneric(_) if removed => {
                notes.push(format!(
                    "removed `{target_name}`: generic name, callers not traced"
                ));
            }
            TargetInitOutcome::AmbiguousGeneric(msg) => run.ambiguous_errors.push(msg),
        }
    }

    for (names, what) in [
        (unreferenced, "nothing references it any more"),
        (unfound, "no call or use of it found"),
    ] {
        if names.is_empty() {
            continue;
        }
        const SHOWN: usize = 8;
        let shown: Vec<String> = names.iter().take(SHOWN).map(|n| format!("`{n}`")).collect();
        let more = names.len().saturating_sub(SHOWN);
        notes.push(format!(
            "removed, {what}: {}{}",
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

/// What the targets add up to: callers per file, breaking callers and the blast radius inputs.
struct Totals {
    targets: Vec<TargetImpact>,
    affected_files: Vec<AffectedFile>,
    outside_diff_callers: usize,
    breaking_callers: usize,
    radius_callers: usize,
    radius_files: usize,
    contract_change: bool,
}

fn summarize_targets(
    states: Vec<TargetBfsState>,
    type_changes: &[((String, Option<String>), &'static str)],
    set: &SeedSet,
    files: &[ResolvedFileInput],
    root: &Path,
    max_results: usize,
) -> Totals {
    let mut target_impacts: Vec<TargetImpact> = Vec::with_capacity(states.len());
    let mut affected_map: HashMap<String, (usize, bool)> = HashMap::new();
    let mut outside_diff_callers = 0usize;
    let mut breaking_callers = 0usize;
    // Blast radius counts the callers a change can break: none for an added definition, the
    // direct ones for a body change, all of them for a changed signature, a removed definition
    // or a plain symbol query.
    let mut radius_callers = 0usize;
    let mut radius_files: HashSet<String> = HashSet::new();
    let mut contract_change = false;
    // Changed lines (and source) per changed file: a caller there may sit on an unchanged line.
    let changed_inputs: HashMap<&str, &ResolvedFileInput> =
        files.iter().map(|f| (f.rel.as_str(), f)).collect();
    let on_unchanged_line = |c: &CallerRef| {
        changed_inputs.get(c.path.as_str()).is_some_and(|f| {
            let src = set.parsed.get(&f.safe).map(|(s, _)| s.as_str());
            f.ranges
                .as_deref()
                .is_some_and(|r| !call_touches_ranges(c.line, src, r))
        })
    };
    for mut state in states {
        for (key, c) in type_changes {
            if (&state.seed.query_name, &state.seed.rel_path) == (&key.0, &key.1)
                && change_rank(Some(c)) < change_rank(state.seed.change)
            {
                state.seed.change = Some(c);
                state.seed.contract = None;
            }
        }
        let change = state.seed.change;
        let contract = state.seed.contract.as_deref();
        let is_type = matches!(
            state.seed.kind,
            "class" | "interface" | "struct" | "trait" | "enum" | "type_alias"
        );
        let owner = match is_type {
            true => Some(state.seed.query_name.as_str()),
            false => state.seed.query_name.rsplit_once('.').map(|(o, _)| o),
        };
        let reach = match change {
            Some("added") => 0,
            Some("body") => 1,
            _ => usize::MAX,
        };
        contract_change |= reach == usize::MAX;
        for c in state.prod_map.values_mut() {
            let entry = affected_map
                .entry(c.path.clone())
                .or_insert((0, c.outside_diff));
            entry.0 += 1;
            entry.1 = entry.1 || c.outside_diff;
            outside_diff_callers += usize::from(c.outside_diff);
            if c.depth <= reach {
                radius_callers += 1;
                radius_files.insert(c.path.clone());
            }
            c.breaking = c.depth == 1
                && matches!(change, Some("signature" | "removed"))
                && (c.outside_diff || on_unchanged_line(c))
                && contract.is_none_or(|k| k.breaks(&c.snippet, owner, is_type));
            breaking_callers += usize::from(c.breaking);
        }
        let owner = state.seed.rel_path.as_ref().and_then(|rel| {
            let key = (state.seed.query_name.clone(), rel.clone());
            Some((rel.clone(), set.abstract_added.get(&key)?.clone()))
        });
        let mut impact = finalize_target_bfs(state, max_results);
        if change == Some("added")
            && let Some((rel, owner)) = owner
            && !cancelled()
        {
            let method = impact.target.rsplit('.').next().unwrap_or("");
            impact.implementors = implementors_missing(root, &rel, &owner, method);
            breaking_callers += impact.implementors.len();
            radius_callers += impact.implementors.len();
            radius_files.extend(impact.implementors.iter().map(|i| i.path.clone()));
        }
        target_impacts.push(impact);
    }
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
    Totals {
        targets: target_impacts,
        affected_files,
        outside_diff_callers,
        breaking_callers,
        radius_callers,
        radius_files: radius_files.len(),
        contract_change,
    }
}

/// Gives each target the diff's lines that fall in it, capped by its risk and then by the answer's
/// total, riskiest targets first. A removed definition's run of `-` lines is its own (moved, the
/// definition of that name); any other line is the innermost target's that holds it, overloads
/// included, a `-` line's place being the line after it. An omitted target's lines show nowhere.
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
    let last = |q: &str| q.rsplit('.').next().unwrap_or(q).to_string();
    let by_key: HashMap<&str, &ResolvedFileInput> =
        files.iter().map(|f| (f.key.as_str(), f)).collect();
    let mut omitted_in: HashMap<&str, Vec<(usize, usize)>> = HashMap::new();
    for o in omitted {
        if let (Some(p), Some(lines)) = (&o.path, o.lines) {
            omitted_in.entry(p).or_default().push(lines);
        }
    }
    let omitted_removed: HashSet<&str> = omitted
        .iter()
        .filter(|o| o.path.is_none())
        .map(|o| o.name.as_str())
        .collect();
    for d in details {
        for (key, lines) in &d.lines {
            let rel = by_key.get(key.as_str()).map(|f| (&f.rel, &f.safe));
            // This file's spans: a shown target's (each of its overloads) or an omitted one's.
            let mut spans: Vec<(usize, usize, Option<usize>)> = Vec::new();
            if let Some((rel, safe)) = rel {
                let symbols = parsed.get(safe).map_or(&[][..], |(_, f)| &f.symbols);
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
                                Some(s.span.start_line) != t.start_line
                                    && symbol_qualified_name(s) == t.target
                            })
                            .map(|s| (s.span.start_line, s.span.end_line, Some(i))),
                    );
                }
                let here = omitted_in.get(rel.as_str()).map_or(&[][..], Vec::as_slice);
                spans.extend(here.iter().map(|&(a, b)| (a, b, None)));
            }
            // The innermost span at each line asked about (a changed line's place and the line
            // before), found span by span: a file of thousands of targets and changed lines costs
            // the lines times their nesting depth, not their product. The first of equal ones wins.
            let mut asked: Vec<usize> = lines
                .iter()
                .flat_map(|dl| [dl.at, dl.at.saturating_sub(1)])
                .collect();
            asked.sort_unstable();
            asked.dedup();
            type Best = Option<(usize, Option<usize>)>;
            let mut best: Vec<[Best; 2]> = vec![[None, None]; asked.len()];
            for &(a, b, i) in &spans {
                let from = asked.partition_point(|&q| q < a);
                for (q, slot) in asked[from..].iter().zip(&mut best[from..]) {
                    if *q > b {
                        break;
                    }
                    let strict = usize::from(a < *q);
                    for s in &mut slot[..=strict] {
                        if s.is_none_or(|(len, _)| b - a < len) {
                            *s = Some((b - a, i));
                        }
                    }
                }
            }
            // `Some(None)`: an omitted target holds it. `strict`: the line before too.
            let innermost = |at: usize, strict: bool| {
                let k = asked.binary_search(&at).ok()?;
                best.get(k)?[usize::from(strict)].map(|(_, i)| i)
            };
            let same_file =
                |i: &usize| rel.is_some_and(|(r, _)| targets[*i].path.as_ref() == Some(r));
            for dl in lines {
                let at = dl.at;
                let owner = match dl.def.and_then(|k| d.defs.get(k)) {
                    Some(q) if omitted_removed.contains(q.as_str()) => None,
                    Some(q) => {
                        // VB, Pascal, SQL: the old declaration may spell the name in another case.
                        let named = |t: &TargetImpact| {
                            let ci = t
                                .path
                                .as_deref()
                                .and_then(path_lang)
                                .is_some_and(LangId::is_case_insensitive);
                            let eq = |a: &str, b: &str| a == b || (ci && eq_ignore_case(a, b));
                            t.path.is_some()
                                && t.change.is_some()
                                && (eq(&t.target, q)
                                    || (!q.contains('.') && eq(&last(&t.target), &last(q))))
                        };
                        let named: Vec<usize> =
                            (0..targets.len()).filter(|&i| named(&targets[i])).collect();
                        targets
                            .iter()
                            .position(|t| t.kind == "removed" && t.target == *q)
                            .or_else(|| {
                                innermost(at, false).flatten().filter(|i| named.contains(i))
                            })
                            .or_else(|| named.iter().copied().find(same_file))
                            .or_else(|| named.first().copied())
                            .or_else(|| innermost(at, true).flatten())
                    }
                    // A deletion at the end of a file sits after its last line.
                    None => innermost(at, false)
                        .or_else(|| {
                            let end = dl.change.op == "-";
                            end.then(|| innermost(at.saturating_sub(1), false))
                                .flatten()
                        })
                        .flatten(),
                };
                if let Some(i) = owner {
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
    let hop1_query = match known_rel.as_deref() {
        Some(rel) if !rel.contains(char::is_whitespace) => format!("{rel} {name}"),
        _ => name.to_string(),
    };
    let ctor = ctor_owner.is_some();
    // A removed overload's broken calls are those no surviving sibling accepts; a changed
    // signature's, those the new one no longer accepts.
    let removed_overload = seed.kind == "removed" && seed.overloads.is_some();
    let signature = seed.change == Some("signature");
    let hop1 = match removed_overload || signature {
        true => with_overload_misses(|| run_lookup(&hop1_query, root))?,
        false => run_lookup(&hop1_query, root)?,
    };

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
            Some(s) if !s.is_empty() => ov.untouched = s,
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
    let mut overload_calls = 0usize;
    for c in hop1.calls.into_iter().chain(hop1.test_calls).chain(misses) {
        if is_inside_seed(&seed, &c.path, c.line) || (ctor && c.reason != "new") {
            continue;
        }
        if let (Some(ov), Some(n)) = (&seed.overloads, c.arity)
            && ov.other_overload(n)
        {
            overload_calls += 1;
            continue;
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
    }
}

/// The owner of `sym` when `sym` is a method without a body that its owner's implementors must
/// define: one in a Java/C#/TypeScript/Kotlin interface, a Rust trait, or one marked `abstract`.
fn abstract_owner(sym: &SymbolDef, facts: &crate::ir::FileFacts, src: &str) -> Option<String> {
    let owner = sym.owner_type.as_deref()?;
    let lang = facts.lang;
    if sym.kind != SymbolKind::Method
        || !matches!(
            lang,
            LangId::Java | LangId::CSharp | LangId::TypeScript | LangId::Rust | LangId::Kotlin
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
    let is_abstract = sym.signature.split_whitespace().any(|w| w == "abstract");
    (!has_body && (interface || is_abstract)).then(|| owner.to_string())
}

/// The types implementing `owner` (defined in `rel`) that define no `method`. Direct implementors
/// only, and none when a lookup was capped: a subclass of an abstract implementor, an anonymous
/// class or a lambda is not followed.
fn implementors_missing(root: &Path, rel: &str, owner: &str, method: &str) -> Vec<ImplementorRef> {
    let (Ok(types), Ok(defs)) = (
        run_lookup(&format!("{rel} {owner}"), root),
        run_lookup(&format!("{rel} {owner}.{method}"), root),
    ) else {
        return Vec::new();
    };
    if defs.total_defs > defs.defs.len() {
        return Vec::new();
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
            || defs
                .defs
                .iter()
                .any(|d| d.owner_type.as_deref() == Some(c.enclosing.as_str()))
            || out
                .iter()
                .any(|i| i.name == c.enclosing && i.path == c.path)
        {
            continue;
        }
        out.push(ImplementorRef {
            path: c.path.clone(),
            line: c.line,
            name: c.enclosing.clone(),
        });
    }
    out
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
        Some("added") => 3,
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
