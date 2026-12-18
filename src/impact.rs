use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use serde::Serialize;

use crate::ir::{FieldDef, LangId, Span, SymbolDef, SymbolKind, TypeKind, eq_ignore_case, is_zero};
use crate::lang::{all_extensions, for_path, parse_file, parse_files_parallel};
use crate::resolve::{
    CallResult, CalleeDef, DefResult, ExploreRequest, ExploreResult, UNKNOWN_RECEIVER,
    explore_in_root, find_repo_root, ident_boundary_pattern, is_broad_directory, plain_path,
    resolve_callees, with_overload_misses, with_removed_defs,
};
use crate::sandbox::{missing_within_root, validate_path_within_root};
use crate::search::{
    cancelled, find_candidate_files, is_non_prod_path, mentioned_words, prescan_patterns,
    with_scan_cache, word_pattern,
};
use crate::text::{has_word, is_ident, word_hits};
use crate::vfs;

mod bfs;
mod diff;
mod format;
mod overloads;
mod query;
mod scans;
mod seeds;
mod summary;
mod verdict;
use bfs::*;
pub use query::*;
use scans::*;
use seeds::*;
use summary::*;

use diff::{
    At, Change, Compared, FileDiff, Label, OldSpan, Shape, body_opener, compare_file, is_code_path,
    old_side, pair_across, removed_in_hunks,
};
pub use diff::{ChangeLine, DiffDetail, parse_unified_diff};
use overloads::{Arity, Contract, Overloads, arity_of, constructs, declared_arities, unchanged};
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
    /// How a diff changed it.
    change: Option<Change>,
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

/// A variable a type owns in code is a field, property or enum member; a config key stays one.
fn symbol_kind(kind: SymbolKind, owned: bool) -> &'static str {
    match kind {
        SymbolKind::Variable if owned => "field",
        _ => kind.as_str(),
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
fn change_rank(change: Option<Change>) -> u8 {
    match change {
        Some(Change::Removed) => 0,
        Some(Change::Signature) => 1,
        Some(Change::Added | Change::Moved) => 3,
        _ => 2,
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
