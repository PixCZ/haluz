use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use serde::Serialize;

use crate::ir::{
    ArgExpr, CallSite, FileFacts, Import, LangId, LocalBinding, ParamDef, RETURN_LOCAL,
    ReceiverExpr, Span, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource,
    callback_param_type, canonical_primitive_name, dictionary_args, eq_ignore_case,
    normalize_type_name, split_top_level,
};
use crate::lang::{
    all_extensions, csharp::STATIC_USING, for_path, line_from_byte, line_snippet_1based,
    line_snippet_at, parse_files_parallel, read_source_utf8_or_cp1250, web::pascal_case,
};
use crate::sandbox::validate_path_within_root;
use crate::search::{
    CandidateScan, filter_paths_matching, find_candidate_files, find_candidate_files_in,
    is_non_prod_path, regex_escape, scan_owner_and_symbol, word_pattern,
};

mod callees;
mod format;
mod names;
mod origin;
mod query;
mod tables;
mod twins;

pub use callees::{CalleeDef, ChangedFile, MAX_CALLEE_LOOKUPS, resolve_callees};
pub(crate) use callees::{short_name, write_located};

use query::{
    ParsedQuery, attribute_phrases, extract_query_tokens, extract_quoted_phrases, is_identifier,
    looks_like_file_path, looks_like_sentence, parse_query, starts_uppercase,
};
use tables::{
    BUILTIN_RECEIVER_TYPES, COLLECTION_OWN_METHODS, ELEMENT_PRESERVING_METHODS,
    EXTRA_TEXT_EXTENSIONS, GENERIC_FACTORY_METHODS, GENERIC_PRODUCER_NAMES,
    IGNORED_UNIVERSAL_TYPES, LIBRARY_GENERICS, MOCK_IDENTITY_METHODS, TRIVIAL_CALLEE_NAMES,
};
use twins::{LIBRARY, UNDECIDED, is_marker, pin_of};

const MAX_OWNER_FILES: usize = 1_000;
const MAX_OWNER_ONLY_PARSE: usize = 100;
const MAX_OWNER_ONLY_TEST_PARSE: usize = 25;
const MAX_SYMBOL_ONLY_FILES: usize = 2_000;
const MAX_SYMBOL_ONLY_PARSE: usize = 300;
const MAX_SCAN_FILES: usize = 2_000;
const MAX_HELPER_FILES: usize = 40;
const MAX_SOURCE_LINES_PER_DEF: usize = 80;
const MAX_TOTAL_SOURCE_LINES: usize = 200;
const MAX_TYPE_SOURCE_PREVIEW_LINES: usize = 15;
const MAX_TYPE_COMPACT_MEMBERS: usize = 30;
const MAX_SHOWN_CALLEES: usize = 20;
const MAX_TEST_RESULTS: usize = 8;
/// A file outline is asked for whole: one line per def, so list up to the `max_results` ceiling.
const MIN_OUTLINE_RESULTS: usize = 200;
/// Most terms a multi-term query looks up one by one before falling back to scoring.
const MAX_EXACT_TERMS: usize = 6;

thread_local! {
    /// Set by `impact` around the lookup of a removed overload or a changed signature: see
    /// `with_overload_misses`.
    static KEEP_OVERLOAD_MISSES: Cell<bool> = const { Cell::new(false) };
    /// Set by `impact` while it looks its targets up: see `with_removed_defs`.
    static REMOVED_DEFS: RefCell<HashMap<PathBuf, FileFacts>> = RefCell::new(HashMap::new());
}

/// Runs `f` with each file of `defs` parsed with the definitions listed for it (those a diff
/// removed from it) added back: a use of a removed constant, field or method still resolves to
/// it as it did before the change (bare in its class, through an import, `Type::method`).
pub(crate) fn with_removed_defs<T>(defs: HashMap<PathBuf, FileFacts>, f: impl FnOnce() -> T) -> T {
    REMOVED_DEFS.set(defs);
    let out = f();
    REMOVED_DEFS.take();
    out
}

/// Adds the removed definitions `with_removed_defs` holds for `path` to its `facts`; a field
/// joins its type when the type is still there.
fn add_removed_defs(path: &Path, facts: &mut FileFacts) {
    REMOVED_DEFS.with_borrow(|all| {
        let Some(gone) = all.get(path) else {
            return;
        };
        facts.symbols.extend(gone.symbols.iter().cloned());
        for t in &gone.types {
            match facts.types.iter_mut().find(|n| n.name == t.name) {
                Some(n) => {
                    let fresh: Vec<_> = (t.fields.iter())
                        .filter(|f| !n.fields.iter().any(|m| m.name == f.name))
                        .cloned()
                        .collect();
                    n.fields.extend(fresh);
                }
                None => facts.types.push(t.clone()),
            }
        }
    });
}

/// Runs `f` with C# calls that no queried overload accepts kept aside in
/// `ExploreResult::overload_misses` instead of dropped: for a removed overload or a changed
/// signature they are the calls the change breaks. A flag, not a request field: only `impact` asks for it.
pub(crate) fn with_overload_misses<T>(f: impl FnOnce() -> T) -> T {
    KEEP_OVERLOAD_MISSES.with(|k| k.set(true));
    let out = f();
    KEEP_OVERLOAD_MISSES.with(|k| k.set(false));
    out
}

pub struct ExploreRequest {
    pub query: String,
    pub path: PathBuf,
    pub max_results: usize,
    pub include_source: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct TypeResult {
    pub path: String,
    pub name: String,
    pub kind: &'static str,
    pub supertypes: Vec<String>,
    pub start_line: usize,
    pub end_line: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<String>,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub source_truncated_lines: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct DefResult {
    pub path: String,
    pub name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub owner_type: Option<String>,
    pub kind: &'static str,
    pub signature: String,
    pub start_line: usize,
    pub end_line: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<String>,
    #[serde(skip)]
    source_truncated_lines: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct CallResult {
    pub path: String,
    pub line: usize,
    pub enclosing: String,
    pub confidence: &'static str,
    pub reason: String,
    pub snippet: String,
    #[serde(skip)]
    pub is_test: bool,
    /// See `MatchedCall::arity`.
    #[serde(skip)]
    pub arity: Option<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ResultKind {
    Calls,
    TypeUsages,
    TextMatches,
}

#[derive(Debug, Clone, Serialize)]
pub struct ExploreResult {
    pub query: String,
    pub symbol: String,
    pub total_defs: usize,
    pub total_calls: usize,
    pub filtered_out: usize,
    /// Of `filtered_out`, the calls whose receiver's type was not resolved: maybe calls after all.
    #[serde(skip)]
    pub unresolved_out: usize,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub truncated_files: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope_note: Option<String>,
    /// Uses of the queried name were not searched (a language the name lookup does not cover).
    #[serde(skip)]
    pub uses_note: Option<String>,
    pub types: Vec<TypeResult>,
    pub defs: Vec<DefResult>,
    pub calls: Vec<CallResult>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub test_calls: Vec<CallResult>,
    pub callees: Vec<String>,
    /// Where repository `callees` are defined, for those outside this answer's own source.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub callee_defs: Vec<CalleeDef>,
    /// Of `callees`, those on repository or other domain types: the text answer leaves out
    /// calls on builtin types (often a wrongly typed guess) and on receivers of unknown type.
    #[serde(skip)]
    domain_callees: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub suggestions: Vec<String>,
    /// Under `with_overload_misses`: C# calls of the name that no queried overload accepts.
    #[serde(skip)]
    pub overload_misses: Vec<CallResult>,
    #[serde(skip)]
    total_types: usize,
    #[serde(skip)]
    max_results: usize,
    #[serde(skip)]
    include_source: bool,
    #[serde(skip)]
    result_kind: ResultKind,
    #[serde(skip)]
    total_prod_calls: usize,
    #[serde(skip)]
    total_test_calls: usize,
    #[serde(skip)]
    filtered_terms: Vec<(String, usize)>,
    #[serde(skip)]
    truncated_defs: Vec<(String, usize)>,
    #[serde(skip)]
    truncated_prod_calls: Vec<(String, usize)>,
    #[serde(skip)]
    truncated_test_calls: Vec<(String, usize)>,
}

impl ExploreResult {
    /// Locations only (`include_source=false`) carry no signature.
    fn with_callee_defs(mut self, mut defs: Vec<CalleeDef>, domain: Vec<String>) -> Self {
        if !self.include_source {
            defs.iter_mut().for_each(|d| d.signature.clear());
        }
        self.callee_defs = defs;
        self.domain_callees = domain;
        self
    }
}

fn merge_term_counts(into: &mut Vec<(String, usize)>, from: Vec<(String, usize)>) {
    for (sym, count) in from {
        if count == 0 {
            continue;
        }
        if let Some((_, existing)) = into.iter_mut().find(|(s, _)| *s == sym) {
            *existing += count;
        } else {
            into.push((sym, count));
        }
    }
}

impl ExploreResult {
    /// Joins the result of another term of the same multi-term query. Terms can overlap
    /// (`save UserService.save`), so repeated entries are dropped and not counted twice.
    // shortcut: overlap beyond the shown entries (truncated by max_results) still counts twice.
    fn absorb(&mut self, other: ExploreResult) {
        // `other_list` is the sibling call list: one term may split prod/test calls while
        // another keeps them all in `calls`, so a call must not land in both.
        fn add<T>(
            into: &mut Vec<T>,
            other_list: &[T],
            from: Vec<T>,
            key: impl Fn(&T) -> (String, usize),
        ) -> usize {
            let mut dropped = 0;
            for item in from {
                if into.iter().chain(other_list).any(|x| key(x) == key(&item)) {
                    dropped += 1;
                } else {
                    into.push(item);
                }
            }
            dropped
        }
        let dup_types = add(&mut self.types, &[], other.types, |t| {
            (t.path.clone(), t.start_line)
        });
        let dup_syms = add(&mut self.defs, &[], other.defs, |d| {
            (d.path.clone(), d.start_line)
        });
        let dup_calls = add(&mut self.calls, &self.test_calls, other.calls, |c| {
            (c.path.clone(), c.line)
        });
        let dup_tests = add(&mut self.test_calls, &self.calls, other.test_calls, |c| {
            (c.path.clone(), c.line)
        });
        if !self.symbol.split(' ').any(|t| t == other.symbol) {
            self.symbol = format!("{} {}", self.symbol, other.symbol);
        }
        self.total_defs += other.total_defs.saturating_sub(dup_types + dup_syms);
        self.total_types += other.total_types.saturating_sub(dup_types);
        self.total_calls += other.total_calls.saturating_sub(dup_calls + dup_tests);
        self.filtered_out += other.filtered_out;
        self.unresolved_out += other.unresolved_out;
        self.truncated_files = self.truncated_files.max(other.truncated_files);
        self.uses_note = self.uses_note.take().or(other.uses_note);
        self.total_prod_calls += other.total_prod_calls.saturating_sub(dup_calls);
        self.total_test_calls += other.total_test_calls.saturating_sub(dup_tests);
        merge_term_counts(&mut self.filtered_terms, other.filtered_terms);
        merge_term_counts(&mut self.truncated_defs, other.truncated_defs);
        merge_term_counts(&mut self.truncated_prod_calls, other.truncated_prod_calls);
        merge_term_counts(&mut self.truncated_test_calls, other.truncated_test_calls);
        for c in other.callees {
            if !self.callees.contains(&c) {
                self.callees.push(c);
            }
        }
        for c in other.domain_callees {
            if !self.domain_callees.contains(&c) {
                self.domain_callees.push(c);
            }
        }
        for d in other.callee_defs {
            if !self
                .callee_defs
                .iter()
                .any(|e| e.path == d.path && e.start_line == d.start_line)
            {
                self.callee_defs.push(d);
            }
        }
        self.callees.sort_by_key(|c| c.starts_with("?."));
        self.suggestions.extend(other.suggestions);
        for c in other.overload_misses {
            if !self
                .overload_misses
                .iter()
                .any(|e| e.path == c.path && e.line == c.line)
            {
                self.overload_misses.push(c);
            }
        }
        if self.result_kind != other.result_kind {
            self.result_kind = ResultKind::Calls;
        }
    }

    fn prefix_paths(&mut self, prefix: &str) {
        let prefix = prefix.trim_end_matches('/');
        if prefix.is_empty() {
            return;
        }
        let add = |p: &mut String| {
            if !p.is_empty() && !Path::new(p.as_str()).is_absolute() {
                *p = format!("{prefix}/{p}");
            }
        };
        for t in &mut self.types {
            add(&mut t.path);
        }
        for d in &mut self.defs {
            add(&mut d.path);
        }
        for c in &mut self.calls {
            add(&mut c.path);
        }
        for c in &mut self.test_calls {
            add(&mut c.path);
        }
        for c in &mut self.callee_defs {
            add(&mut c.path);
        }
    }
}

/// The reason of a call listed though its receiver's type is unknown: never a proven break.
pub(crate) const UNKNOWN_RECEIVER: &str = "receiver of unknown type";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Confidence {
    Exact,
    Hierarchy,
    Probable,
    Unresolved,
}

impl Confidence {
    fn label(self) -> &'static str {
        match self {
            Confidence::Exact => "exact",
            Confidence::Hierarchy => "hierarchy",
            Confidence::Probable => "probable",
            Confidence::Unresolved => "unresolved",
        }
    }
}

/// Same-named owner types in several packages (`svc.UserService`, `other.UserService`) when the
/// query picks one of them: by a package qualifier or by the file it names.
struct Twins {
    owner: String,
    meant: String,
    all: Vec<String>,
}

#[derive(Debug, Clone)]
struct MatchedDef {
    path: PathBuf,
    sym_idx: usize,
    def: SymbolDef,
}

#[derive(Debug, Clone)]
struct MatchedCall {
    path: PathBuf,
    line: usize,
    enclosing: String,
    confidence: Confidence,
    reason: String,
    snippet: String,
    sort_rank: u8,
    /// Arguments of the call, when counted (no named arguments): tells overloads apart.
    arity: Option<usize>,
}

pub fn explore(req: &ExploreRequest) -> Result<String, String> {
    explore_structured(req).map(|r| r.format_text())
}

pub fn explore_structured(req: &ExploreRequest) -> Result<ExploreResult, String> {
    explore_structured_with_ceiling(req, None)
}

pub fn explore_structured_with_ceiling(
    req: &ExploreRequest,
    ceiling: Option<&Path>,
) -> Result<ExploreResult, String> {
    crate::vfs::with_query_cache(|| {
        let mut res = explore_with_retry(req, ceiling)?;
        if let Some(note) = crate::vfs::exclude_note() {
            res.scope_note = Some(match res.scope_note.take() {
                Some(prev) => format!("{prev}; {note}"),
                None => note,
            });
        }
        Ok(res)
    })
}

fn explore_with_retry(
    req: &ExploreRequest,
    ceiling: Option<&Path>,
) -> Result<ExploreResult, String> {
    let res = explore_scoped(req, ceiling)?;
    // `ClickUp` with only `ClickUpClient` to suggest: answer for it instead of costing a
    // second round. Only a name the query starts (case aside), never a typo or a shared word.
    // shortcut: suggestions scan 30 files, so a same-prefix name further on can be missed.
    let q = req.query.trim();
    if res.total_defs == 0
        && res.total_calls == 0
        && let [only] = res.suggestions.as_slice()
        && is_identifier(q)
        && is_identifier(only)
        && only.to_lowercase().starts_with(&q.to_lowercase())
    {
        let retry_req = ExploreRequest {
            query: only.clone(),
            path: req.path.clone(),
            max_results: req.max_results,
            include_source: req.include_source,
        };
        if let Ok(mut retry) = explore_scoped(&retry_req, ceiling)
            && (retry.total_defs > 0 || retry.total_calls > 0)
        {
            let note = format!("no `{q}`; showing `{only}`, the only similar name found");
            retry.scope_note = Some(match retry.scope_note {
                Some(prev) => format!("{note}; {prev}"),
                None => note,
            });
            return Ok(retry);
        }
    }
    Ok(res)
}

pub const CODE_EXPLORE_USAGE_HINT: &str = "\
`code_explore` usage — pass a code/config/text query (not prose):\n\
- Symbol / method / overload: `Name`, `Type.method`, `Type.method(ArgType)`\n\
- Multi-term (up to 6): `TypeA TypeB Type.method`\n\
- File outline / prefer file: `src/path/file.ext`, `src/path/file.ext SymA SymB`\n\
- Web / config / SQL / literal text: `.class-name`, `<tag-name>`, `a.b.key`, `dbo.Table`, `\"exact text\"` (`\"a\" \"b\"`)\n\
- Impact (blast radius — callers + tests): `impact [depth=1..3] <Type.method|Symbol|file:a-b|file>...`, `impact diff:FILE` or `impact <unified diff>`\n\
- Params: `query` (required), `path` (optional repo root/subdir), `max_results` (1..200, default 20), `include_source` (bool, default true; false = locations only)";

fn explore_scoped(req: &ExploreRequest, ceiling: Option<&Path>) -> Result<ExploreResult, String> {
    let trimmed = req.query.trim();
    if trimmed.is_empty() {
        return Err(format!(
            "query must not be empty\n\n{CODE_EXPLORE_USAGE_HINT}"
        ));
    }
    if matches!(trimmed, "?" | "--help" | "-h") {
        return Err(CODE_EXPLORE_USAGE_HINT.to_string());
    }
    if crate::vfs::is_unc_or_device_path(&req.path) {
        return Err("access denied: network/UNC paths are not allowed".to_string());
    }
    if !crate::vfs::exists(&req.path) {
        return Err(format!("path does not exist: {}", req.path.display()));
    }

    let canon = crate::vfs::canonicalize(&req.path).unwrap_or_else(|_| req.path.clone());
    if crate::vfs::is_dir(&canon) && is_broad_directory(&canon) {
        return Err(format!(
            "refusing to scan broad directory `{}` (home directory or filesystem root); pass a project directory in `path`",
            plain_path(&canon)
        ));
    }

    if crate::vfs::is_file(&canon) {
        let Some(parent) = canon.parent() else {
            return Err(format!("invalid file path `{}`", req.path.display()));
        };
        let file_label = canon
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("file")
            .to_string();
        if is_broad_directory(parent) {
            // A file directly in `$HOME` or `/`: scan just that file, as before expansion existed.
            let mut res = explore_at_root(req, &canon, Some(&canon))?;
            res.scope_note = Some(format!(
                "searched only file `{file_label}` (its directory is too broad to scan)"
            ));
            return Ok(res);
        }
        let mut expanded_root =
            find_repo_root(parent, ceiling).unwrap_or_else(|| parent.to_path_buf());
        // The walk skips hidden entries below its root, so a file under `.config/` etc. would
        // vanish from its own results; root the walk at its directory instead.
        let hidden_below_root = canon.strip_prefix(&expanded_root).is_ok_and(|rel| {
            rel.parent().is_some_and(|dirs| {
                dirs.components()
                    .any(|c| c.as_os_str().to_string_lossy().starts_with('.'))
            })
        });
        if is_broad_directory(&expanded_root) || hidden_below_root {
            expanded_root = parent.to_path_buf();
        }
        // Pinned: the named file counts even when `--exclude` or an ignore rule hides it.
        let mut res = crate::search::with_pinned_file(&canon, || {
            explore_at_root(req, &expanded_root, Some(&canon))
        })?;
        res.scope_note = Some(format!(
            "expanded from file `{file_label}` to `{}`",
            plain_path(&expanded_root)
        ));
        note_unread_file(&mut res, &canon);
        return Ok(res);
    }

    if let Some(repo_root) = find_repo_root(&canon, ceiling)
        && repo_root != canon
    {
        let sub_rel = canon
            .strip_prefix(&repo_root)
            .map(|p| {
                let s = p.display().to_string();
                if cfg!(windows) {
                    s.replace('\\', "/")
                } else {
                    s
                }
            })
            .unwrap_or_else(|_| req.path.display().to_string());
        let mut res = match explore_at_root(req, &canon, None) {
            // A file path may be relative to the repository root rather than the subdirectory.
            Err(e) => return explore_at_root(req, &repo_root, None).map_err(|_| e),
            Ok(r) => r,
        };
        let is_outline = looks_like_file_path(req.query.trim()) && {
            let qp = Path::new(req.query.trim());
            let c = if qp.is_absolute() {
                qp.to_path_buf()
            } else {
                canon.join(qp)
            };
            crate::vfs::is_file(&c) && for_path(&c).is_some()
        };
        if res.total_defs == 0 && res.total_calls == 0 && !is_outline {
            let mut retry = explore_at_root(req, &repo_root, None)?;
            if retry.total_defs > 0 || retry.total_calls > 0 {
                retry.scope_note = Some(format!(
                    "no matches in subdirectory `{sub_rel}`, expanded to repository root `{}`",
                    plain_path(&repo_root)
                ));
                return Ok(retry);
            }
        }
        res.prefix_paths(&sub_rel);
        res.scope_note = Some(format!(
            "searched subdirectory `{sub_rel}` (repository root: `{}`)",
            plain_path(&repo_root)
        ));
        return Ok(res);
    }

    explore_at_root(req, &canon, None)
}

/// Looks `req` up in exactly `req.path`, a canonical directory: result paths stay relative to
/// it, with no repository-root expansion or prefixing.
pub(crate) fn explore_in_root(req: &ExploreRequest) -> Result<ExploreResult, String> {
    explore_at_root(req, &req.path, None)
}

/// Path for messages: Windows canonical paths carry a `\\?\` prefix that means nothing to a user.
pub(crate) fn plain_path(path: &Path) -> String {
    let s = path.display().to_string();
    match s.strip_prefix(r"\\?\") {
        // `\\?\UNC\server\share` is a network path: it needs more than the prefix removed.
        Some(rest) if !rest.starts_with("UNC\\") => rest.to_string(),
        _ => s,
    }
}

pub(crate) fn is_broad_directory(canon: &Path) -> bool {
    if canon.parent().is_none() {
        return true;
    }
    for var in ["HOME", "USERPROFILE"] {
        if let Ok(home) = std::env::var(var)
            && !home.trim().is_empty()
            && let Ok(canon_home) = crate::vfs::canonicalize(Path::new(&home))
            && canon == canon_home
        {
            return true;
        }
    }
    false
}

pub(crate) fn find_repo_root(start_dir: &Path, ceiling: Option<&Path>) -> Option<PathBuf> {
    let canon_ceiling = ceiling.and_then(|c| crate::vfs::canonicalize(c).ok());
    let mut cur = start_dir.to_path_buf();
    loop {
        if is_broad_directory(&cur) {
            return None;
        }
        if crate::vfs::exists(&cur.join(".git"))
            || crate::vfs::exists(&cur.join(".hg"))
            || crate::vfs::exists(&cur.join(".svn"))
        {
            return Some(cur);
        }
        if let Some(ref ceil) = canon_ceiling
            && &cur == ceil
        {
            return None;
        }
        cur = cur.parent()?.to_path_buf();
    }
}

fn explore_at_root(
    req: &ExploreRequest,
    root: &Path,
    orig_file: Option<&Path>,
) -> Result<ExploreResult, String> {
    // `valid?` / `save!` are Ruby/Elixir names, but `User?` (nullable) and `my_macro!` (Rust)
    // mean the bare name: types go straight to the bare name, members retry without the suffix
    // when the literal name finds nothing.
    // shortcut: a Rust `my_macro!` query still pays a second pass; skip it per language if slow.
    let q = req.query.trim();
    if let Some(stripped) = q.strip_suffix(['?', '!'])
        && stripped.starts_with(|c: char| c.is_uppercase())
        && is_identifier(stripped)
    {
        let bare = ExploreRequest {
            query: stripped.to_string(),
            path: req.path.clone(),
            max_results: req.max_results,
            include_source: req.include_source,
        };
        return explore_at_root_once(&bare, root, orig_file);
    }
    // `gradle.properties version`: the key of the named configuration file, not a code symbol
    // of the same name (`a.version()`).
    if orig_file
        .and_then(for_path)
        .is_some_and(|l| l.id().is_config())
    {
        let mut session = QuerySession::new(root.to_path_buf());
        session.prefer_path = orig_file.map(Path::to_path_buf);
        if let Some(cfg) = session.config_key_lookup(q, q, req.max_results, req.include_source)? {
            return Ok(cfg);
        }
    }
    let res = explore_at_root_once(req, root, orig_file)?;
    if res.total_defs == 0
        && res.total_calls == 0
        && let Some(stripped) = q.strip_suffix(['?', '!'])
        && !stripped.is_empty()
    {
        let retry = ExploreRequest {
            query: stripped.to_string(),
            path: req.path.clone(),
            max_results: req.max_results,
            include_source: req.include_source,
        };
        return explore_at_root_once(&retry, root, orig_file);
    }
    // `UserMapper.selectById`: the Java method, plus its `<select id>` in the mapper XML.
    if res.total_defs > 0
        && let Some((owner, member)) = q.split_once('.')
        && !member.contains('.')
        && ["Mapper", "Dao", "DAO"].iter().any(|s| owner.ends_with(s))
    {
        let mut session = QuerySession::new(root.to_path_buf());
        if let Some(xml) = session.mapper_xml_defs(req, owner, member)? {
            let mut res = res;
            res.absorb(xml);
            return Ok(res);
        }
    }
    // `Domain.DomainBuilder`: the builder Lombok writes for `@Builder class Domain`.
    if res.total_defs == 0 && res.total_calls == 0 {
        let mut session = QuerySession::new(root.to_path_buf());
        if let Some(builder) = session.lombok_builder_lookup(req)? {
            return Ok(builder);
        }
    }
    // Nothing in the code: a configuration key (`server.port`) or a job, bean or class named
    // in YAML / XML / `.properties`.
    if res.total_defs == 0 && res.total_calls == 0 {
        let mut session = QuerySession::new(root.to_path_buf());
        session.prefer_path = orig_file.map(Path::to_path_buf);
        if let Some(cfg) = session.config_key_lookup(
            &req.query,
            &req.query,
            req.max_results,
            req.include_source,
        )? {
            return Ok(cfg);
        }
    }
    Ok(res)
}

/// Says so in the answer when the file a query or `path` names could not be read.
fn note_unread_file(res: &mut ExploreResult, file: &Path) {
    if let Some(note) = crate::search::unread_file_note(file) {
        res.scope_note = Some(match res.scope_note.take() {
            Some(prev) => format!("{note}; {prev}"),
            None => note,
        });
    }
}

fn explore_at_root_once(
    req: &ExploreRequest,
    root: &Path,
    orig_file: Option<&Path>,
) -> Result<ExploreResult, String> {
    let orig_parent = orig_file.and_then(Path::parent);
    let trimmed_q = req.query.trim();
    // `src/app.go Type.run Type.stop`: an existing source file, then what to look up in it.
    if let Some((first, rest)) = trimmed_q.split_once(char::is_whitespace)
        && !rest.trim().is_empty()
        && looks_like_file_path(first)
        && for_path(Path::new(first)).is_some()
    {
        let file = root.join(first);
        if crate::vfs::is_file(&file)
            && let Ok(safe) = validate_path_within_root(&file, root)
        {
            let rest_req = ExploreRequest {
                query: rest.trim().to_string(),
                path: req.path.clone(),
                max_results: req.max_results,
                include_source: req.include_source,
            };
            // Through `explore_at_root`, so a key in the named config file is found too. Pinned:
            // a named file counts even when `--exclude` or an ignore rule hides it.
            let mut res = crate::search::with_pinned_file(&safe, || {
                explore_at_root(&rest_req, root, Some(&safe))
            })?;
            note_unread_file(&mut res, &safe);
            return Ok(res);
        }
    }
    // `client.py` for `pkg/client.py`: a bare file name finds the file.
    if !trimmed_q.contains(['/', '\\', ' '])
        && looks_like_file_path(trimmed_q)
        && !crate::vfs::exists(&root.join(trimmed_q))
        && orig_parent.is_none_or(|p| !crate::vfs::exists(&p.join(trimmed_q)))
    {
        let found: Vec<PathBuf> = if crate::vfs::is_broker_active() {
            crate::vfs::walk_files(root, true, &[])
                .into_iter()
                .filter(|p| p.file_name() == Some(std::ffi::OsStr::new(trimmed_q)))
                .take(20)
                .map(|p| p.strip_prefix(root).unwrap_or(&p).to_path_buf())
                .collect()
        } else {
            crate::vfs::walk_builder(root, true)
                .build()
                .filter_map(Result::ok)
                .filter(|e| e.file_type().is_some_and(|t| t.is_file()))
                .filter(|e| e.file_name() == trimmed_q)
                .take(20)
                .map(|e| {
                    e.path()
                        .strip_prefix(root)
                        .unwrap_or(e.path())
                        .to_path_buf()
                })
                .collect()
        };
        match found.as_slice() {
            [one] => {
                let rel = ExploreRequest {
                    query: one.display().to_string(),
                    path: req.path.clone(),
                    max_results: req.max_results,
                    include_source: req.include_source,
                };
                return explore_at_root_once(&rel, root, orig_file);
            }
            [] => {}
            many => {
                let session = QuerySession::new(root.to_path_buf());
                let mut res = session.build_result(
                    trimmed_q,
                    trimmed_q,
                    &[],
                    &[],
                    &[],
                    0,
                    &[],
                    &[],
                    req.max_results,
                    req.include_source,
                    ResultKind::Calls,
                );
                res.scope_note = Some(format!(
                    "`{trimmed_q}` is {} files; ask for one by its path: {}.",
                    many.len(),
                    many.iter()
                        .map(|p| p.display().to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
                return Ok(res);
            }
        }
    }
    // `application.properties`, `pom.xml`: a file haluz does not parse. Say where it is, not `0`.
    if !trimmed_q.contains(['/', '\\', ' '])
        && for_path(Path::new(trimmed_q)).is_none()
        && let Some((stem, ext)) = trimmed_q.rsplit_once('.')
        && !stem.is_empty()
        && stem.starts_with(|c: char| c.is_lowercase())
        && matches!(
            ext,
            "properties"
                | "xml"
                | "yml"
                | "yaml"
                | "json"
                | "toml"
                | "ini"
                | "cfg"
                | "conf"
                | "gradle"
                | "kts"
                | "txt"
                | "md"
                | "env"
                | "lock"
                | "csv"
                | "tf"
        )
    {
        let found: Vec<String> = if crate::vfs::is_broker_active() {
            crate::vfs::walk_files(root, false, &[])
                .into_iter()
                .filter(|p| p.file_name() == Some(std::ffi::OsStr::new(trimmed_q)))
                .take(20)
                .map(|p| p.strip_prefix(root).unwrap_or(&p).display().to_string())
                .collect()
        } else {
            crate::vfs::walk_builder(root, false)
                .build()
                .filter_map(Result::ok)
                .filter(|e| e.file_type().is_some_and(|t| t.is_file()))
                .filter(|e| e.file_name() == trimmed_q)
                .take(20)
                .map(|e| {
                    e.path()
                        .strip_prefix(root)
                        .unwrap_or(e.path())
                        .display()
                        .to_string()
                })
                .collect()
        };
        if !found.is_empty() {
            let session = QuerySession::new(root.to_path_buf());
            let mut res = session.build_result(
                trimmed_q,
                trimmed_q,
                &[],
                &[],
                &[],
                0,
                &[],
                &[],
                req.max_results,
                req.include_source,
                ResultKind::Calls,
            );
            res.scope_note = Some(format!(
                "`{trimmed_q}` is not a language haluz parses (no outline). Found: {}. Read it directly.",
                found.join(", ")
            ));
            return Ok(res);
        }
    }
    // A path with spaces counts only when that file exists, so prose like `read src/a.rs` stays a query.
    let spaced_file = trimmed_q.contains(char::is_whitespace)
        && for_path(Path::new(trimmed_q)).is_some()
        && (crate::vfs::is_file(&root.join(trimmed_q))
            || orig_parent.is_some_and(|p| crate::vfs::is_file(&p.join(trimmed_q))));
    if spaced_file || looks_like_file_path(trimmed_q) {
        let q_path = Path::new(trimmed_q);
        let candidate = if q_path.is_absolute() {
            q_path.to_path_buf()
        } else {
            let direct = root.join(q_path);
            if crate::vfs::exists(&direct) {
                direct
            } else if let Some(p) = orig_parent {
                p.join(q_path)
            } else {
                direct
            }
        };
        if crate::vfs::exists(&candidate) {
            let safe_path = validate_path_within_root(&candidate, root)?;
            if crate::vfs::is_file(&safe_path) && for_path(&safe_path).is_some() {
                let mut session = QuerySession::new(root.to_path_buf());
                return session.explore_file_outline(&req.query, &safe_path, req.max_results);
            }
        } else if trimmed_q.contains("..") {
            return Err(format!("access denied or file not found: `{trimmed_q}`"));
        } else if (trimmed_q.contains('/') || trimmed_q.contains('\\'))
            && for_path(q_path).is_some()
        {
            // A source path that does not exist must not fall through to a fuzzy text search.
            return Err(format!("file not found: `{trimmed_q}`"));
        }
    }

    let parsed = parse_query(&req.query);
    let mut session = QuerySession::new(root.to_path_buf());
    session.prefer_path = orig_file.map(Path::to_path_buf);
    if attribute_phrases(&req.query).is_some()
        && let Some(lit) =
            session.try_literal_phrase_search(&req.query, req.max_results, req.include_source)?
    {
        return Ok(lit);
    }

    match parsed {
        ParsedQuery::Qualified {
            owner_type,
            symbol,
            arg_types,
        } => {
            let mut res = session.explore_symbol(
                &req.query,
                owner_type.as_deref(),
                &symbol,
                arg_types.as_deref(),
                false,
                req.max_results,
                req.include_source,
            )?;
            // `Store.save` where `Store` is `import { Storage as Store }`.
            if res.total_defs == 0
                && let Some(owner) = owner_type.as_deref()
                && let Some(orig) = session.import_alias_target(owner)?
            {
                res = session.explore_symbol(
                    &req.query,
                    Some(&orig),
                    &symbol,
                    arg_types.as_deref(),
                    false,
                    req.max_results,
                    req.include_source,
                )?;
                res.query = format!("{} (`{owner}` is an import alias of `{orig}`)", req.query);
            }
            // `Storage.Builder`: a nested type, not a member.
            if res.total_defs == 0
                && res.total_calls == 0
                && arg_types.is_none()
                && starts_uppercase(&symbol)
            {
                let nested = session.explore_single_ident(
                    &req.query,
                    &symbol,
                    false,
                    req.max_results,
                    req.include_source,
                )?;
                let mut nested = nested;
                // `StatusA.Converter`: only the `Converter` that sits inside `StatusA`.
                if let Some(owner) = owner_type.as_deref() {
                    let mut owner_spans: Vec<(String, usize, usize)> = Vec::new();
                    for (path, facts) in &session.files {
                        for t in facts.types.iter().filter(|t| t.name == owner) {
                            owner_spans.push((
                                session.rel_path(path),
                                t.span.start_line,
                                t.span.end_line,
                            ));
                        }
                    }
                    if !owner_spans.is_empty() {
                        nested.types.retain(|t| {
                            owner_spans.iter().any(|(p, from, to)| {
                                *p == t.path && *from <= t.start_line && t.end_line <= *to
                            })
                        });
                        // The members and usages listed belong to the kept types only.
                        let kept: Vec<(String, usize, usize)> = nested
                            .types
                            .iter()
                            .map(|t| (t.path.clone(), t.start_line, t.end_line))
                            .collect();
                        nested.defs.retain(|d| {
                            kept.iter().any(|(p, from, to)| {
                                *p == d.path && *from <= d.start_line && d.end_line <= *to
                            })
                        });
                        nested.total_types = nested.types.len();
                        nested.total_defs = nested.types.len() + nested.defs.len();
                        nested.truncated_defs.clear();
                    }
                }
                if !nested.types.is_empty() {
                    return Ok(nested);
                }
            }
            // `MyEnum enum`: the second word is no member of the first; look each up on its own.
            if res.total_defs == 0
                && res.total_calls == 0
                && req.query.trim().contains(char::is_whitespace)
                && let Some(joined) = session.explore_terms(
                    &req.query,
                    &extract_query_tokens(&req.query),
                    req.max_results,
                    req.include_source,
                    true,
                )?
            {
                return Ok(joined);
            }
            if res.total_defs == 0
                && res.total_calls == 0
                && req.query.trim().contains(char::is_whitespace)
                && let Some(lit) = session.try_literal_phrase_search(
                    &req.query,
                    req.max_results,
                    req.include_source,
                )?
            {
                return Ok(lit);
            }
            Ok(res)
        }
        ParsedQuery::SingleIdent {
            ident,
            selector_hint,
        } => session.explore_single_ident(
            &req.query,
            &ident,
            selector_hint,
            req.max_results,
            req.include_source,
        ),
        ParsedQuery::Natural(tokens) => {
            if let Some(res) = session.explore_terms(
                &req.query,
                &tokens,
                req.max_results,
                req.include_source,
                false,
            )? {
                return Ok(res);
            }
            session.explore_natural(&req.query, &tokens, req.max_results, req.include_source)
        }
    }
}

/// Candidate files of a qualified query, the owner's exact types and its hierarchy.
type OwnerScope = (Vec<PathBuf>, HashSet<String>, HashSet<String>);

/// A memoized receiver type, the least depth it holds for, and whether it leaned on a blind
/// return-type agreement.
type MemoEntry = (Option<(String, String)>, u8, bool);

/// Ephemeral per-query parsing and resolution session. Dropped after every `explore` call.
struct QuerySession {
    root: PathBuf,
    files: BTreeMap<PathBuf, FileFacts>,
    sources: HashMap<PathBuf, String>,
    ident_search_cache: HashMap<String, (usize, Vec<PathBuf>, usize)>,
    return_type_cache: HashMap<(Option<String>, String, usize), Option<String>>,
    field_type_cache: HashMap<(String, String), Option<String>>,
    extra_walks_remaining: usize,
    /// The queried member name; facts about other names are dropped at parse time.
    focus: Option<String>,
    /// Source files from an owner query's walk keyed by `flat_name` of their stem; lets helper
    /// lookups go by file name.
    files_by_name: HashMap<String, Vec<PathBuf>>,
    /// The same files by parent directory, for package imports (Go, Java, Kotlin).
    files_by_dir: HashMap<PathBuf, Vec<PathBuf>>,
    truncated_files: usize,
    /// File passed as `path`; its matches sort first, before results are truncated.
    prefer_path: Option<PathBuf>,
    /// Declaration patterns callee lookups already scanned for: one scan per type or name.
    declaring_scanned: HashSet<String>,
    /// `Some` under `with_overload_misses`: the calls kept aside.
    overload_misses: Option<Vec<MatchedCall>>,
    /// Resolved receivers by a hash of the call context and the receiver expression: a chain's
    /// inner receiver is asked for by several rules, and without the memo each link multiplied
    /// the work.
    receiver_memo: HashMap<u64, MemoEntry>,
    /// Return types taken from every loaded same-named method agreeing, the receiver unknown.
    blind_hits: usize,
    /// `inferred_return` by (calling file, owner, function).
    inferred_returns: HashMap<(PathBuf, Option<String>, String), Option<String>>,
    /// Times a resolution stopped at `MAX_RESOLVE_DEPTH`. An answer reached past such a stop holds
    /// only for requests as deep or deeper; a shallower one may get further.
    depth_cutoffs: usize,
    /// Receiver resolutions left before the query gives up on the rest (`resolve_budget_note`).
    resolve_budget: usize,
    /// A chain's links are being resolved innermost first (`receiver_spine`).
    warming: bool,
    /// `names_repo_type` by (file, type name).
    origins: HashMap<(PathBuf, String), Option<bool>>,
    /// Aliases and dependencies the npm config files of a directory declare.
    npm_dirs: HashMap<PathBuf, origin::NpmDir>,
    /// Loaded types by case-folded name, with the homes of names several share.
    named_types: HashMap<String, twins::NamedTypes>,
}

impl QuerySession {
    fn new(root: PathBuf) -> Self {
        Self {
            root,
            files: BTreeMap::new(),
            sources: HashMap::new(),
            ident_search_cache: HashMap::new(),
            return_type_cache: HashMap::new(),
            field_type_cache: HashMap::new(),
            extra_walks_remaining: 0,
            focus: None,
            files_by_name: HashMap::new(),
            files_by_dir: HashMap::new(),
            truncated_files: 0,
            prefer_path: None,
            declaring_scanned: HashSet::new(),
            overload_misses: KEEP_OVERLOAD_MISSES.with(Cell::get).then(Vec::new),
            receiver_memo: HashMap::new(),
            blind_hits: 0,
            inferred_returns: HashMap::new(),
            depth_cutoffs: 0,
            resolve_budget: MAX_RESOLVE_STEPS,
            warming: false,
            origins: HashMap::new(),
            npm_dirs: HashMap::new(),
            named_types: HashMap::new(),
        }
    }

    /// Whether a resolution `depth` levels down must stop; counts the stop (`depth_cutoffs`).
    fn too_deep(&mut self, depth: u8) -> bool {
        let deep = depth > MAX_RESOLVE_DEPTH;
        self.depth_cutoffs += usize::from(deep);
        deep
    }

    /// The note an answer carries when `resolve_budget` ran out: some receivers stayed unresolved.
    fn resolve_budget_note(&self) -> Option<String> {
        (self.resolve_budget == 0).then(|| {
            "type resolution stopped at its step limit; some calls may be unresolved".to_string()
        })
    }

    fn note_truncated(&mut self, skipped: usize) {
        self.truncated_files = self.truncated_files.max(skipped);
    }

    /// Fills `files_by_name` / `files_by_dir` from a walk's source files.
    fn index_source_files(&mut self, files: Vec<PathBuf>) {
        for p in files {
            if let Some(dir) = p.parent() {
                self.files_by_dir
                    .entry(dir.to_path_buf())
                    .or_default()
                    .push(p.clone());
            }
            if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
                self.files_by_name
                    .entry(flat_name(stem))
                    .or_default()
                    .push(p);
            }
        }
    }

    fn load_files_parallel(&mut self, paths: &[PathBuf]) {
        let missing: Vec<PathBuf> = paths
            .iter()
            .filter(|p| !self.files.contains_key(*p))
            .cloned()
            .collect();
        if missing.is_empty() {
            return;
        }
        let mut templates = Vec::new();
        for (path, content, mut facts) in parse_files_parallel(&missing, self.focus.as_deref()) {
            add_removed_defs(&path, &mut facts);
            if facts.lang == LangId::Html && !crate::lang::web::is_component(&path) {
                templates.push(path.clone());
            }
            self.sources.insert(path.clone(), content);
            self.files.insert(path.clone(), facts);
            self.index_types(&path);
        }
        self.bind_templates(&templates);
        // A receiver left unresolved may resolve with the new files' declarations.
        self.receiver_memo.clear();
        self.inferred_returns.clear();
    }

    /// An external Angular template belongs to the classes whose `@Component` names it in
    /// `templateUrl` (`GfXRayPageComponent` of `x-ray-page.component.html`), not to the class its
    /// file name suggests, which the extractor bound it to. Owners come from the loaded `.ts`
    /// files and the template's sibling `.ts` files, read directly; with none, the guess stays.
    fn bind_templates(&mut self, templates: &[PathBuf]) {
        if templates.is_empty() {
            return;
        }
        let mut named: Vec<(PathBuf, String)> = (self.sources.iter())
            .filter(|(p, _)| p.extension().is_some_and(|e| e == "ts"))
            .flat_map(|(p, src)| template_urls(p, src))
            .collect();
        for t in templates {
            for ts in crate::lang::web::template_siblings(t) {
                if !self.sources.contains_key(&ts)
                    && let Some(b) =
                        crate::vfs::read_file_capped(&ts, crate::search::MAX_FILE_BYTES)
                    && let Ok(src) = String::from_utf8(b)
                {
                    named.extend(template_urls(&ts, &src));
                }
            }
            let mut owners: Vec<String> = Vec::new();
            for (_, c) in named.iter().filter(|(p, _)| p == t) {
                if !owners.contains(c) {
                    owners.push(c.clone());
                }
            }
            let (Some(first), Some(facts)) = (owners.first(), self.files.get_mut(t)) else {
                continue;
            };
            let guess = crate::lang::web::template_class_guess(t);
            for c in facts.calls.iter_mut().chain(facts.method_refs.iter_mut()) {
                if c.enclosing_type.as_deref() == Some(&guess) {
                    c.enclosing_type = Some(first.clone());
                }
            }
            for s in &mut facts.symbols {
                if s.owner_type.as_deref() == Some(&guess) {
                    s.owner_type = Some(first.clone());
                }
            }
            // A template several components share is each one's: its uses fit every owner.
            let bound: Vec<CallSite> = (facts.calls.iter())
                .filter(|c| c.enclosing_type.as_ref() == Some(first))
                .cloned()
                .collect();
            for other in &owners[1..] {
                facts.calls.extend(bound.iter().cloned().map(|c| CallSite {
                    enclosing_type: Some(other.clone()),
                    ..c
                }));
            }
        }
    }

    /// Sets the name parsing trims facts to (`None`: keep all). Files trimmed for another name
    /// (`Scan Finding` queries) lack facts this one needs, so they are parsed again.
    fn set_focus(&mut self, name: Option<&str>) {
        let stale = self
            .focus
            .as_deref()
            .is_some_and(|old| name.is_none_or(|new| !eq_ignore_case(old, new)));
        if stale {
            self.files.clear();
            self.sources.clear();
            self.named_types.clear();
            self.receiver_memo.clear();
            self.inferred_returns.clear();
        }
        self.focus = name.map(str::to_string);
    }

    fn search_ident(&mut self, ident: &str, max_files: usize) -> Result<CandidateScan, String> {
        if let Some((cached_max, cached_paths, cached_total)) = self.ident_search_cache.get(ident)
            && (*cached_max >= max_files || cached_paths.len() < *cached_max)
        {
            let mut res = cached_paths.clone();
            res.truncate(max_files);
            return Ok(CandidateScan {
                files: res,
                total_matched: *cached_total,
            });
        }
        let exts = all_extensions();
        let mut pat = ident_boundary_pattern(ident);
        // `.btn { &-primary {} &__icon {} }` defines `btn-primary` / `btn__icon` without the text.
        let nestable = ident.contains('-') || ident.contains("__");
        for (at, _) in ident
            .match_indices(['-', '_'])
            .filter(|&(at, _)| nestable && at > 0)
        {
            let suffix = &ident[at..];
            if suffix.bytes().any(|b| b.is_ascii_alphanumeric()) {
                pat.push_str(&format!(
                    "|(?-u)&{}(?:$|[^A-Za-z0-9_-])",
                    regex_escape(suffix)
                ));
            }
        }
        let mut scan = find_candidate_files(&self.root, &pat, &exts, max_files)?;
        // A file that lost its definition of `ident` may no longer mention it.
        REMOVED_DEFS.with_borrow(|all| {
            for (path, gone) in all {
                let defines = gone.symbols.iter().any(|s| s.name == ident)
                    || (gone.types.iter())
                        .any(|t| t.name == ident || t.fields.iter().any(|f| f.name == ident));
                if defines && !scan.files.contains(path) {
                    scan.files.push(path.clone());
                }
            }
        });
        self.ident_search_cache.insert(
            ident.to_string(),
            (max_files, scan.files.clone(), scan.total_matched),
        );
        Ok(scan)
    }

    /// Files that may declare `ty` as seen from `from`, found without a content walk: named
    /// after it, else what an import of `from` points to (`import { Repo } from './data'`,
    /// `from app.models import Repo`, Go/Java/Kotlin package directories, Rust modules).
    /// shortcut: a C# type in a file named otherwise stays unresolved (namespaces do not map to
    /// paths); a content walk would find it but doubles large-repo queries.
    fn files_for_type(&self, ty: &str, from: &FileFacts) -> Vec<PathBuf> {
        let named = self.files_named(ty);
        if !named.is_empty() {
            return named;
        }
        // Lombok's `PostBuilder` lives in `Post`'s file.
        if let Some(base) = ty
            .strip_suffix("BuilderImpl")
            .or_else(|| ty.strip_suffix("Builder"))
            .filter(|b| starts_uppercase(b))
        {
            let named = self.files_named(base);
            if !named.is_empty() {
                return named;
            }
        }
        let mut out = Vec::new();
        let ty = ty.split('<').next().unwrap_or(ty);
        let (qual, base) = match ty.rsplit_once(['.', ':']) {
            Some((q, b)) => (Some(q.trim_end_matches(':')), b),
            None => (None, ty),
        };
        for imp in &from.imports {
            if imp.local_name == base || qual.is_some_and(|q| imp.local_name == q) {
                out.extend(self.import_files(&from.path, from.lang, imp));
            }
        }
        // Go: an unqualified type lives in the same package, i.e. directory.
        if from.lang == LangId::Go
            && qual.is_none()
            && let Some(same) = from.path.parent().and_then(|d| self.files_by_dir.get(d))
        {
            out.extend(same.iter().cloned());
        }
        out.sort();
        out.dedup();
        out.truncate(MAX_HELPER_FILES);
        out
    }

    /// Whether a receiver-less call of `name` in `facts`' file means another function than the
    /// one in `home`: one the file defines itself, or one it imports from a file mapped elsewhere.
    fn calls_own_free_function(&self, facts: &FileFacts, name: &str, home: &Path) -> bool {
        if !own_function_shadows(facts.lang) {
            return false;
        }
        // Go: a bare call names its own package (directory), short of a dot import.
        if facts.lang == LangId::Go
            && facts.path.parent() != home.parent()
            && !self
                .sources
                .get(&facts.path)
                .is_some_and(|s| s.contains(". \""))
        {
            return true;
        }
        facts
            .symbols
            .iter()
            .any(|s| s.name == name && s.owner_type.is_none() && s.kind == SymbolKind::Function)
            || facts.imports.iter().any(|imp| {
                imp.local_name == name && {
                    let files = self.import_files(&facts.path, facts.lang, imp);
                    !files.is_empty() && !files.iter().any(|f| f == home)
                }
            })
    }

    /// Source files an import refers to; empty when its module does not map to a path.
    fn import_files(&self, from: &Path, lang: LangId, imp: &Import) -> Vec<PathBuf> {
        let module = imp.module_path.trim_matches(['"', '\'', '`']);
        let by_suffix = |segs: &[&str], init: &str| -> Vec<PathBuf> {
            let Some(last) = segs.last() else {
                return Vec::new();
            };
            let suffix: PathBuf = segs.iter().collect();
            let package = suffix.join(init);
            [flat_name(last), flat_name(init)]
                .iter()
                .filter_map(|k| self.files_by_name.get(k))
                .flatten()
                .filter(|p| {
                    let bare = p.with_extension("");
                    bare.ends_with(&suffix) || bare.ends_with(&package)
                })
                .cloned()
                .collect()
        };
        // The longest directory suffix that exists: Go import paths carry a module prefix
        // (`github.com/acme/app/service`) the checkout does not. Two segments at least, so an
        // external `java.util` or `net/http` does not match every `util/` or `http/` directory.
        let in_dir = |segs: &[&str]| -> Vec<PathBuf> {
            let segs: Vec<&str> = segs.iter().copied().filter(|s| !s.is_empty()).collect();
            (segs.len().min(2)..=segs.len())
                .rev()
                .map(|k| segs[segs.len() - k..].iter().collect::<PathBuf>())
                .map(|suffix| {
                    self.files_by_dir
                        .iter()
                        .filter(|(d, _)| d.ends_with(&suffix))
                        .flat_map(|(_, fs)| fs.iter().cloned())
                        .collect::<Vec<_>>()
                })
                .find(|fs| !fs.is_empty())
                .unwrap_or_default()
        };
        match lang {
            LangId::TypeScript | LangId::JavaScript if module.starts_with('.') => {
                let target = join_relative(from, module);
                // ESM TypeScript imports `./repo.js` for `repo.ts`.
                let bare = match target.extension().and_then(|e| e.to_str()) {
                    Some("js" | "ts" | "tsx" | "jsx" | "mjs" | "cjs" | "mts" | "cts") => {
                        target.with_extension("")
                    }
                    _ => target,
                };
                let Some(stem) = bare.file_name().and_then(|s| s.to_str()) else {
                    return Vec::new();
                };
                [flat_name(stem), "index".to_string()]
                    .iter()
                    .filter_map(|k| self.files_by_name.get(k))
                    .flatten()
                    .filter(|p| p.with_extension("") == bare || p.parent() == Some(bare.as_path()))
                    .cloned()
                    .collect()
            }
            LangId::Python => {
                let segs: Vec<&str> = module.split('.').filter(|s| !s.is_empty()).collect();
                let mut files = by_suffix(&segs, "__init__");
                // `from app import models`: the imported name may be the module itself.
                let mut with_name = segs.clone();
                with_name.push(&imp.original_name);
                files.extend(by_suffix(&with_name, "__init__"));
                files
            }
            LangId::Rust => {
                let segs: Vec<&str> = module
                    .split("::")
                    .filter(|s| !matches!(*s, "" | "crate" | "self" | "super"))
                    .collect();
                // `use crate::store::Repo`: the module is `store`.
                match segs.split_last() {
                    Some((_, module_segs)) if !module_segs.is_empty() => {
                        by_suffix(module_segs, "mod")
                    }
                    _ => Vec::new(),
                }
            }
            LangId::Go => in_dir(&module.split('/').collect::<Vec<_>>()),
            LangId::Java | LangId::Kotlin | LangId::Scala => {
                let segs: Vec<&str> = module.split('.').collect();
                // `com.acme.data.Repo`: the package directory `acme/data`.
                segs.split_last()
                    .map_or_else(Vec::new, |(_, pkg)| in_dir(pkg))
            }
            _ => Vec::new(),
        }
    }

    /// Source files named after `ty` (`Repo.java`, `repo.ts`, `repo_service.go` for
    /// `RepoService`): the usual home of its definition, found without reading file contents.
    /// Whether `path` is in the package/module `pkg`: by directory name, or (Go) by its `package`
    /// clause, since the checkout folder of a library root rarely carries the package name.
    fn in_package(&self, path: &Path, pkg: &str) -> bool {
        in_module(path, pkg)
            || self.sources.get(path).is_some_and(|src| {
                src.lines()
                    .take(60)
                    .any(|l| l.strip_prefix("package ").is_some_and(|n| n.trim() == pkg))
            })
    }

    /// The query picks one of several same-named `owner` types: `com.acme.svc.UserService.find`
    /// by its package qualifier, `svc/UserService.java UserService.find` by the file it names.
    fn twins(&self, raw_query: &str, owner: &str, symbol: &str) -> Option<Twins> {
        let all = self.twin_homes(owner, None)?;
        let last = raw_query.split_whitespace().last().unwrap_or_default();
        let last = last.split('(').next().unwrap_or_default();
        let qualifier = last
            .strip_suffix(symbol)
            .and_then(|q| q.strip_suffix('.'))
            .and_then(|q| q.strip_suffix(owner))
            .and_then(|q| q.strip_suffix('.').or_else(|| q.strip_suffix("::")))
            .filter(|q| !q.is_empty());
        let meant = match qualifier {
            Some(q) => twins::match_ns(q, &all),
            None => self
                .prefer_path
                .as_ref()
                .and_then(|p| self.owner_home(p, owner, None)),
        }?;
        Some(Twins {
            owner: owner.to_string(),
            meant,
            all,
        })
    }

    /// Java: every def owned by `ty` is a nested `Outer.ty` (no Lombok builder), and the calling
    /// file names `ty` but never `Outer`: its `ty` is another, same-named type.
    // shortcut: a subclass of a subclass of `Outer` sees `ty` too; read supertypes if that shows up.
    fn hidden_nested_owner(
        &self,
        path: &Path,
        facts: &FileFacts,
        defs: &[MatchedDef],
        ty: &str,
    ) -> bool {
        if facts.lang != LangId::Java {
            return false;
        }
        let Some(src) = self.sources.get(path) else {
            return false;
        };
        let names = |word: &str| {
            src.match_indices(word).any(|(i, _)| {
                let ident = |c: char| c.is_alphanumeric() || c == '_';
                !src[..i].ends_with(ident) && !src[i + word.len()..].starts_with(ident)
            })
        };
        // A type the file never names reached it through a call or callback, typed elsewhere.
        if !names(ty) {
            return false;
        }
        let mut owned = defs
            .iter()
            .filter(|d| d.def.owner_type.as_deref() == Some(ty))
            .peekable();
        owned.peek().is_some()
            && owned.all(|d| {
                d.path != path
                    && !d.def.signature.ends_with("// lombok")
                    && self.files.get(&d.path).is_some_and(|f| {
                        lexical_outers(f, ty)
                            .first()
                            .is_some_and(|outer| !names(outer))
                    })
            })
    }

    fn files_named(&self, ty: &str) -> Vec<PathBuf> {
        let ty = ty.split('<').next().unwrap_or(ty);
        let base = ty.rsplit(['.', ':']).next().unwrap_or(ty);
        let mut files = self
            .files_by_name
            .get(&flat_name(base))
            .cloned()
            .unwrap_or_default();
        files.truncate(MAX_HELPER_FILES);
        files
    }

    fn search_any_ident(
        &self,
        idents: &[String],
        max_files: usize,
    ) -> Result<CandidateScan, String> {
        let exts = all_extensions();
        let alts: Vec<String> = idents.iter().map(|s| ident_boundary_pattern(s)).collect();
        let pat = alts.join("|");
        find_candidate_files(&self.root, &pat, &exts, max_files)
    }

    /// True when every loaded declaration of `name` is a type that cannot be subclassed.
    fn is_leaf_type(&self, name: &str) -> bool {
        let mut found = false;
        for (path, facts) in &self.files {
            let ci = facts.lang.is_case_insensitive();
            for td in facts.types.iter().filter(|td| eq_name(&td.name, name, ci)) {
                let src = self.sources.get(path).map_or("", String::as_str);
                if !type_is_leaf(facts.lang, src, td) {
                    return false;
                }
                found = true;
            }
        }
        found
    }

    fn rel_path(&self, path: &Path) -> String {
        let rel = self.rel_path_native(path);
        // One output format on every OS; on Unix `\\` is a legal file-name byte, so keep it.
        if cfg!(windows) {
            rel.replace('\\', "/")
        } else {
            rel
        }
    }

    fn rel_path_native(&self, path: &Path) -> String {
        if let Ok(rel) = path.strip_prefix(&self.root) {
            if rel.as_os_str().is_empty() {
                // The root is a single file.
                return path.file_name().map_or_else(
                    || path.to_string_lossy().into_owned(),
                    |n| n.to_string_lossy().into_owned(),
                );
            }
            return rel.to_string_lossy().into_owned();
        }
        if let Ok(canon_root) = crate::vfs::canonicalize(&self.root)
            && let Ok(rel) = path.strip_prefix(&canon_root)
        {
            return rel.to_string_lossy().into_owned();
        }
        path.to_string_lossy().into_owned()
    }

    fn call_snippet(&self, path: &Path, byte_offset: usize, line: usize) -> String {
        self.sources.get(path).map_or_else(String::new, |src| {
            let s = line_snippet_at(src, byte_offset);
            if s.is_empty() {
                line_snippet_1based(src, line)
            } else {
                s
            }
        })
    }

    fn explore_file_outline(
        &mut self,
        raw_query: &str,
        file_path: &Path,
        max_results: usize,
    ) -> Result<ExploreResult, String> {
        let paths = vec![file_path.to_path_buf()];
        self.load_files_parallel(&paths);
        let Some(facts) = self.files.get(file_path) else {
            return Err(crate::search::unread_file_note(file_path)
                .unwrap_or_else(|| format!("could not parse file `{}`", plain_path(file_path))));
        };
        let type_defs: Vec<(PathBuf, TypeDef)> = facts
            .types
            .iter()
            .cloned()
            .map(|td| (file_path.to_path_buf(), td))
            .collect();
        let mut seen_defs: HashSet<(usize, usize, String)> = HashSet::new();
        let mut defs: Vec<MatchedDef> = facts
            .symbols
            .iter()
            .enumerate()
            .filter(|(_, sym)| {
                seen_defs.insert((
                    sym.span.start_line,
                    sym.span.end_line,
                    sym.signature.clone(),
                ))
            })
            .map(|(idx, sym)| MatchedDef {
                path: file_path.to_path_buf(),
                sym_idx: idx,
                def: sym.clone(),
            })
            .collect();
        // Read top to bottom: module constants are appended after the extractor's symbols.
        defs.sort_by_key(|d| d.def.span.start_line);
        // A configuration file lists its top two levels; the leaves are found by key.
        let mut nested_keys = 0;
        if facts.lang.is_config() {
            let before = defs.len();
            defs.retain(|d| {
                d.def
                    .owner_type
                    .as_deref()
                    .is_none_or(|o| o.split('.').count() <= 2)
            });
            nested_keys = before - defs.len();
        }

        let mut outline_calls: Vec<MatchedCall> = Vec::new();
        if facts.lang == LangId::Html {
            let src_bytes = self.sources.get(file_path).map(String::as_bytes);
            let mut seen_calls: HashSet<(usize, String)> = HashSet::new();
            for c in &facts.calls {
                let is_custom_tag =
                    src_bytes.and_then(|b| b.get(c.byte_offset.saturating_sub(1))) == Some(&b'<');
                let is_test_hook = c.callee_name.starts_with("data-test")
                    || c.callee_name.starts_with("data-cy")
                    || c.callee_name.starts_with("data-qa");
                if (c.receiver.is_some() || is_custom_tag || is_test_hook)
                    && seen_calls.insert((c.line, c.callee_name.clone()))
                {
                    let reason = if is_custom_tag {
                        "component"
                    } else if is_test_hook {
                        "test hook"
                    } else {
                        "template binding"
                    };
                    outline_calls.push(MatchedCall {
                        path: file_path.to_path_buf(),
                        line: c.line,
                        enclosing: c
                            .enclosing_type
                            .clone()
                            .unwrap_or_else(|| "<top-level>".to_string()),
                        confidence: Confidence::Exact,
                        // Several bindings share a line: name the one this entry is for.
                        reason: if reason == "template binding" {
                            format!("{reason} `{}`", c.callee_name)
                        } else {
                            reason.to_string()
                        },
                        snippet: self.call_snippet(file_path, c.byte_offset, c.line),
                        sort_rank: 0,
                        arity: None,
                    });
                }
            }
        }

        let label = self.rel_path(file_path);
        let mut res = self.build_result(
            raw_query,
            &label,
            &defs,
            &type_defs,
            &outline_calls,
            0,
            &[],
            &[],
            // Config outlines can be huge (`package-lock.json`): they keep `max_results`.
            if facts.lang.is_config() {
                max_results
            } else {
                max_results.max(MIN_OUTLINE_RESULTS)
            },
            false,
            ResultKind::Calls,
        );
        if nested_keys > 0 {
            res.scope_note = Some(format!(
                "{nested_keys} deeper key(s) not listed; ask for one by its path (`a.b.c`)."
            ));
        }
        Ok(res)
    }

    #[allow(clippy::too_many_arguments)]
    fn explore_symbol(
        &mut self,
        raw_query: &str,
        owner_type: Option<&str>,
        symbol: &str,
        arg_types: Option<&[String]>,
        selector_hint: bool,
        max_results: usize,
        include_source: bool,
    ) -> Result<ExploreResult, String> {
        self.set_focus(Some(symbol));
        self.files_by_name.clear();
        self.files_by_dir.clear();
        let (mut candidates, exact_types, hierarchy_types) = if let Some(owner) = owner_type {
            self.owner_candidates(owner, symbol)?
        } else {
            let candidates = self.symbol_candidates(symbol, arg_types.is_some())?;
            (candidates, HashSet::new(), HashSet::new())
        };

        // `storage.Open` / `utils.parse`: the owner is a package or namespace import, so free
        // functions in that module are its members.
        let owner_module = owner_type.and_then(|owner| {
            candidates
                .iter()
                .filter_map(|p| self.files.get(p))
                .flat_map(|f| f.imports.iter())
                .find(|i| is_module_import(i, owner))
                .map(module_dir_name)
        });
        let mut defs: Vec<MatchedDef> = Vec::new();
        for path in &candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            for (idx, sym) in facts.symbols.iter().enumerate() {
                if !eq_name(&sym.name, symbol, ci) {
                    continue;
                }
                if let Some(owner) = owner_type {
                    let sym_owner = sym.owner_type.as_deref().unwrap_or("");
                    let matches_owner = eq_name(sym_owner, owner, ci)
                        || sym
                            .trait_name
                            .as_deref()
                            .is_some_and(|t| eq_name(t, owner, ci))
                        || set_contains(&exact_types, sym_owner, ci)
                        || set_contains(&hierarchy_types, sym_owner, ci)
                        || (sym.owner_type.is_none()
                            && owner_module.as_deref().is_some_and(|m| in_module(path, m)));
                    if !matches_owner {
                        continue;
                    }
                }
                if let Some(expected_args) = arg_types
                    && !def_matches_arg_types(sym, expected_args)
                {
                    continue;
                }
                defs.push(MatchedDef {
                    path: path.clone(),
                    sym_idx: idx,
                    def: sym.clone(),
                });
            }
        }
        // `Storage.Name`, `Color.Red`: a field, property, constant or enum member.
        let only_members = defs.iter().all(|d| d.def.kind == SymbolKind::Variable);
        // A bare `vlastniNazev` names a field when no method does. Only a compound name
        // (camelCase, snake_case) and a few owners: `size` or `id` is in half the classes.
        let compound = symbol.chars().skip(1).any(|c| c.is_uppercase() || c == '_');
        let bare_fields = owner_type.is_none() && defs.is_empty() && compound;
        let mut bare_exact: HashSet<String> = HashSet::new();
        if only_members && arg_types.is_none() && (owner_type.is_some() || bare_fields) {
            let mut found: Vec<MatchedDef> = Vec::new();
            for path in &candidates {
                let Some(facts) = self.files.get(path) else {
                    continue;
                };
                let ci = facts.lang.is_case_insensitive();
                let owners = facts.types.iter().filter(|td| match owner_type {
                    Some(owner) => {
                        eq_name(&td.name, owner, ci)
                            || set_contains(&exact_types, &td.name, ci)
                            || set_contains(&hierarchy_types, &td.name, ci)
                    }
                    None => true,
                });
                for (td, f) in owners.flat_map(|td| td.fields.iter().map(move |f| (td, f))) {
                    // A property with accessor bodies is already listed as a symbol.
                    if !eq_name(&f.name, symbol, ci)
                        || defs
                            .iter()
                            .chain(&found)
                            .any(|d| d.path == *path && d.def.span.start_line == f.span.start_line)
                    {
                        continue;
                    }
                    let signature = self
                        .sources
                        .get(path)
                        .and_then(|s| s.lines().nth(f.span.start_line.saturating_sub(1)))
                        .map_or_else(|| f.name.clone(), |l| l.trim().to_string());
                    found.push(MatchedDef {
                        path: path.clone(),
                        // No symbol: a field has no body to collect callees from.
                        sym_idx: usize::MAX,
                        def: SymbolDef {
                            name: f.name.clone(),
                            owner_type: Some(td.name.clone()),
                            trait_name: None,
                            kind: SymbolKind::Variable,
                            params: Vec::new(),
                            return_type: f.type_ref.clone(),
                            signature,
                            span: f.span,
                            locals: Vec::new(),
                        },
                    });
                }
            }
            if bare_fields {
                let owners: HashSet<&str> = found
                    .iter()
                    .filter_map(|d| d.def.owner_type.as_deref())
                    .collect();
                if owners.len() <= 6 {
                    bare_exact = owners.iter().map(|o| (*o).to_string()).collect();
                    defs.extend(found);
                }
            } else {
                defs.extend(found);
            }
        }
        let mut exact_types = if bare_exact.is_empty() {
            exact_types
        } else {
            bare_exact
        };

        // Java beans read and write fields through `getLastName()` / `setLastName(x)`; Lombok
        // generates them without a def, so their calls are searched either way.
        let field_query =
            !defs.is_empty() && defs.iter().all(|d| d.def.kind == SymbolKind::Variable);
        let mut field_defs = if field_query {
            defs.clone()
        } else {
            Vec::new()
        };
        let mut accessors: Vec<String> = Vec::new();
        if field_query
            && let Some(owner) = owner_type
            && defs.iter().any(|d| {
                self.files
                    .get(&d.path)
                    .is_some_and(|f| f.lang == LangId::Java)
            })
        {
            let mut cap = symbol.chars();
            let cap: String = cap
                .next()
                .map(|c| c.to_uppercase().chain(cap).collect())
                .unwrap_or_default();
            accessors = ["get", "is", "set", "with"]
                .map(|p| format!("{p}{cap}"))
                .to_vec();
            // Lombok's builder setter is named like the field, on `{Owner}Builder`.
            // shortcut: a subclass's `@SuperBuilder` inheriting the setter is not followed.
            let builders = [format!("{owner}Builder"), format!("{owner}BuilderImpl")];
            // shortcut: a second (Java-only) walk; fold the accessors into the first scan if
            // field queries on large Java repos get slow.
            let pat: Vec<String> = accessors
                .iter()
                .map(|a| ident_boundary_pattern(a))
                .collect();
            if let Ok(scan) =
                find_candidate_files(&self.root, &pat.join("|"), &["java"], MAX_SCAN_FILES)
            {
                self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
                self.load_files_parallel(&scan.files);
                let known: HashSet<PathBuf> = candidates.iter().cloned().collect();
                candidates.extend(scan.files.into_iter().filter(|p| !known.contains(p)));
            }
            for path in &candidates {
                let Some(facts) = self.files.get(path) else {
                    continue;
                };
                for (idx, sym) in facts.symbols.iter().enumerate() {
                    let owned = sym.owner_type.as_deref().is_some_and(|o| {
                        o == owner
                            || set_contains(&exact_types, o, false)
                            || set_contains(&hierarchy_types, o, false)
                    });
                    let builder = sym.name == symbol
                        && sym
                            .owner_type
                            .as_ref()
                            .is_some_and(|o| builders.contains(o));
                    if builder {
                        exact_types.extend(builders.iter().cloned());
                    }
                    if (owned && accessors.contains(&sym.name)) || builder {
                        defs.push(MatchedDef {
                            path: path.clone(),
                            sym_idx: idx,
                            def: sym.clone(),
                        });
                    }
                }
            }
        }
        let twins = owner_type.and_then(|o| self.twins(raw_query, o, symbol));
        if let Some(tw) = &twins {
            let meant = |d: &MatchedDef| {
                d.def.owner_type.as_deref() != Some(tw.owner.as_str())
                    || self
                        .owner_home(&d.path, &tw.owner, Some(&d.def.span))
                        .is_none_or(|p| p == tw.meant)
            };
            defs.retain(meant);
            field_defs.retain(meant);
        }
        let (mut calls, mut filtered_out, mut unresolved_out) = self.match_symbol_calls(
            &candidates,
            symbol,
            owner_type,
            arg_types,
            &defs,
            &exact_types,
            &hierarchy_types,
            &accessors,
            twins.as_ref(),
        );

        // `getByTestId('login')`, `cy.get('[data-cy=login]')` use a `data-testid="login"` hook.
        let hook_def = defs.iter().any(|d| {
            ["data-test", "data-cy", "data-qa"]
                .iter()
                .any(|h| d.def.signature.contains(h))
        });
        if owner_type.is_none() && (selector_hint || hook_def) {
            self.collect_string_selector_matches(
                &candidates,
                symbol,
                &defs,
                !selector_hint,
                &mut calls,
            );
        }

        self.match_method_refs(
            &candidates,
            symbol,
            owner_type,
            &defs,
            &exact_types,
            &hierarchy_types,
            &mut calls,
        );
        // A member no def declares any more (a field a diff removed): its accesses on the owner.
        let gone_member = defs.is_empty() && owner_type.is_some() && !exact_types.is_empty();
        if field_query || gone_member {
            self.match_field_accesses(
                &candidates,
                symbol,
                &field_defs,
                &exact_types,
                &hierarchy_types,
                &mut calls,
            );
        }
        // A module-level constant or variable (`RATE`, `conf.MAX_RETRY`): only then, so function,
        // type and member queries pay nothing.
        let mut unsearched_lang = None;
        if field_query && owner_type.is_none() {
            let (unexplained, lang) =
                self.match_module_name_uses(&candidates, symbol, &field_defs, &mut calls);
            filtered_out += unexplained;
            unresolved_out += unexplained;
            unsearched_lang = lang;
        }

        calls.sort_by(|a, b| {
            a.confidence
                .cmp(&b.confidence)
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.line.cmp(&b.line))
        });

        let (callees, callee_defs, domain_callees) = self.collect_outgoing_callees(&defs);
        let suggestions = if defs.is_empty() && calls.is_empty() && filtered_out == 0 {
            self.suggest_similar_names(symbol)
        } else {
            Vec::new()
        };

        let mut res = self
            .build_result(
                raw_query,
                symbol,
                &defs,
                &[],
                &calls,
                filtered_out,
                &callees,
                &suggestions,
                max_results,
                include_source,
                ResultKind::Calls,
            )
            .with_callee_defs(callee_defs, domain_callees);
        res.unresolved_out = unresolved_out;
        res.uses_note = unsearched_lang.map(|l| {
            format!(
                "uses of module-level names are not resolved for {}; search `\"{symbol}\"` for the exact text",
                l.as_str()
            )
        })
        .or(res.uses_note.take());
        Ok(res)
    }

    /// Qualified queries mostly resolve from the files that mention the owner or member;
    /// a helper's type in another file (`repo.find(1).save()` with `Repo` elsewhere) is
    /// found by file name (`files_named`), as a content walk would double the query time.
    fn owner_candidates(&mut self, owner: &str, symbol: &str) -> Result<OwnerScope, String> {
        self.extra_walks_remaining = 0;
        let exts = all_extensions();
        // `PostBuilder.title`: a Lombok builder is named nowhere; the files naming `Post` declare
        // and call it.
        let owner_pat = match owner
            .strip_suffix("BuilderImpl")
            .or_else(|| owner.strip_suffix("Builder"))
        {
            Some(base) if starts_uppercase(base) => {
                format!("{}|{}", word_pattern(owner), word_pattern(base))
            }
            _ => word_pattern(owner),
        };
        let sym_pat = ident_boundary_pattern(symbol);
        let combined_pat = format!("{owner_pat}|{sym_pat}");

        let scan = scan_owner_and_symbol(
            &self.root,
            &owner_pat,
            &sym_pat,
            &combined_pat,
            &exts,
            MAX_OWNER_FILES,
            MAX_SYMBOL_ONLY_FILES,
        )?;
        self.note_truncated(scan.truncated_files);
        self.index_source_files(scan.source_files);

        let mut owner_parse_list = scan.owner_and_symbol.clone();
        let prod_owner_only: Vec<&PathBuf> = scan
            .owner_only
            .iter()
            .filter(|p| !is_non_prod_path(Path::new(&self.rel_path(p))))
            .collect();
        if !prod_owner_only.is_empty() {
            for p in prod_owner_only.into_iter().take(MAX_OWNER_ONLY_PARSE) {
                owner_parse_list.push(p.clone());
            }
        } else {
            for p in scan.owner_only.iter().take(MAX_OWNER_ONLY_TEST_PARSE) {
                owner_parse_list.push(p.clone());
            }
        }
        self.load_files_parallel(&owner_parse_list);

        let (exact, supers, subs, extra_tokens) =
            collect_owner_context(&owner_parse_list, &self.files, owner, symbol);
        let mut hierarchy: HashSet<String> = supers.union(&subs).cloned().collect();

        // Ancestors matter mostly when the owner inherits `symbol`: ancestors that declare it
        // contain `symbol` and are reached through `symbol_only` without a walk.
        // shortcut: when the owner overrides `symbol`, an ancestor reachable only through an
        // intermediate type lacking `symbol` is missed; walk upward too if recall matters
        // more than one extra full-tree walk per query.
        let owner_defines_symbol = owner_parse_list.iter().any(|p| {
            self.files.get(p).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                f.symbols.iter().any(|s| {
                    eq_name(&s.name, symbol, ci)
                        && s.owner_type
                            .as_deref()
                            .is_some_and(|o| eq_name(o, owner, ci))
                })
            })
        });

        // Transitive closure (up to 4 rounds), walking ancestors upward and descendants
        // downward separately so siblings never leak into the hierarchy.
        let mut seen_types: HashSet<String> = exact.union(&hierarchy).cloned().collect();
        let mut up: Vec<String> = supers.into_iter().collect();
        let mut down: Vec<String> = subs.into_iter().collect();
        up.sort();
        down.sort();
        let usable = |ts: &[String]| -> Vec<String> {
            ts.iter()
                .filter(|t| t.len() >= 3 && !IGNORED_UNIVERSAL_TYPES.contains(&t.as_str()))
                .cloned()
                .collect()
        };
        let alt_pat = |ts: &[String]| {
            let alts: Vec<String> = ts.iter().map(|t| word_pattern(t)).collect();
            alts.join("|")
        };

        let mut symbol_candidates = scan.owner_and_symbol;
        // Generated members (Lombok `getName()`) are not in the file text, so the owner's own
        // file qualifies through its parsed symbols.
        for p in &owner_parse_list {
            let generated = self.files.get(p).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                f.symbols.iter().any(|s| {
                    eq_name(&s.name, symbol, ci)
                        && s.owner_type
                            .as_deref()
                            .is_some_and(|o| eq_name(o, owner, ci))
                })
            });
            if generated && !symbol_candidates.contains(p) {
                symbol_candidates.push(p.clone());
            }
        }
        for round in 0..4 {
            let up_tokens = usable(&up);
            let down_tokens = usable(&down);
            if up_tokens.is_empty() && down_tokens.is_empty() {
                break;
            }
            let mut all_tokens = up_tokens.clone();
            all_tokens.extend(down_tokens.iter().cloned());
            if !scan.symbol_only.is_empty()
                && let Ok(phase2) =
                    filter_paths_matching(&scan.symbol_only, &alt_pat(&all_tokens), MAX_SCAN_FILES)
            {
                self.load_files_parallel(&phase2);
                symbol_candidates.extend(phase2);
            }
            // A full walk only finds types whose files lack `symbol`: intermediate
            // descendants of extendable types, or ancestors of an owner inheriting `symbol`.
            let mut walk_tokens: Vec<String> = if owner_defines_symbol {
                Vec::new()
            } else {
                up_tokens.clone()
            };
            walk_tokens.extend(
                down_tokens
                    .iter()
                    .filter(|t| !self.is_leaf_type(t))
                    .cloned(),
            );
            if round < 2
                && !walk_tokens.is_empty()
                && walk_tokens.len() <= 25
                && let Ok(extra_scan) =
                    find_candidate_files(&self.root, &alt_pat(&walk_tokens), &exts, 200)
            {
                self.note_truncated(
                    extra_scan
                        .total_matched
                        .saturating_sub(extra_scan.files.len()),
                );
                self.load_files_parallel(&extra_scan.files);
            }

            // Every loaded file is inspected: declarations already in memory cost no I/O.
            let mut next_up: Vec<String> = Vec::new();
            let mut next_down: Vec<String> = Vec::new();
            for facts in self.files.values() {
                let ci = facts.lang.is_case_insensitive();
                for td in &facts.types {
                    if IGNORED_UNIVERSAL_TYPES.contains(&td.name.as_str()) {
                        continue;
                    }
                    if td
                        .supertypes
                        .iter()
                        .any(|s| down_tokens.iter().any(|ft| eq_name(s, ft, ci)))
                        && !set_contains(&seen_types, &td.name, ci)
                    {
                        next_down.push(td.name.clone());
                    }
                    if up_tokens.iter().any(|ft| eq_name(&td.name, ft, ci)) {
                        for sup in &td.supertypes {
                            if !IGNORED_UNIVERSAL_TYPES.contains(&sup.as_str())
                                && !set_contains(&seen_types, sup, ci)
                            {
                                next_up.push(sup.clone());
                            }
                        }
                    }
                }
            }
            for next in [&mut next_up, &mut next_down] {
                next.sort();
                next.dedup();
                for t in next.iter() {
                    hierarchy.insert(t.clone());
                    seen_types.insert(t.clone());
                }
            }
            up = next_up;
            down = next_down;
        }

        // C# extension methods (`app.MapDefaultEndpoints()`) are called without naming their
        // static class, so every file naming the method is a candidate.
        let extension_def = owner_parse_list.iter().any(|p| {
            self.files.get(p).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                matches!(f.lang, LangId::CSharp | LangId::VisualBasic)
                    && f.symbols.iter().any(|s| {
                        eq_name(&s.name, symbol, ci)
                            && s.trait_name
                                .as_deref()
                                .is_some_and(|t| eq_name(t, owner, ci))
                    })
            })
        });
        if extension_def {
            let dotnet: Vec<PathBuf> = scan
                .symbol_only
                .iter()
                .filter(|p| {
                    for_path(p)
                        .is_some_and(|l| matches!(l.id(), LangId::CSharp | LangId::VisualBasic))
                })
                .cloned()
                .collect();
            self.load_files_parallel(&dotnet);
            symbol_candidates.extend(dotnet);
        } else if !extra_tokens.is_empty() && !scan.symbol_only.is_empty() {
            let alts: Vec<String> = extra_tokens.iter().map(|t| word_pattern(t)).collect();
            let extra_pat = alts.join("|");
            if let Ok(phase2) = filter_paths_matching(&scan.symbol_only, &extra_pat, MAX_SCAN_FILES)
            {
                self.load_files_parallel(&phase2);
                symbol_candidates.extend(phase2);
            }
        }
        // Link companion Angular `.html` templates matching loaded `.ts` component files.
        if !scan.symbol_only.is_empty() {
            let sym_only_set: HashSet<&PathBuf> = scan.symbol_only.iter().collect();
            let mut companion_htmls: Vec<PathBuf> = Vec::new();
            for p in &owner_parse_list {
                if p.extension()
                    .and_then(|e| e.to_str())
                    .is_some_and(|e| e.eq_ignore_ascii_case("ts"))
                {
                    let html_p = p.with_extension("html");
                    if sym_only_set.contains(&html_p) && !companion_htmls.contains(&html_p) {
                        companion_htmls.push(html_p);
                    }
                }
            }
            // `UserCard.title`: `UserCard.vue` declares its props without naming itself.
            companion_htmls.extend(self.files_named(owner).into_iter().filter(|p| {
                sym_only_set.contains(p)
                    && p.extension()
                        .is_some_and(|e| e.eq_ignore_ascii_case("vue") || e == "svelte")
            }));
            if !companion_htmls.is_empty() {
                self.load_files_parallel(&companion_htmls);
                symbol_candidates.extend(companion_htmls);
            }
        }
        // `utils.parse` with `import * as utils from './utils'`: `utils.ts` names `parse`
        // but not `utils`.
        let modules: HashSet<String> = symbol_candidates
            .iter()
            .filter_map(|p| self.files.get(p))
            .flat_map(|f| f.imports.iter())
            .filter(|i| is_module_import(i, owner))
            .map(module_dir_name)
            .collect();
        let module_files: Vec<PathBuf> = scan
            .symbol_only
            .iter()
            .filter(|p| modules.iter().any(|m| in_module(p, m)))
            .cloned()
            .collect();
        self.load_files_parallel(&module_files);
        symbol_candidates.extend(module_files);
        // A file can call `owner.symbol` without ever naming `owner`: the type comes from a
        // return value (`users.find(id).getName()`). For a symbol this rare, parse them all.
        if scan.symbol_only.len() <= MAX_SYMBOL_ONLY_PARSE {
            self.load_files_parallel(&scan.symbol_only);
            symbol_candidates.extend(scan.symbol_only.iter().cloned());
        }
        symbol_candidates.sort();
        symbol_candidates.dedup();
        Ok((symbol_candidates, exact, hierarchy))
    }

    /// Files that may define or call a bare `symbol`; `resolve_args` allows one helper lookup.
    fn symbol_candidates(
        &mut self,
        symbol: &str,
        resolve_args: bool,
    ) -> Result<Vec<PathBuf>, String> {
        // Only allow 1 helper lookup when overload argument types need resolving.
        self.extra_walks_remaining = usize::from(resolve_args);
        let scan = self.search_ident(symbol, MAX_SCAN_FILES)?;
        self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
        let mut candidates = scan.files;
        self.load_files_parallel(&candidates);
        // `import UserCard from './UserCard.vue'`: a single-file component is named only by
        // its file, which need not mention `UserCard` or `<user-card>`.
        let pascal = pascal_case(symbol);
        let sfc: Vec<PathBuf> = candidates
            .iter()
            .filter_map(|p| Some((p.parent()?, self.files.get(p)?)))
            .flat_map(|(dir, f)| f.imports.iter().map(move |i| (dir, i)))
            .filter(|(_, i)| i.local_name == pascal)
            .filter_map(|(dir, i)| {
                let m = i.module_path.trim_matches(['"', '\'', '`']);
                let rel = m.strip_suffix(".vue").or(m.strip_suffix(".svelte"))?;
                rel.starts_with('.').then(|| {
                    let mut target = dir.to_path_buf();
                    for seg in m.split('/') {
                        match seg {
                            "." | "" => {}
                            ".." => {
                                target.pop();
                            }
                            s => target.push(s),
                        }
                    }
                    target
                })
            })
            .filter(|p| crate::vfs::is_file(p) && !candidates.contains(p))
            .collect();
        self.load_files_parallel(&sfc);
        candidates.extend(sfc);
        Ok(candidates)
    }

    /// Calls of `symbol` (or its Java accessors) in `candidates` that bind to `defs`, and how
    /// many same-named calls were dropped as binding elsewhere.
    #[allow(clippy::too_many_arguments)]
    fn match_symbol_calls(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
        owner_type: Option<&str>,
        arg_types: Option<&[String]>,
        defs: &[MatchedDef],
        exact_types: &HashSet<String>,
        hierarchy_types: &HashSet<String>,
        accessors: &[String],
        twins: Option<&Twins>,
    ) -> (Vec<MatchedCall>, usize, usize) {
        let wanted = |name: &str, ci: bool| {
            eq_name(name, symbol, ci) || accessors.iter().any(|a| eq_name(name, a, ci))
        };

        let mut calls: Vec<MatchedCall> = Vec::new();
        let mut filtered_out = 0usize;
        let mut unresolved_out = 0usize;
        // `.json()` could belong to any type with a static `json`: implicit members only count
        // when no loaded type outside the owner's hierarchy also defines the name.
        let implicit_ok = owner_type.is_some()
            && !self.files.values().any(|f| {
                let ci = f.lang.is_case_insensitive();
                f.symbols.iter().any(|s| {
                    eq_name(&s.name, symbol, ci)
                        && s.owner_type.as_deref().is_some_and(|o| {
                            !set_contains(exact_types, o, ci)
                                && !set_contains(hierarchy_types, o, ci)
                        })
                })
            });
        // C# extension methods queried through their static class (`ServiceRegistrar.Fill`) are
        // called on the extended type (`interfaces.Fill(t)`), which the def records as its owner.
        let ext_types: Vec<&str> = defs
            .iter()
            .filter(|d| {
                self.files.get(&d.path).is_some_and(|f| {
                    matches!(f.lang, LangId::CSharp | LangId::VisualBasic)
                        && owner_type
                            .zip(d.def.trait_name.as_deref())
                            .is_some_and(|(o, t)| eq_name(t, o, f.lang.is_case_insensitive()))
                })
            })
            .filter_map(|d| d.def.owner_type.as_deref())
            .collect();
        // A free function named with its file (`src/main.rs print_help`, impact's lookups).
        let home = self.prefer_path.clone().filter(|p| {
            owner_type.is_none()
                && defs
                    .iter()
                    .any(|d| d.path == *p && d.def.owner_type.is_none())
        });
        // Files whose receiver-less calls of the name mean their own function, not `home`'s.
        // Imports map through the file index, filled from the candidates for this check only
        // when the query left it empty (receiver resolution reads it too).
        let mut elsewhere: HashSet<PathBuf> = HashSet::new();
        if let Some(h) = &home {
            let temp_index = self.files_by_name.is_empty();
            if temp_index {
                self.index_source_files(candidates.to_vec());
            }
            elsewhere.extend(
                candidates
                    .iter()
                    .filter(|p| {
                        *p != h
                            && self
                                .files
                                .get(*p)
                                .is_some_and(|f| self.calls_own_free_function(f, symbol, h))
                    })
                    .cloned(),
            );
            if temp_index {
                self.files_by_name.clear();
                self.files_by_dir.clear();
            }
        }

        for path in candidates {
            let has_match = self.files.get(path).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                f.calls.iter().any(|c| wanted(&c.callee_name, ci))
            });
            if !has_match {
                continue;
            }
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            // Only C#/VB calls can reach an extension method.
            let ext_types: &[&str] = if matches!(facts.lang, LangId::CSharp | LangId::VisualBasic) {
                &ext_types
            } else {
                &[]
            };
            for call in &facts.calls {
                if !wanted(&call.callee_name, ci) {
                    continue;
                }
                let mut overload_miss = false;
                // C# overloads: a call no queried method can take binds to another overload
                // (`writer.WriteLineAsync()` on a `TextWriter` subclass overriding only the
                // one-argument form), whatever its receiver. Overrides share the owner's
                // signature, so the owner's own defs decide; subclass overloads are other methods.
                if facts.lang == LangId::CSharp
                    && let Some(owner) = owner_type
                    && !defs.is_empty()
                    && defs.iter().all(|d| d.def.kind == SymbolKind::Method)
                {
                    let owned = |d: &&MatchedDef| {
                        [&d.def.owner_type, &d.def.trait_name]
                            .iter()
                            .any(|o| o.as_deref().is_some_and(|o| eq_name(o, owner, ci)))
                    };
                    let own: Vec<&MatchedDef> = if defs.iter().any(|d| owned(&d)) {
                        defs.iter().filter(owned).collect()
                    } else {
                        defs.iter().collect()
                    };
                    // Only primitive parameters are judged: skip resolving arguments otherwise.
                    let judged = own
                        .iter()
                        .any(|d| d.def.params.iter().any(|p| cs_primitive_param(p).is_some()));
                    let arg_types: Vec<Option<String>> = call
                        .args
                        .iter()
                        .map(|a| judged.then(|| self.resolve_arg_type(path, &facts, call, a))?)
                        .collect();
                    if !own
                        .iter()
                        .any(|d| Self::cs_def_accepts(call, &d.def, &arg_types))
                    {
                        if self.overload_misses.is_none() {
                            filtered_out += 1;
                            continue;
                        }
                        // Judged like a call to keep, and counted out once, wherever it ends.
                        overload_miss = true;
                    }
                }
                let mut confidence = Confidence::Exact;

                // The contextual type of `.name()` is unknown: keep it only if the owner defines it.
                let reason = if owner_type.is_some()
                    && matches!(call.receiver, Some(ReceiverExpr::Implicit))
                {
                    if defs.is_empty() || !implicit_ok {
                        filtered_out += 1;
                        continue;
                    }
                    confidence = Confidence::Probable;
                    "implicit member".to_string()
                } else if !ext_types.is_empty()
                    && let Some(recv) = &call.receiver
                    && self
                        .resolve_receiver_type(path, &facts, call, recv, 0)
                        .is_none()
                {
                    confidence = Confidence::Unresolved;
                    "unresolved receiver (extension)".to_string()
                // `new Storage(1)`, C# `: base(1)`: constructions call the queried constructor.
                } else if call.receiver.is_none()
                    && owner_type.is_some_and(|o| eq_name(o, &call.callee_name, ci))
                    && defs.iter().any(|d| d.def.kind == SymbolKind::Constructor)
                {
                    "new".to_string()
                // Go and Rust: a receiver of unknown type may be the owner's when no other repo
                // type defines the name; listed weakly, the reader decides.
                } else if implicit_ok
                    && matches!(facts.lang, LangId::Go | LangId::Rust)
                    && let Some(recv) = &call.receiver
                    && self
                        .resolve_receiver_type(path, &facts, call, recv, 0)
                        .is_none()
                {
                    confidence = Confidence::Unresolved;
                    UNKNOWN_RECEIVER.to_string()
                } else if owner_type.is_some() {
                    let Some(recv) = &call.receiver else {
                        filtered_out += 1;
                        continue;
                    };
                    // `carts.Clear()` on a `List<Cart>` is the list's own member, not `Cart.Clear`.
                    if COLLECTION_OWN_METHODS.contains(&call.callee_name.as_str())
                        && self
                            .receiver_declared_type(
                                &facts,
                                call.enclosing_symbol,
                                call.enclosing_type.as_deref(),
                                call.byte_offset,
                                recv,
                            )
                            .is_some_and(|raw| {
                                is_plain_collection(&raw)
                                    // A repo type named like the collection owns its members.
                                    && !owner_type
                                        .is_some_and(|o| eq_name(o, &TypeRef::from_raw(&raw).base, ci))
                            })
                    {
                        filtered_out += 1;
                        continue;
                    }
                    let blind_hits = self.blind_hits;
                    let Some((resolved_ty, how)) =
                        self.resolve_receiver_type(path, &facts, call, recv, 0)
                    else {
                        filtered_out += 1;
                        unresolved_out += usize::from(!overload_miss);
                        continue;
                    };
                    // The type came from every loaded `send()` agreeing on its return type; the
                    // receiver's own (`HttpClient.send`) may be another, unloaded one.
                    if self.blind_hits > blind_hits {
                        confidence = Confidence::Probable;
                    }
                    let resolved_base = normalize_type_name(&resolved_ty);
                    let pin = pin_of(&resolved_ty);
                    // A library's type named like the repo's, pinned where it was written.
                    if pin == Some(LIBRARY) {
                        filtered_out += 1;
                        continue;
                    }
                    // `progress.Model` only matches a `Model` declared in `progress/`, or one
                    // there that inherits the member (`page.Page` embedding `resource.Titled`).
                    // A twin among the queried owner's supertypes is told apart by the hierarchy
                    // walk (`Raw` includes the `Helpers` nested beside it), not by its home.
                    let twin_super = set_contains(hierarchy_types, &resolved_base, ci)
                        && self.twin_homes(&resolved_base, Some(&facts)).is_some();
                    if let Some(pkg) = pin.filter(|p| !is_marker(p) && !twin_super)
                        && !defs.iter().any(|d| {
                            d.def
                                .owner_type
                                .as_deref()
                                .is_some_and(|o| eq_name(o, &resolved_base, ci))
                                && self.in_home(&d.path, &resolved_base, Some(&d.def.span), pkg)
                        })
                        && !self.files.values().any(|f| {
                            f.types.iter().any(|t| {
                                eq_name(&t.name, &resolved_base, ci)
                                    && self.in_home(&f.path, &t.name, Some(&t.span), pkg)
                                    && t.supertypes.iter().any(|sup| {
                                        let base = normalize_type_name(sup);
                                        let last = base.rsplit('.').next().unwrap_or(&base);
                                        // Go: a bare embedded `Reader` is its own package's, not
                                        // the queried one's twin in another directory.
                                        let own = f.lang != LangId::Go
                                            || base.contains('.')
                                            || (defs.iter())
                                                .any(|d| d.path.parent() == f.path.parent());
                                        set_contains(hierarchy_types, last, ci)
                                            || own && set_contains(exact_types, last, ci)
                                    })
                            })
                        })
                    {
                        filtered_out += 1;
                        continue;
                    }
                    if self.hidden_nested_owner(path, &facts, defs, &resolved_base) {
                        filtered_out += 1;
                        continue;
                    }
                    // Another package's same-named type is not the queried one; an undecided
                    // one may be either.
                    if let Some(tw) = twins.filter(|tw| eq_name(&tw.owner, &resolved_base, ci)) {
                        // A type that reached the call unpinned is named by the calling file.
                        let meant = match pin {
                            Some(UNDECIDED) => None,
                            Some(p) => Some(p.to_string()),
                            None => self.decide_home(
                                &facts,
                                None,
                                &tw.owner,
                                &tw.owner,
                                &tw.all,
                                Some(call.byte_offset),
                            ),
                        };
                        match meant {
                            Some(p) if p != tw.meant => {
                                filtered_out += 1;
                                continue;
                            }
                            Some(_) => {}
                            None => confidence = Confidence::Probable,
                        }
                    } else if pin == Some(UNDECIDED) {
                        confidence = Confidence::Probable;
                    }
                    // `import { Logger } from '@nestjs/common'`: a library's same-named type.
                    // A pinned twin was decided where its name was written.
                    if pin.is_none_or(|p| p == UNDECIDED)
                        && (set_contains(exact_types, &resolved_base, ci)
                            || set_contains(hierarchy_types, &resolved_base, ci))
                    {
                        match self.names_repo_type(path, &facts, &resolved_base) {
                            Some(false) => {
                                filtered_out += 1;
                                continue;
                            }
                            None => confidence = Confidence::Probable,
                            Some(true) => {}
                        }
                    }
                    if set_contains(exact_types, &resolved_base, ci) {
                        let shown = if pin.is_some_and(|p| !is_marker(p)) {
                            &resolved_ty
                        } else {
                            &resolved_base
                        };
                        format!("{shown} ({how})")
                    } else if set_contains(hierarchy_types, &resolved_base, ci) {
                        // `super.m()` in the queried type calls its base's `m`, not its own.
                        if how == "super"
                            && owner_type.is_some_and(|o| self.is_subtype_of(o, &resolved_base))
                        {
                            filtered_out += 1;
                            continue;
                        }
                        // A receiver typed as an external base (`TextWriter`) can dispatch to any
                        // override; attributing it to this derived override is speculative and
                        // shows up as hierarchy FP noise. Keep only repo-known hierarchy receivers.
                        let repo_type = self
                            .files
                            .values()
                            .any(|f| f.types.iter().any(|t| eq_name(&t.name, &resolved_base, ci)));
                        if !repo_type {
                            filtered_out += 1;
                            continue;
                        }
                        // `Request.forwarded_priority` calls a class method; a module included
                        // in `Request` adds only instance methods.
                        // shortcut: `extend Mod` (class-level) is recorded like `include`, so its
                        // `Klass.mod_method` calls drop too; mark extend edges if that matters.
                        let module_owner = || {
                            self.files.values().flat_map(|f| &f.types).any(|t| {
                                owner_type == Some(t.name.as_str()) && t.kind == TypeKind::Trait
                            })
                        };
                        if (facts.lang == LangId::Ruby && how == "static" && module_owner())
                            || shadowed_supertype(
                                &self.files,
                                path,
                                &Span {
                                    start_line: call.line,
                                    end_line: call.line,
                                    start_byte: call.byte_offset,
                                    end_byte: call.byte_offset,
                                },
                                &resolved_base,
                                exact_types,
                                hierarchy_types,
                                ci,
                            )
                        {
                            filtered_out += 1;
                            continue;
                        }
                        // A same-named supertype from elsewhere (`jakarta.validation.Validator`
                        // vs Spring's, Go's `io.Reader` vs the repo's): without default
                        // arguments, a call no listed def can take is not a call of the queried
                        // method where overloads exist. Go and Rust have none: it may be the
                        // method's own call, broken by a changed signature, so it stays, weakly.
                        let misfit = matches!(facts.lang, LangId::Java | LangId::Go | LangId::Rust)
                            && !accessors.contains(&call.callee_name)
                            && !defs.iter().any(|d| arity_fits(&d.def, call.args.len()));
                        if misfit && facts.lang == LangId::Java {
                            filtered_out += 1;
                            continue;
                        }
                        confidence = match misfit {
                            true => Confidence::Probable,
                            false => Confidence::Hierarchy,
                        };
                        format!("{resolved_base} via hierarchy ({how})")
                    } else if ext_types.iter().any(|e| eq_name(e, &resolved_base, ci))
                        // `this object o` / `this T x` extend every type that has no own method
                        // of the name (instance methods win).
                        || (ext_types.iter().any(|e| extends_any(e))
                            && !self.declares_method(&facts, &resolved_base, &call.callee_name))
                    {
                        format!("extension on {resolved_base} ({how})")
                    // An external receiver (`List`, `Type`) may implement the extended type; a
                    // repo type must name it as a direct supertype.
                    // shortcut: indirect subtypes and generic `this T` on repo types are missed;
                    // walk the hierarchy of the extended type if recall matters.
                    } else if !ext_types.is_empty()
                        && self
                            .files
                            .values()
                            .flat_map(|f| &f.types)
                            .find(|t| eq_name(&t.name, &resolved_base, ci))
                            .is_none_or(|t| {
                                t.supertypes.iter().any(|s| {
                                    let s = normalize_type_name(s);
                                    ext_types.iter().any(|e| eq_name(e, &s, ci))
                                })
                            })
                    {
                        confidence = Confidence::Probable;
                        format!("extension? {resolved_base} ({how})")
                    } else {
                        filtered_out += 1;
                        continue;
                    }
                } else {
                    match &call.receiver {
                        // A free function named with its file is reached through a receiver
                        // only when that names its module (`util.save`, Go `st.Open`), not on
                        // a value (`this.users.save(u)`). Python `pkg.util.save`: its last part.
                        Some(recv)
                            if home.as_deref().is_some_and(|h| {
                                let name = match recv {
                                    ReceiverExpr::Ident(n) => Some(n),
                                    ReceiverExpr::FieldChain(c)
                                        if c.first().is_some_and(|f| f != "this") =>
                                    {
                                        c.last()
                                    }
                                    _ => None,
                                };
                                !name.is_some_and(|n| {
                                    in_module(h, n)
                                        || facts.imports.iter().any(|i| {
                                            i.local_name == *n
                                                && (i.original_name == "*"
                                                    || in_module(h, &module_dir_name(i)))
                                        })
                                })
                            }) =>
                        {
                            filtered_out += 1;
                            continue;
                        }
                        Some(recv) => {
                            if let Some((ty, how)) =
                                self.resolve_receiver_type(path, &facts, call, recv, 0)
                            {
                                // A bare name lists every same-named call, but a built-in type
                                // (`string.match`, `JSON.stringify`, `Map.set`) the repo does not
                                // define itself cannot be calling a repo definition.
                                let base = normalize_type_name(&ty);
                                if !defs.is_empty()
                                    && BUILTIN_RECEIVER_TYPES.contains(&base.as_str())
                                    && !defs.iter().any(|d| {
                                        d.def
                                            .owner_type
                                            .as_deref()
                                            .is_some_and(|o| eq_name(o, &base, ci))
                                    })
                                    && !facts.types.iter().any(|t| eq_name(&t.name, &base, ci))
                                    && !self.files.values().any(|f| {
                                        f.types.iter().any(|t| eq_name(&t.name, &base, ci))
                                    })
                                {
                                    filtered_out += 1;
                                    continue;
                                }
                                format!("{ty} ({how})")
                            } else if matches!(recv, ReceiverExpr::Constructed(t) if t.starts_with('<'))
                            {
                                // A binding on a component the repo does not define: a kebab
                                // `(gov-click)` is a DOM event, any other name an outside prop.
                                if !call.callee_name.contains('-') {
                                    filtered_out += 1;
                                    continue;
                                }
                                "direct call".to_string()
                            } else {
                                confidence = Confidence::Unresolved;
                                "unresolved receiver".to_string()
                            }
                        }
                        // `new Site()`, Go `&Site{}`: a construction of a same-named type.
                        None if self.sources.get(path).is_some_and(|src| {
                            let at = src.get(call.byte_offset..).unwrap_or("");
                            at.strip_prefix("new")
                                .is_some_and(|r| r.starts_with(char::is_whitespace))
                                || matches!(facts.lang, LangId::Go | LangId::Rust)
                                    && at
                                        .strip_prefix(call.callee_name.as_str())
                                        .is_some_and(|r| r.trim_start().starts_with('{'))
                        }) =>
                        {
                            "new".to_string()
                        }
                        None if elsewhere.contains(path) => {
                            filtered_out += 1;
                            continue;
                        }
                        None => "direct call".to_string(),
                    }
                };

                if let Some(expected_args) = arg_types {
                    let variadic = defs
                        .iter()
                        .any(|d| d.def.params.last().is_some_and(|p| p.is_variadic));
                    match self.match_call_args(path, &facts, call, expected_args, variadic) {
                        Some(arg_conf) => {
                            if arg_conf > confidence {
                                confidence = arg_conf;
                            }
                        }
                        None => {
                            filtered_out += 1;
                            continue;
                        }
                    }
                }

                let enclosing = enclosing_label(&facts, call);

                let matched = MatchedCall {
                    path: path.clone(),
                    line: call.line,
                    enclosing,
                    confidence,
                    reason,
                    snippet: self.call_snippet(path, call.byte_offset, call.line),
                    sort_rank: 0,
                    arity: (!call.args.iter().any(|a| matches!(a, ArgExpr::Named { .. })))
                        .then_some(call.args.len()),
                };
                match (&mut self.overload_misses, overload_miss) {
                    (Some(misses), true) => {
                        filtered_out += 1;
                        misses.push(matched);
                    }
                    _ => calls.push(matched),
                }
            }
        }
        (calls, filtered_out, unresolved_out)
    }

    /// Methods used as values (`r.Get(path, h.List)`, `this::save`): listed only where the
    /// receiver resolves to a type that defines the method (or, without a receiver, where a
    /// free function of that name exists), so `foo(x.length)` never shows up as `length`.
    #[allow(clippy::too_many_arguments)]
    fn match_method_refs(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
        owner_type: Option<&str>,
        defs: &[MatchedDef],
        exact_types: &HashSet<String>,
        hierarchy_types: &HashSet<String>,
        calls: &mut Vec<MatchedCall>,
    ) {
        let is_fn = |d: &&MatchedDef| d.def.kind != SymbolKind::Variable;
        // Pascal reads fields/properties exactly like it calls parameterless routines.
        let pascal_member = self.files.values().any(|f| {
            f.lang == LangId::Pascal
                && f.types
                    .iter()
                    .any(|t| t.fields.iter().any(|m| eq_name(&m.name, symbol, true)))
        });
        for path in candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            if !facts
                .method_refs
                .iter()
                .any(|r| eq_name(&r.callee_name, symbol, ci))
            {
                continue;
            }
            let facts = facts.clone();
            for r in &facts.method_refs {
                if !eq_name(&r.callee_name, symbol, ci)
                    || calls.iter().any(|c| c.path == *path && c.line == r.line)
                {
                    continue;
                }
                // `f(newElement)` where `newElement` is a local or parameter, not the function.
                let src = self.sources.get(path).map_or("", String::as_str);
                let shadowed = r
                    .enclosing_symbol
                    .and_then(|i| facts.symbols.get(i))
                    .is_some_and(|sym| {
                        find_visible_local(&sym.locals, symbol, r.byte_offset, ci).is_some()
                            || destructures(src, sym.span.start_byte, r.byte_offset, symbol)
                            // Destructured `({ newElement, scene }) =>` params too.
                            || sym.params.iter().any(|p| {
                                p.name
                                    .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
                                    .any(|t| eq_name(t, symbol, ci))
                            })
                    });
                let matched = match &r.receiver {
                    None => (owner_type.is_none()
                        && !shadowed
                        && defs
                            .iter()
                            .filter(is_fn)
                            .any(|d| d.def.owner_type.is_none()))
                    .then(|| (Confidence::Exact, "function ref".to_string())),
                    Some(recv) => self
                        .resolve_receiver_type(path, &facts, r, recv, 0)
                        .and_then(|(ty, how)| {
                            let base = normalize_type_name(&ty);
                            let pin = pin_of(&ty);
                            // A library's same-named type: none of the repo's methods.
                            if pin == Some(LIBRARY) {
                                return None;
                            }
                            let home = pin.filter(|p| !is_marker(p));
                            let defined_in = |d: &MatchedDef| {
                                d.def
                                    .owner_type
                                    .as_deref()
                                    .is_some_and(|o| eq_name(o, &base, ci))
                                    && home.is_none_or(|p| {
                                        self.in_home(&d.path, &base, Some(&d.def.span), p)
                                    })
                            };
                            // `handlers.List`: a package function (lowercase import, not a class).
                            let module = facts
                                .imports
                                .iter()
                                .find(|i| {
                                    i.local_name == base
                                        && base.starts_with(|c: char| c.is_lowercase())
                                })
                                .map(module_dir_name);
                            if let Some(m) = module {
                                defs.iter()
                                    .filter(is_fn)
                                    .any(|d| d.def.owner_type.is_none() && in_module(&d.path, &m))
                                    .then(|| (Confidence::Exact, format!("function ref: {base}")))
                            } else if !defs.iter().filter(is_fn).any(defined_in) {
                                None
                            } else if pin == Some(UNDECIDED) {
                                Some((Confidence::Probable, format!("method ref: {base} ({how})")))
                            } else if owner_type.is_none() || set_contains(exact_types, &base, ci) {
                                Some((Confidence::Exact, format!("method ref: {ty} ({how})")))
                            } else if set_contains(hierarchy_types, &base, ci) {
                                Some((
                                    Confidence::Hierarchy,
                                    format!("method ref: {ty} via hierarchy ({how})"),
                                ))
                            } else {
                                None
                            }
                        }),
                };
                // Pascal `A := X.Foo` calls a known routine even when `X`'s type has no def
                // (RTL `TQueue<T>`), so a bare-name query lists it like a `()` call.
                let matched = match matched {
                    None if facts.lang == LangId::Pascal
                        && owner_type.is_none()
                        && !shadowed
                        && !pascal_member
                        && defs.iter().any(|d| is_fn(&d))
                        // A receiver typed by a repo class that lacks the routine is another
                        // routine; an RTL type (`TQueue<T>`) has no def here and cannot tell.
                        && r.receiver.as_ref().is_none_or(|recv| {
                            // A bare `Helper` inside a method may read a free routine.
                            (matches!(recv, ReceiverExpr::This)
                                && defs.iter().filter(is_fn).any(|d| d.def.owner_type.is_none()))
                                || self.resolve_receiver_type(path, &facts, r, recv, 0)
                                .is_none_or(|(ty, _)| {
                                    let base = normalize_type_name(&ty);
                                    !self.files.values().any(|f| {
                                        f.types.iter().any(|t| eq_name(&t.name, &base, true))
                                    })
                                })
                        }) =>
                    {
                        Some((Confidence::Unresolved, "paren-less call".to_string()))
                    }
                    m => m,
                };
                let Some((confidence, reason)) = matched else {
                    continue;
                };
                let enclosing = enclosing_label(&facts, r);
                calls.push(MatchedCall {
                    path: path.clone(),
                    line: r.line,
                    enclosing,
                    confidence,
                    reason,
                    snippet: self.call_snippet(path, r.byte_offset, r.line),
                    sort_rank: 0,
                    arity: None,
                });
            }
        }
    }

    /// Reads and writes of a field query's member (`s.name`, `this.name`, `a.b.name`,
    /// `$this->name`): found in the source text, then kept only when the receiver resolves to an
    /// owner of one of `fields`. Accesses without a receiver are not listed.
    /// shortcut: receivers ending in a call (`get().name`) are skipped; record field-access
    /// sites in the extractors if those matter.
    fn match_field_accesses(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
        fields: &[MatchedDef],
        exact_types: &HashSet<String>,
        hierarchy_types: &HashSet<String>,
        calls: &mut Vec<MatchedCall>,
    ) {
        let is_ident = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
        // C# `OrderStatus OrderStatus`: a bare `OrderStatus.Shipped` names the enum.
        let enum_files: Vec<PathBuf> = self
            .files_named(symbol)
            .into_iter()
            .filter(|p| p.file_stem().is_some_and(|s| s == symbol))
            .collect();
        self.load_files_parallel(&enum_files);
        let also_type = self.files.values().any(|f| {
            f.types
                .iter()
                .any(|t| t.name == symbol && t.kind == TypeKind::Enum)
        });
        for path in candidates {
            let (Some(facts), Some(src)) = (self.files.get(path), self.sources.get(path)) else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            let mut sites = Vec::new();
            let mut implicit_sites = Vec::new();
            // Java/C#/Kotlin/C++/Scala/VB read members without `this.`.
            let implicit_this = matches!(
                facts.lang,
                LangId::Java
                    | LangId::CSharp
                    | LangId::Kotlin
                    | LangId::Cpp
                    | LangId::Scala
                    | LangId::VisualBasic
            );
            for (at, _) in src.match_indices(symbol) {
                let (before, after) = (&src[..at], &src[at + symbol.len()..]);
                if after.starts_with(is_ident) || after.trim_start().starts_with('(') {
                    continue;
                }
                let head = before
                    .strip_suffix("?.")
                    .or_else(|| before.strip_suffix('.'))
                    .or_else(|| before.strip_suffix("->"));
                // `case LUCENE ->`: a constant named without its enum, whose owner the defs give.
                let case_owner = (head.is_none() && facts.lang == LangId::Java)
                    .then(|| {
                        let line_head = &before[before.rfind('\n').map_or(0, |i| i + 1)..];
                        // A label (`case A, B ->`), not a name later on the line.
                        let label = line_head
                            .trim_start()
                            .strip_prefix("case ")
                            .is_some_and(|l| {
                                l.chars()
                                    .all(|c| is_ident(c) || c == ',' || c.is_whitespace())
                            });
                        (label && !before.ends_with(is_ident))
                            .then(|| fields.first().and_then(|d| d.def.owner_type.clone()))
                            .flatten()
                    })
                    .flatten();
                let receiver = match head {
                    _ if let Some(owner) = case_owner => ReceiverExpr::Ident(owner),
                    // `ErrorResponse.ErrorCode.TOO_MANY`: a nested enum named by its last segment.
                    Some(head)
                        if head.contains('.')
                            && head.rsplit('.').next().is_some_and(|last| {
                                last.starts_with(char::is_uppercase)
                                    && fields.iter().any(|d| {
                                        d.def.owner_type.as_deref().is_some_and(|o| o == last)
                                    })
                            }) =>
                    {
                        // The qualifier stays: `shop.shipping.Invoice.MAX` names its twin.
                        let from = head
                            .rfind(|c: char| !(is_ident(c) || c == '.'))
                            .map_or(0, |i| i + 1);
                        ReceiverExpr::Ident(head[from..].trim_start_matches('.').to_string())
                    }
                    Some(head) => match text_receiver(head) {
                        Some(r) => r,
                        None => continue,
                    },
                    // `new TodoItem { Title = x }` / `new TodoItem(1) { Title = x }`.
                    None if let Some(ty) = initializer_type(before, after) => {
                        ReceiverExpr::Constructed(ty)
                    }
                    None => {
                        let line_start = before.rfind('\n').map_or(0, |i| i + 1);
                        let line_head = &before[line_start..];
                        let next = after.split('\n').next().unwrap_or("").trim_start();
                        let next_word: String = next.chars().take_while(|&c| is_ident(c)).collect();
                        // `OrderStatus status` declares a variable of that type.
                        let declares =
                            matches!(facts.lang, LangId::Java | LangId::CSharp | LangId::Cpp)
                                && !next_word.is_empty()
                                && !matches!(
                                    next_word.as_str(),
                                    "is" | "as"
                                        | "and"
                                        | "or"
                                        | "not"
                                        | "switch"
                                        | "with"
                                        | "when"
                                        | "instanceof"
                                );
                        // `List<String>`, `Map<K, Result>`, `new Result<int>()`: a type and its
                        // type arguments, never a member; and no member at all without a def.
                        let unclosed =
                            line_head.matches('<').count() > line_head.matches('>').count();
                        let generic = after.starts_with('<')
                            || (unclosed && before.trim_end().ends_with(['<', ',']));
                        if !implicit_this
                            || fields.is_empty()
                            || generic
                            || declares
                            || (also_type && next.starts_with('.'))
                            || before.ends_with(is_ident)
                            || line_head.contains("//")
                            || line_head.trim_start().starts_with('*')
                        {
                            continue;
                        }
                        // Not the member's own declaration, not a local or parameter.
                        if fields.iter().any(|d| {
                            d.path == *path
                                && d.def.span.start_byte <= at
                                && at < d.def.span.end_byte.max(d.def.span.start_byte + 1)
                        }) {
                            continue;
                        }
                        // `import static a.Attrs.EFFECTIVE_TENANT_ATTR;` then a bare use of it.
                        if let Some(owner) = facts
                            .imports
                            .iter()
                            .find(|i| i.local_name == symbol)
                            .and_then(|i| i.module_path.rsplit('.').nth(1))
                        {
                            ReceiverExpr::Ident(owner.to_string())
                        } else {
                            implicit_sites.push(at);
                            ReceiverExpr::This
                        }
                    }
                };
                let line = before.matches('\n').count() + 1;
                let innermost = |spans: &mut dyn Iterator<Item = (usize, Span)>| {
                    spans
                        .filter(|(_, sp)| sp.start_line <= line && line <= sp.end_line)
                        .min_by_key(|(_, sp)| sp.end_line - sp.start_line)
                        .map(|(i, _)| i)
                };
                let enclosing_symbol =
                    innermost(&mut facts.symbols.iter().enumerate().map(|(i, s)| (i, s.span)));
                let enclosing_type = enclosing_symbol
                    .and_then(|i| facts.symbols[i].owner_type.clone())
                    .or_else(|| {
                        innermost(&mut facts.types.iter().enumerate().map(|(i, t)| (i, t.span)))
                            .map(|i| facts.types[i].name.clone())
                    });
                // Go names a method's receiver: `b.Flushes` in `func (b *Buffer) Flush()`.
                let receiver = match receiver {
                    ReceiverExpr::Ident(n)
                        if facts.lang == LangId::Go
                            && enclosing_symbol
                                .and_then(|i| facts.symbols.get(i))
                                .is_some_and(|s| {
                                    (s.signature.strip_prefix("func ("))
                                        .and_then(|r| r.split_whitespace().next())
                                        == Some(n.as_str())
                                }) =>
                    {
                        ReceiverExpr::This
                    }
                    r => r,
                };
                sites.push(CallSite {
                    callee_name: symbol.to_string(),
                    receiver: Some(receiver),
                    args: Vec::new(),
                    enclosing_symbol,
                    enclosing_type,
                    line,
                    byte_offset: at,
                });
            }
            if sites.is_empty() {
                continue;
            }
            let facts = facts.clone();
            for site in &sites {
                let Some(recv) = &site.receiver else {
                    continue;
                };
                if calls.iter().any(|c| c.path == *path && c.line == site.line) {
                    continue;
                }
                let shadowed = implicit_sites.contains(&site.byte_offset)
                    && site
                        .enclosing_symbol
                        .and_then(|i| facts.symbols.get(i))
                        .is_some_and(|sym| {
                            find_visible_local(&sym.locals, symbol, site.byte_offset, ci).is_some()
                                || sym.params.iter().any(|p| eq_name(&p.name, symbol, ci))
                        });
                if shadowed {
                    continue;
                }
                let Some((ty, how)) = self.resolve_receiver_type(path, &facts, site, recv, 0)
                else {
                    continue;
                };
                let base = normalize_type_name(&ty);
                let pin = pin_of(&ty);
                // Another twin's (or a library's same-named type's) field.
                let other_twin = match pin {
                    Some(LIBRARY) => true,
                    Some(p) if !is_marker(p) && self.twin_homes(&base, Some(&facts)).is_some() => {
                        !fields.iter().any(|d| {
                            d.def
                                .owner_type
                                .as_deref()
                                .is_some_and(|o| eq_name(o, &base, ci))
                                && self.in_home(&d.path, &base, Some(&d.def.span), p)
                        })
                    }
                    _ => false,
                };
                if other_twin
                    || (!set_contains(hierarchy_types, &base, ci)
                        && !set_contains(exact_types, &base, ci)
                        && !fields.iter().any(|d| {
                            d.def
                                .owner_type
                                .as_deref()
                                .is_some_and(|o| eq_name(o, &base, ci))
                        }))
                {
                    continue;
                }
                let confidence = if set_contains(hierarchy_types, &base, ci) {
                    Confidence::Hierarchy
                } else if pin == Some(UNDECIDED) {
                    Confidence::Probable
                } else {
                    Confidence::Exact
                };
                let enclosing = enclosing_label(&facts, site);
                calls.push(MatchedCall {
                    path: path.clone(),
                    line: site.line,
                    enclosing,
                    confidence,
                    reason: format!("access: {ty} ({how})"),
                    snippet: self.call_snippet(path, site.byte_offset, site.line),
                    sort_rank: 0,
                    arity: None,
                });
            }
        }
    }

    /// The original name behind an import alias (`Storage` for `import { Storage as Store }`),
    /// when no file defines `alias` itself.
    fn import_alias_target(&mut self, alias: &str) -> Result<Option<String>, String> {
        let scan = self.search_ident(alias, MAX_SCAN_FILES)?;
        self.load_files_parallel(&scan.files);
        let mut target = None;
        for path in &scan.files {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            if facts.types.iter().any(|t| eq_name(&t.name, alias, ci))
                || facts.symbols.iter().any(|s| eq_name(&s.name, alias, ci))
            {
                return Ok(None);
            }
            target = target.or_else(|| {
                facts
                    .imports
                    .iter()
                    .find(|i| {
                        eq_name(&i.local_name, alias, ci)
                            && !eq_name(&i.original_name, alias, ci)
                            && is_identifier(&i.original_name)
                    })
                    .map(|i| i.original_name.clone())
            });
        }
        Ok(target)
    }

    fn explore_single_ident(
        &mut self,
        raw_query: &str,
        ident: &str,
        selector_hint: bool,
        max_results: usize,
        include_source: bool,
    ) -> Result<ExploreResult, String> {
        // Type usages and static calls need every call of the candidate files.
        self.set_focus(None);
        let scan = self.search_ident(ident, MAX_SCAN_FILES)?;
        self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
        let candidates = scan.files;
        self.load_files_parallel(&candidates);

        let mut type_defs: Vec<(PathBuf, TypeDef)> = Vec::new();
        let mut sym_defs: Vec<MatchedDef> = Vec::new();
        let mut ci_any = false;
        for path in &candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            if ci {
                ci_any = true;
            }
            for td in &facts.types {
                if eq_name(&td.name, ident, ci) {
                    type_defs.push((path.clone(), td.clone()));
                }
            }
            for (idx, sym) in facts.symbols.iter().enumerate() {
                if eq_name(&sym.name, ident, ci)
                    || sym
                        .owner_type
                        .as_deref()
                        .is_some_and(|o| eq_name(o, ident, ci))
                {
                    sym_defs.push(MatchedDef {
                        path: path.clone(),
                        sym_idx: idx,
                        def: sym.clone(),
                    });
                }
            }
        }

        // `Store` where `Store` is `import { Storage as Store }`: answer for `Storage`.
        if type_defs.is_empty()
            && sym_defs.is_empty()
            && let Some(orig) = self.import_alias_target(ident)?
        {
            let mut res = self.explore_single_ident(
                raw_query,
                &orig,
                selector_hint,
                max_results,
                include_source,
            )?;
            res.query = format!("{raw_query} (`{ident}` is an import alias of `{orig}`)");
            return Ok(res);
        }

        if !type_defs.is_empty()
            && sym_defs.iter().all(|d| {
                // A `describe('UserService')` test block is titled by the type but owns nothing.
                d.def.kind == SymbolKind::Test
                    || d.def
                        .owner_type
                        .as_deref()
                        .is_some_and(|o| eq_name(o, ident, ci_any))
            })
        {
            // Type-centric query: return type def + methods + semantic usages.
            sym_defs.retain(|d| d.def.kind != SymbolKind::Test);
            let usages = self.collect_type_usages(&candidates, ident);
            let (callees, callee_defs, domain_callees) = self.collect_outgoing_callees(&sym_defs);
            return Ok(self
                .build_result(
                    raw_query,
                    ident,
                    &sym_defs,
                    &type_defs,
                    &usages,
                    0,
                    &callees,
                    &[],
                    max_results,
                    include_source,
                    ResultKind::TypeUsages,
                )
                .with_callee_defs(callee_defs, domain_callees));
        }

        // Otherwise run full symbol search (finds defs + calls).
        let mut res = self.explore_symbol(
            raw_query,
            None,
            ident,
            None,
            selector_hint,
            max_results,
            include_source,
        )?;
        // A type no file defines any more (deleted with its file) is still named by the
        // declarations using it; its calls (`new X()`, `X()`) the search above judged.
        if type_defs.is_empty() && sym_defs.is_empty() {
            let usages: Vec<MatchedCall> = self
                .collect_type_usages(&candidates, ident)
                .into_iter()
                .filter(|u| u.reason != "new")
                .collect();
            let uses = self.build_result(
                raw_query,
                ident,
                &[],
                &[],
                &usages,
                0,
                &[],
                &[],
                max_results,
                include_source,
                ResultKind::TypeUsages,
            );
            for (all, extra) in [
                (&mut res.calls, uses.calls),
                (&mut res.test_calls, uses.test_calls),
            ] {
                for u in extra {
                    if !all.iter().any(|c| c.path == u.path && c.line == u.line) {
                        all.push(u);
                        res.total_calls += 1;
                    }
                }
            }
        }
        if !type_defs.is_empty() {
            // A same-named method elsewhere (`Handler()`) must not hide `class Handler`.
            let types = self.build_result(
                raw_query,
                ident,
                &[],
                &type_defs,
                &[],
                0,
                &[],
                &[],
                max_results,
                include_source,
                ResultKind::TypeUsages,
            );
            res.total_defs += types.total_defs;
            res.total_types += types.total_types;
            res.types = types.types;
            merge_term_counts(&mut res.truncated_defs, types.truncated_defs);
        }
        Ok(res)
    }

    fn collect_string_selector_matches(
        &self,
        candidates: &[PathBuf],
        selector: &str,
        defs: &[MatchedDef],
        // Only lines that look up a test hook: a plain word like `login` is in many strings.
        hook_only: bool,
        calls: &mut Vec<MatchedCall>,
    ) {
        // A def line (an Angular `selector: 'app-x'`) is not also a use of itself.
        let already: HashSet<(&PathBuf, usize)> = calls
            .iter()
            .map(|c| (&c.path, c.line))
            .chain(defs.iter().map(|d| (&d.path, d.def.span.start_line)))
            .collect();
        let mut additions: Vec<MatchedCall> = Vec::new();
        for path in candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            if !matches!(facts.lang, LangId::TypeScript | LangId::JavaScript) {
                continue;
            }
            let Some(src) = self.sources.get(path) else {
                continue;
            };
            // CSS modules: `import styles from './x.module.scss'` reads `.foo` as `styles.foo`.
            let module_reads: Vec<String> = facts
                .imports
                .iter()
                .filter(|i| i.module_path.contains(".module."))
                .map(|i| format!("{}.{selector}", i.local_name))
                .collect();
            for (idx, line_txt) in src.lines().enumerate() {
                let line_num = idx + 1;
                if already.contains(&(path, line_num)) {
                    continue;
                }
                if hook_only && !["TestId", "data-"].iter().any(|h| line_txt.contains(h)) {
                    continue;
                }
                if line_contains_selector_in_string(line_txt, selector)
                    || module_reads
                        .iter()
                        .any(|r| contains_selector_token(line_txt, r))
                {
                    let enclosing = facts
                        .symbols
                        .iter()
                        .filter(|s| s.span.start_line <= line_num && line_num <= s.span.end_line)
                        .min_by_key(|s| s.span.end_line - s.span.start_line)
                        .map(|s| match &s.owner_type {
                            Some(o) => format!("{o}.{}", s.name),
                            None => s.name.clone(),
                        })
                        .unwrap_or_else(|| "<top-level>".to_string());
                    additions.push(MatchedCall {
                        path: path.clone(),
                        line: line_num,
                        enclosing,
                        confidence: Confidence::Probable,
                        reason: "selector/string".to_string(),
                        snippet: line_txt.trim().chars().take(160).collect(),
                        sort_rank: 0,
                        arity: None,
                    });
                }
            }
        }
        calls.extend(additions);
    }

    fn try_literal_phrase_search(
        &mut self,
        raw_query: &str,
        max_results: usize,
        include_source: bool,
    ) -> Result<Option<ExploreResult>, String> {
        let trimmed = raw_query.trim();
        let multi_phrases = extract_quoted_phrases(trimmed);
        let quoted = (trimmed.starts_with('"') && trimmed.ends_with('"'))
            || (trimmed.starts_with('\'') && trimmed.ends_with('\''));
        let phrase = if quoted && trimmed.len() >= 2 {
            trimmed[1..trimmed.len() - 1].trim()
        } else {
            trimmed
        };
        // `data-test="x"` / `[data-test=x]`: the attribute in any of its common spellings.
        let attribute = if multi_phrases.is_none() {
            attribute_phrases(trimmed)
        } else {
            None
        };
        if multi_phrases.is_none()
            && (phrase.len() < 3
                || (attribute.is_none() && !quoted && !phrase.contains(char::is_whitespace)))
        {
            return Ok(None);
        }
        let variants: Vec<String> = multi_phrases
            .or(attribute)
            .unwrap_or_else(|| vec![phrase.to_string()]);

        let mut exts = all_extensions();
        exts.extend_from_slice(EXTRA_TEXT_EXTENSIONS);
        let pat = format!(
            "(?i)(?:{})",
            variants
                .iter()
                .map(|v| regex_escape(v))
                .collect::<Vec<_>>()
                .join("|")
        );
        let scan = find_candidate_files(&self.root, &pat, &exts, MAX_SCAN_FILES)?;
        if scan.files.is_empty() {
            return Ok(None);
        }

        self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
        let mut code_files: Vec<PathBuf> = Vec::new();
        for p in &scan.files {
            if for_path(p).is_some() {
                code_files.push(p.clone());
            } else if !self.sources.contains_key(p)
                && let Some(src) = read_source_utf8_or_cp1250(p)
            {
                self.sources.insert(p.clone(), src);
            }
        }
        self.load_files_parallel(&code_files);

        let variants_lower: Vec<String> = variants.iter().map(|v| v.to_lowercase()).collect();
        let mut phrase_matches: Vec<MatchedCall> = Vec::new();
        for path in &scan.files {
            let Some(src) = self.sources.get(path) else {
                continue;
            };
            let facts = self.files.get(path);
            for (idx, line_txt) in src.lines().enumerate() {
                let line_lower = line_txt.to_lowercase();
                if variants_lower.iter().any(|v| line_lower.contains(v)) {
                    let line_num = idx + 1;
                    let enclosing = facts
                        .and_then(|f| {
                            f.symbols
                                .iter()
                                .filter(|s| {
                                    s.span.start_line <= line_num && line_num <= s.span.end_line
                                })
                                .min_by_key(|s| s.span.end_line - s.span.start_line)
                                .map(|s| match &s.owner_type {
                                    Some(o) => format!("{o}.{}", s.name),
                                    None => s.name.clone(),
                                })
                        })
                        .unwrap_or_else(|| "<top-level>".to_string());
                    phrase_matches.push(MatchedCall {
                        path: path.clone(),
                        line: line_num,
                        enclosing,
                        confidence: Confidence::Exact,
                        reason: "literal match".to_string(),
                        snippet: line_txt.trim().chars().take(160).collect(),
                        sort_rank: 0,
                        arity: None,
                    });
                }
            }
        }
        if phrase_matches.is_empty() {
            return Ok(None);
        }
        Ok(Some(self.build_result(
            raw_query,
            phrase,
            &[],
            &[],
            &phrase_matches,
            0,
            &[],
            &[],
            max_results,
            include_source,
            ResultKind::TextMatches,
        )))
    }

    /// `Domain.DomainBuilder` / `DomainBuilder`: the builder methods and `Domain.builder()` that
    /// the Lombok extractor synthesises (the builder type itself is not declared anywhere).
    fn lombok_builder_lookup(
        &mut self,
        req: &ExploreRequest,
    ) -> Result<Option<ExploreResult>, String> {
        let q = req.query.trim();
        let name = q.rsplit('.').next().unwrap_or(q);
        let Some(base) = name.strip_suffix("Builder").filter(|b| !b.is_empty()) else {
            return Ok(None);
        };
        if !is_identifier(name) {
            return Ok(None);
        }
        let pat = word_pattern(base);
        let scan = find_candidate_files(&self.root, &pat, &["java"], MAX_SCAN_FILES)?;
        self.load_files_parallel(&scan.files);
        let mut defs: Vec<MatchedDef> = Vec::new();
        for path in &scan.files {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            for (idx, sym) in facts.symbols.iter().enumerate() {
                let own = sym.owner_type.as_deref() == Some(name);
                let factory = sym.owner_type.as_deref() == Some(base) && sym.name == "builder";
                if (own || factory) && sym.signature.ends_with("// lombok") {
                    defs.push(MatchedDef {
                        path: path.clone(),
                        sym_idx: idx,
                        def: sym.clone(),
                    });
                }
            }
        }
        if defs.is_empty() {
            return Ok(None);
        }
        Ok(Some(self.build_result(
            &req.query,
            name,
            &defs,
            &[],
            &[],
            0,
            &[],
            &[],
            req.max_results,
            req.include_source,
            ResultKind::Calls,
        )))
    }

    /// The `<select id="member">` of the mapper whose `namespace` ends in `owner`.
    fn mapper_xml_defs(
        &mut self,
        req: &ExploreRequest,
        owner: &str,
        member: &str,
    ) -> Result<Option<ExploreResult>, String> {
        let scan =
            find_candidate_files(&self.root, &regex_escape(member), &["xml"], MAX_SCAN_FILES)?;
        self.load_files_parallel(&scan.files);
        let mut defs: Vec<MatchedDef> = Vec::new();
        for path in &scan.files {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            for (idx, sym) in facts.symbols.iter().enumerate() {
                if sym.name == member && sym.owner_type.as_deref() == Some(owner) {
                    defs.push(MatchedDef {
                        path: path.clone(),
                        sym_idx: idx,
                        def: sym.clone(),
                    });
                }
            }
        }
        if defs.is_empty() {
            return Ok(None);
        }
        Ok(Some(self.build_result(
            &req.query,
            member,
            &defs,
            &[],
            &[],
            0,
            &[],
            &[],
            req.max_results,
            req.include_source,
            ResultKind::Calls,
        )))
    }

    /// `server.port`, `build-app`, `UserMapper`: definitions in configuration files (the key, a
    /// job, a mapper id) and uses of the name in them, plus its textual uses in the code
    /// (`@Value("${server.port}")`). None when no configuration file has it.
    fn config_key_lookup(
        &mut self,
        raw_query: &str,
        key: &str,
        max_results: usize,
        include_source: bool,
    ) -> Result<Option<ExploreResult>, String> {
        let q = key.trim();
        let key_like = q.len() >= 2
            && q.chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '-' | '@' | '/' | '*'));
        if !key_like {
            return Ok(None);
        }
        let last = q.rsplit('.').next().unwrap_or(q);
        let exts: Vec<&str> = crate::lang::all_languages()
            .iter()
            .filter(|l| l.id().is_config())
            .flat_map(|l| l.extensions().iter().copied())
            .collect();
        let scan =
            find_candidate_files_in(&self.root, &regex_escape(last), &exts, MAX_SCAN_FILES, true)?;
        self.load_files_parallel(&scan.files);
        let mut defs: Vec<MatchedDef> = Vec::new();
        let mut calls: Vec<MatchedCall> = Vec::new();
        for path in &scan.files {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            for (idx, sym) in facts.symbols.iter().enumerate() {
                let full = match &sym.owner_type {
                    Some(o) => format!("{o}.{}", sym.name),
                    None => sym.name.clone(),
                };
                if full == q
                    || full.ends_with(&format!(".{q}"))
                    || (!q.contains('.') && sym.name == q)
                {
                    defs.push(MatchedDef {
                        path: path.clone(),
                        sym_idx: idx,
                        def: sym.clone(),
                    });
                }
            }
            for call in facts.calls.iter().filter(|c| c.callee_name == q) {
                calls.push(MatchedCall {
                    path: path.clone(),
                    line: call.line,
                    enclosing: "<config>".to_string(),
                    confidence: Confidence::Exact,
                    reason: "config reference".to_string(),
                    snippet: self.call_snippet(path, call.byte_offset, call.line),
                    sort_rank: 0,
                    arity: None,
                });
            }
        }
        if defs.is_empty() && calls.is_empty() {
            return Ok(None);
        }
        // `.base: &base` is a key and an anchor on one line: list it once, as the name asked for.
        defs.sort_by_key(|d| d.def.name != q);
        let mut seen: HashSet<(PathBuf, usize)> = HashSet::new();
        defs.retain(|d| seen.insert((d.path.clone(), d.def.span.start_line)));
        let mut res = self.build_result(
            raw_query,
            q,
            &defs,
            &[],
            &calls,
            0,
            &[],
            &[],
            max_results,
            include_source,
            ResultKind::Calls,
        );
        // `@Value("${server.port}")`: the key as text in the code; a plain word (`version`) only
        // as a placeholder or a whole string.
        let text = if q.contains('.') {
            format!("\"{q}\"")
        } else {
            format!("'${{{q}}}' '${{{q}:' '\"{q}\"'")
        };
        if let Some(lit) = self.try_literal_phrase_search(&text, max_results, include_source)? {
            res.absorb(lit);
        }
        Ok(Some(res))
    }

    /// `load_json save_json`, `Limiter.process soft_limit`: each term gets the exact lookup it
    /// would get alone, and the results are joined. Sentences and terms that match nothing
    /// fall through to the scored search.
    fn explore_terms(
        &mut self,
        raw_query: &str,
        tokens: &[String],
        max_results: usize,
        include_source: bool,
        // Skip a term that matches nothing (`MyEnum enum`) instead of giving up the query.
        lenient: bool,
    ) -> Result<Option<ExploreResult>, String> {
        // Many terms would mean one repo walk each.
        if looks_like_sentence(raw_query) || tokens.len() > MAX_EXACT_TERMS {
            return Ok(None);
        }
        // Two capitalized words (`UserService Save` in C#/Go) first read as owner + member;
        // otherwise they are two independent names (`Scan Finding`).
        if let [owner, member] = tokens
            && [owner, member]
                .iter()
                .all(|t| is_identifier(t) && starts_uppercase(t))
        {
            let res = self.explore_symbol(
                raw_query,
                Some(owner),
                member,
                None,
                false,
                max_results,
                include_source,
            )?;
            if res.total_defs > 0 {
                return Ok(Some(res));
            }
        }
        let mut merged: Option<ExploreResult> = None;
        for tok in tokens {
            let mut res = match parse_query(tok) {
                ParsedQuery::Qualified {
                    owner_type,
                    symbol,
                    arg_types,
                } => self.explore_symbol(
                    raw_query,
                    owner_type.as_deref(),
                    &symbol,
                    arg_types.as_deref(),
                    false,
                    max_results,
                    include_source,
                )?,
                ParsedQuery::SingleIdent {
                    ident,
                    selector_hint,
                } => self.explore_single_ident(
                    raw_query,
                    &ident,
                    selector_hint,
                    max_results,
                    include_source,
                )?,
                ParsedQuery::Natural(_) => {
                    if let Some(cfg) =
                        self.config_key_lookup(raw_query, tok, max_results, include_source)?
                    {
                        cfg
                    } else {
                        return Ok(None);
                    }
                }
            };
            if res.total_defs == 0
                && res.total_calls == 0
                && let Some(cfg) =
                    self.config_key_lookup(raw_query, tok, max_results, include_source)?
            {
                res = cfg;
            }
            // A term with no exact hit is likely a plain word (`request context`): score instead.
            if res.total_defs == 0 && res.total_calls == 0 {
                if lenient {
                    continue;
                }
                return Ok(None);
            }
            match &mut merged {
                Some(m) => m.absorb(res),
                None => merged = Some(res),
            }
        }
        Ok(merged)
    }

    /// Sentence-like or quoted queries search the literal phrase first; identifier-like ones
    /// (`request context`, `UserController save`) score definitions first and fall back to
    /// the phrase only when that finds nothing.
    fn explore_natural(
        &mut self,
        raw_query: &str,
        tokens: &[String],
        max_results: usize,
        include_source: bool,
    ) -> Result<ExploreResult, String> {
        let literal_first = looks_like_sentence(raw_query);
        if literal_first
            && let Some(res) =
                self.try_literal_phrase_search(raw_query, max_results, include_source)?
        {
            return Ok(res);
        }
        let res = self.explore_natural_scored(raw_query, tokens, max_results, include_source)?;
        if !literal_first
            && res.total_defs == 0
            && res.total_calls == 0
            && let Some(lit) =
                self.try_literal_phrase_search(raw_query, max_results, include_source)?
        {
            return Ok(lit);
        }
        Ok(res)
    }

    fn explore_natural_scored(
        &mut self,
        raw_query: &str,
        tokens: &[String],
        max_results: usize,
        include_source: bool,
    ) -> Result<ExploreResult, String> {
        self.set_focus(None);
        if tokens.is_empty() {
            return Ok(self.build_result(
                raw_query,
                "",
                &[],
                &[],
                &[],
                0,
                &[],
                &[],
                max_results,
                include_source,
                ResultKind::Calls,
            ));
        }
        let scan = self.search_any_ident(tokens, MAX_SCAN_FILES)?;
        self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
        let candidates = scan.files;
        self.load_files_parallel(&candidates);

        // Score symbols & types by token overlap.
        let mut scored_syms: Vec<(usize, MatchedDef)> = Vec::new();
        let mut type_defs: Vec<(PathBuf, TypeDef)> = Vec::new();

        for path in &candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            for td in &facts.types {
                if tokens.iter().any(|t| eq_ignore_case(&td.name, t)) {
                    type_defs.push((path.clone(), td.clone()));
                }
            }
            for (idx, sym) in facts.symbols.iter().enumerate() {
                let mut score = 0usize;
                for tok in tokens {
                    if eq_ignore_case(&sym.name, tok) {
                        score += 3;
                    } else if sym
                        .owner_type
                        .as_deref()
                        .is_some_and(|o| eq_ignore_case(o, tok))
                    {
                        score += 2;
                    } else if sym.signature.to_lowercase().contains(&tok.to_lowercase()) {
                        score += 1;
                    }
                }
                if score > 0 {
                    scored_syms.push((
                        score,
                        MatchedDef {
                            path: path.clone(),
                            sym_idx: idx,
                            def: sym.clone(),
                        },
                    ));
                }
            }
        }

        scored_syms.sort_by(|a, b| {
            b.0.cmp(&a.0)
                .then_with(|| a.1.path.cmp(&b.1.path))
                .then_with(|| a.1.def.span.start_line.cmp(&b.1.def.span.start_line))
        });

        let defs: Vec<MatchedDef> = scored_syms
            .into_iter()
            .take(max_results)
            .map(|(_, d)| d)
            .collect();

        // Find calls among matched symbols / tokens.
        let mut calls: Vec<MatchedCall> = Vec::new();
        for path in &candidates {
            let has_match = self.files.get(path).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                f.calls
                    .iter()
                    .any(|c| tokens.iter().any(|t| eq_name(&c.callee_name, t, ci)))
            });
            if !has_match {
                continue;
            }
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            for call in &facts.calls {
                if !tokens.iter().any(|t| eq_name(&call.callee_name, t, ci)) {
                    continue;
                }
                let enclosing = enclosing_label(&facts, call);
                let reason = call
                    .receiver
                    .as_ref()
                    .and_then(|r| self.resolve_receiver_type(path, &facts, call, r, 0))
                    .map_or_else(|| "call".to_string(), |(ty, how)| format!("{ty} ({how})"));
                calls.push(MatchedCall {
                    path: path.clone(),
                    line: call.line,
                    enclosing,
                    confidence: Confidence::Probable,
                    reason,
                    snippet: self.call_snippet(path, call.byte_offset, call.line),
                    sort_rank: 0,
                    arity: None,
                });
            }
        }

        let (callees, callee_defs, domain_callees) = self.collect_outgoing_callees(&defs);
        Ok(self
            .build_result(
                raw_query,
                &tokens.join(" "),
                &defs,
                &type_defs,
                &calls,
                0,
                &callees,
                &[],
                max_results,
                include_source,
                ResultKind::Calls,
            )
            .with_callee_defs(callee_defs, domain_callees))
    }

    fn resolve_receiver_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        depth: u8,
    ) -> Option<(String, String)> {
        if self.too_deep(depth) {
            return None;
        }
        // shortcut: a 64-bit hash stands for the key (the receiver tree can be thousands of links
        // long); a collision would reuse another receiver's type, at odds of about n^2 / 2^64.
        let key = {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            (
                file_path,
                call.byte_offset,
                call.enclosing_symbol,
                &call.enclosing_type,
            )
                .hash(&mut h);
            (&call.callee_name, recv).hash(&mut h);
            h.finish()
        };
        if let Some((hit, from, blind)) = self.receiver_memo.get(&key)
            && *from <= depth
        {
            self.blind_hits += usize::from(*blind);
            return hit.clone();
        }
        if self.resolve_budget == 0 {
            return None;
        }
        self.resolve_budget -= 1;
        // A long chain is resolved from its innermost link out, each link answered by the memo
        // of the one inside it: recursing from the outer end alone would stop at
        // `MAX_RESOLVE_DEPTH`, a dozen links in, and as deep on the stack.
        if !self.warming {
            let spine = receiver_spine(call, recv);
            if spine.len() > 4 {
                self.warming = true;
                for (ctx, inner) in spine.iter().rev() {
                    self.resolve_receiver_type(file_path, facts, ctx, inner, depth);
                }
                self.warming = false;
            }
        }
        let (cutoffs, blind_hits) = (self.depth_cutoffs, self.blind_hits);
        let found = self.resolve_receiver_type_uncached(file_path, facts, call, recv, depth);
        let from = if self.depth_cutoffs == cutoffs {
            0
        } else {
            depth
        };
        let blind = self.blind_hits > blind_hits;
        self.receiver_memo.insert(key, (found.clone(), from, blind));
        found
    }

    fn resolve_receiver_type_uncached(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        depth: u8,
    ) -> Option<(String, String)> {
        match recv {
            ReceiverExpr::This => {
                let inner = call.enclosing_type.as_ref()?;
                let mut owner = outer_declaring(facts, inner, &call.callee_name)
                    .unwrap_or_else(|| inner.clone());
                // C#: an inherited method, or a `using static` class's (`Helpers.Make()` as
                // `Make()`), when the class itself declares none of that name.
                if facts.lang == LangId::CSharp && !call.callee_name.is_empty() {
                    owner = self.nearest_declaring(&owner, &call.callee_name, facts);
                    if !self.declares_method(facts, &owner, &call.callee_name)
                        && let Some(class) = facts
                            .imports
                            .iter()
                            .filter(|i| i.module_path.starts_with(STATIC_USING))
                            .map(|i| i.original_name.clone())
                            .find(|c| {
                                let files = self.files_for_type(c, facts);
                                self.load_files_parallel(&files);
                                self.declares_method(facts, c, &call.callee_name)
                            })
                    {
                        owner = class;
                    }
                }
                let owner = self.pin(facts, &owner.clone(), owner, Some(call.byte_offset));
                Some((owner, "this/self".to_string()))
            }
            // `<app-child [item]>`: the class whose selector def (loaded as a producer of the
            // queried owner) names the tag.
            // `<UserCard :title>`: the `.vue`/`.svelte` file def, loaded with the prop it declares.
            ReceiverExpr::Constructed(t) if t.starts_with('<') => {
                let tag = t.trim_matches(['<', '>']);
                std::iter::once(facts)
                    .chain(self.files.values())
                    .flat_map(|f| &f.symbols)
                    .filter(|s| s.name == tag && s.owner_type.is_none())
                    .find_map(|s| s.return_type.as_ref())
                    .map(|r| (r.base.clone(), t.clone()))
            }
            ReceiverExpr::Constructed(t) => {
                let resolved = self.pinned_name(facts, t);
                Some((resolved, "new".to_string()))
            }
            ReceiverExpr::Cast(t) => Some((self.pinned_name(facts, t), "cast".to_string())),
            ReceiverExpr::Field(base, field) => {
                let (ty, _) =
                    self.resolve_receiver_type(file_path, facts, call, base, depth + 1)?;
                let ty = self.resolve_field_type(&ty, field, file_path)?;
                Some((ty, format!("field .{field}")))
            }
            ReceiverExpr::Element(inner) => {
                let declared = |this: &Self, r: &ReceiverExpr| {
                    this.receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        r,
                    )
                };
                // A dictionary yields its value type, a collection its element.
                if let Some(raw) = declared(self, recv) {
                    return Some((
                        self.pinned_type(facts, &TypeRef::from_raw(&raw), None),
                        "element".to_string(),
                    ));
                }
                // A declared non-collection type may have its own indexer (`Cell this[int]`);
                // shortcut: the argument count is assumed to be 1. An undeclared receiver is
                // skipped: its resolved type may be a collection's element, not the collection.
                if declared(self, inner).is_some()
                    && let Some(ret) = self.resolve_call_return_type(
                        file_path,
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        Some(inner),
                        "this",
                        1,
                        depth + 1,
                    )
                {
                    return Some((ret, "indexer".to_string()));
                }
                self.resolve_receiver_type(file_path, facts, call, inner, depth + 1)
            }
            ReceiverExpr::Implicit | ReceiverExpr::Sql | ReceiverExpr::Unknown => None,
            ReceiverExpr::Lookup {
                receiver,
                method,
                arg_count,
                class,
            } => {
                let dotnet = matches!(facts.lang, LangId::CSharp | LangId::VisualBasic);
                // C#/VB `Get<IRepo, int>`: the explicit type arguments.
                let type_arg = |i: usize| {
                    let arg = split_top_level(class, ',')
                        .get(i)
                        .map(|a| a.trim().to_string())?;
                    let ty = qualified_type(facts, &TypeRef::from_raw(&arg));
                    (!ty.is_empty()).then(|| (ty, format!("lookup {method}<>()")))
                };
                let factory = dotnet && GENERIC_FACTORY_METHODS.contains(&method.as_str());
                // Java's class-literal argument fixes only a repo method's `Class<T>` parameter;
                // a library's (`LoggerFactory.getLogger(Foo.class)`) says nothing.
                let java = facts.lang == LangId::Java;
                // The context `resolve_declared_return_type` gives the inner receiver, so the
                // memo answers its request and the inner chain is resolved once.
                let inner_call = CallSite {
                    callee_name: method.clone(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: call.enclosing_symbol,
                    enclosing_type: call.enclosing_type.clone(),
                    line: 0,
                    byte_offset: call.byte_offset,
                };
                if !java
                    && self.is_outside_callee(
                        file_path,
                        facts,
                        &inner_call,
                        receiver.as_deref(),
                        method,
                        depth,
                    )
                {
                    if factory {
                        return type_arg(0);
                    }
                    if !dotnet && let Some(class) = self.repo_class(class, facts) {
                        return Some((class, format!("lookup {method}()")));
                    }
                    // `useContext(CartContext)`: a context value, typed where it is created.
                    if method == "useContext" {
                        // An imported context is a value, not the class its capital suggests.
                        if let Some(imp) = facts.imports.iter().find(|i| i.local_name == *class)
                            && let Some(found) = self.imported_value_type(facts, imp, depth)
                        {
                            return Some(found);
                        }
                        let ctx = ReceiverExpr::Ident(class.clone());
                        return self.resolve_receiver_type(file_path, facts, call, &ctx, depth + 1);
                    }
                }
                // A repo method returning its own type parameter: `T GetDependency<T>()`.
                let declared = self.resolve_declared_return_type(
                    file_path,
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    receiver.as_deref(),
                    method,
                    *arg_count,
                    None,
                    depth + 1,
                );
                match &declared {
                    Some(t) if is_type_param(t) => {
                        if java {
                            if std::iter::once(facts)
                                .chain(self.files.values())
                                .flat_map(|f| &f.symbols)
                                .any(|s| s.name == *method && class_param(s).as_ref() == Some(t))
                            {
                                return Some((class.clone(), format!("lookup {method}()")));
                            }
                        } else if let Some(i) = self.method_type_param(facts, method, t) {
                            return type_arg(i);
                        }
                    }
                    None if factory => return type_arg(0),
                    // A library data client's `client.fetch(User.class, name)`, JPA's
                    // `em.find(User.class, id)`.
                    None if java
                        && *arg_count >= 2
                        && matches!(
                            method.as_str(),
                            "fetch" | "get" | "list" | "listAll" | "find" | "getReference"
                        ) =>
                    {
                        return Some((class.clone(), format!("lookup {method}()")));
                    }
                    _ => {}
                }
                let ret = self.resolve_call_return_type(
                    file_path,
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    receiver.as_deref(),
                    method,
                    *arg_count,
                    depth + 1,
                )?;
                Some((ret, format!("inferred via {method}()")))
            }
            ReceiverExpr::Ident(name) => {
                let (ty, how) = self.resolve_ident_type(
                    file_path,
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    name,
                    depth,
                )?;
                if how == "super" && !call.callee_name.is_empty() {
                    return Some((self.nearest_declaring(&ty, &call.callee_name, facts), how));
                }
                // A field typed by a type parameter of a generic base (`T Sut` of `TestBase<T>`).
                if is_type_param(&ty)
                    && let Some(raw) = self.receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        recv,
                    )
                    && let found = self.pinned_type(facts, &TypeRef::from_raw(&raw), None)
                    && !is_type_param(&found)
                {
                    return Some((found, how));
                }
                Some((ty, how))
            }
            ReceiverExpr::FieldChain(parts) => {
                // `dict.Values` / `dict.Keys`: only the declared type keeps the type arguments.
                if matches!(parts.last().map(String::as_str), Some("Keys" | "Values"))
                    && let Some(raw) = self.receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        recv,
                    )
                {
                    let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                    return Some((ty, format!("field .{}", parts[parts.len() - 1])));
                }
                if parts.is_empty() {
                    return None;
                }
                let (mut cur_type, mut how) = if parts[0] == "this" {
                    let t = call.enclosing_type.as_ref()?.clone();
                    (t, "this".to_string())
                } else {
                    self.resolve_ident_type(
                        file_path,
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        &parts[0],
                        depth,
                    )?
                };
                let mut declared: Option<(usize, String)> = None;
                for (i, field) in parts.iter().enumerate().skip(1) {
                    cur_type = match self.resolve_field_type(&cur_type, field, file_path) {
                        Some(t) => t,
                        // `Outer.Inner.m()`: a nested type named through its enclosing one
                        // (`Outer.INSTANCE` is a field).
                        None if how == "static"
                            && starts_uppercase(field)
                            && field.contains(char::is_lowercase) =>
                        {
                            // `Ship.Invoice.Parse()`: the qualifier picks the twin.
                            cur_type = self.pin(
                                facts,
                                &parts[..=i].join("."),
                                field.clone(),
                                Some(call.byte_offset),
                            );
                            continue;
                        }
                        None => return None,
                    };
                    // `sutProvider.Sut` of a `SutProvider<CipherService>`: the type argument. The
                    // declared type of the previous prefix, when known, is extended by one member
                    // rather than the whole prefix walked again.
                    if is_type_param(&cur_type) {
                        let raw = match declared.take() {
                            Some((j, prev)) if j + 1 == i => self.member_raw(facts, &prev, field),
                            _ => self.receiver_declared_type(
                                facts,
                                call.enclosing_symbol,
                                call.enclosing_type.as_deref(),
                                call.byte_offset,
                                &ReceiverExpr::FieldChain(parts[..=i].to_vec()),
                            ),
                        };
                        if let Some(raw) = raw {
                            cur_type = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                            declared = Some((i, raw));
                        }
                    }
                    how = format!("field .{field}");
                }
                Some((cur_type, how))
            }
            ReceiverExpr::CallChain {
                receiver,
                method,
                arg_count,
            } => {
                let ret = self.resolve_call_return_type(
                    file_path,
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    receiver.as_deref(),
                    method,
                    *arg_count,
                    depth + 1,
                )?;
                Some((ret, format!("inferred via {method}()")))
            }
        }
    }

    /// Whether `receiver.method` (or a bare `method`) is a library's, not the repo's: a bare name
    /// imported from a package, or a method of a receiver whose type the repo does not declare
    /// (`TestBed`, `ModuleRef`, an unresolved `app`), except built-ins and collections
    /// (`Map.get(Key)` yields a value, not the key).
    // shortcut: a bare callee imported through a path alias counts as a package's; resolve the
    // alias if a repo defines its own `inject` that way without a declared return type.
    fn is_outside_callee(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        depth: u8,
    ) -> bool {
        let Some(recv) = receiver else {
            return !facts
                .symbols
                .iter()
                .any(|s| s.name == method && s.owner_type.is_none())
                && facts
                    .imports
                    .iter()
                    .any(|i| i.local_name == method && !is_local_import(&i.module_path));
        };
        if self.is_collection_receiver(
            facts,
            call.enclosing_symbol,
            call.enclosing_type.as_deref(),
            call.byte_offset,
            recv,
        ) {
            return false;
        }
        let Some((ty, _)) = self.resolve_receiver_type(file_path, facts, call, recv, depth + 1)
        else {
            return true;
        };
        let ty = normalize_type_name(&ty);
        if BUILTIN_RECEIVER_TYPES.contains(&ty.as_str()) {
            return false;
        }
        let declares = |f: &FileFacts| f.types.iter().any(|t| t.name == ty);
        if declares(facts) || self.files.values().any(declares) {
            return false;
        }
        let files = self.files_for_type(&ty, facts);
        self.load_files_parallel(&files);
        !files
            .iter()
            .any(|p| self.files.get(p).is_some_and(declares))
    }

    /// The repo type `name` denotes in `from`: declared there, or imported from the repo file
    /// that declares it, directly or through barrels that re-export it (`export * from`). The
    /// import is relative, or a path alias (`@core/user.service`, `@core`, tsconfig `paths`)
    /// whose segments after the alias root end a repo file's or directory's path. `None` for a
    /// package's type, even when the repo has a same-named one elsewhere.
    fn repo_class(&mut self, name: &str, from: &FileFacts) -> Option<String> {
        if from.types.iter().any(|t| t.name == name) {
            return Some(name.to_string());
        }
        let imp = from.imports.iter().find(|i| i.local_name == name)?;
        let orig = imp.original_name.clone();
        (!self.repo_class_files(name, from).is_empty()).then_some(orig)
    }

    /// The repo files declaring the type `name` denotes in `from` (see [`Self::repo_class`]).
    fn repo_class_files(&mut self, name: &str, from: &FileFacts) -> Vec<PathBuf> {
        if from.types.iter().any(|t| t.name == name) {
            return vec![from.path.clone()];
        }
        let Some(imp) = from.imports.iter().find(|i| i.local_name == name) else {
            return Vec::new();
        };
        let module = imp.module_path.trim_matches(['"', '\'', '`']);
        let orig = imp.original_name.clone();
        let mut files = if module.starts_with('.') {
            self.imported_files(&from.path, from.lang, imp)
        } else {
            // The alias root (`@core`, `~`, `#app`) is no directory: the rest names the path;
            // a bare root names its own directory. Only the last two segments are matched,
            // since tsconfig `paths` may map the root onto deeper directories.
            let segs: Vec<&str> = module.split('/').filter(|s| !s.is_empty()).collect();
            let rest = match segs.split_first() {
                Some((root, rest)) if root.starts_with(['@', '~', '#']) && !rest.is_empty() => {
                    rest[rest.len().saturating_sub(2)..].join("/")
                }
                Some((root, [])) => root.trim_start_matches(['@', '~', '#']).to_string(),
                _ => segs[segs.len().saturating_sub(2)..].join("/"),
            };
            let tail = format!("/{rest}");
            let mut named = self.files_named(&orig);
            named.extend(self.files_named("index"));
            named.extend(self.files.keys().cloned());
            named
                .into_iter()
                .filter(|p| {
                    let bare = p.with_extension("");
                    let bare = bare.to_string_lossy().replace('\\', "/");
                    bare.ends_with(&tail) || bare.contains(&format!("{tail}/"))
                })
                .collect()
        };
        files.sort();
        files.dedup();
        files.truncate(MAX_HELPER_FILES);
        self.load_files_parallel(&files);
        let reached = self.load_reexports(&files, &orig);
        reached
            .into_iter()
            .filter(|p| {
                self.files
                    .get(p)
                    .is_some_and(|f| f.types.iter().any(|t| t.name == orig))
            })
            .collect()
    }

    /// The type of the module-level binding `imp` brings in, in the file that declares it
    /// (through barrels that re-export it).
    fn imported_value_type(
        &mut self,
        facts: &FileFacts,
        imp: &Import,
        depth: u8,
    ) -> Option<(String, String)> {
        let files =
            self.imported_files(&facts.path, names::code_lang(&facts.path, facts.lang), imp);
        self.load_files_parallel(&files);
        let mut reached: Vec<PathBuf> = self
            .load_reexports(&files, &imp.original_name)
            .into_iter()
            .collect();
        reached.sort();
        for p in reached {
            let Some(other) = self.files.get(&p) else {
                continue;
            };
            let ci = other.lang.is_case_insensitive();
            // Visible at the end of its file: a module-level binding.
            let end = self.sources.get(&p).map_or(0, String::len);
            // A default import (its local name is all the IR keeps) of `export default new X()`;
            // a named import of a file without that binding would not compile.
            let declared = |n: &str| {
                other.symbols.iter().any(|s| s.name == n) || other.types.iter().any(|t| t.name == n)
            };
            let Some(b) = other.top_local(&imp.original_name, end, ci).or_else(|| {
                (imp.original_name == imp.local_name && !declared(&imp.original_name))
                    .then(|| other.top_local("default", end, ci))?
            }) else {
                continue;
            };
            let (source, decl) = (b.source.clone(), b.decl_byte);
            let other = other.clone();
            let found = self.resolve_type_source(&p, &other, None, None, decl, &source, depth + 1);
            if let Some((ty, _)) = found {
                return Some((ty, "import".to_string()));
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_ident_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        name: &str,
        depth: u8,
    ) -> Option<(String, String)> {
        if self.too_deep(depth) {
            return None;
        }
        let ci = facts.lang.is_case_insensitive();
        if name.eq_ignore_ascii_case("this") || name.eq_ignore_ascii_case("self") {
            return enclosing_type.map(|t| (t.to_string(), "this/self".to_string()));
        }
        // `super.m()`, C# `base.M()`, VB `MyBase.M()`: the base class, the first supertype the
        // class names.
        if name == "super"
            || (facts.lang == LangId::CSharp && name == "base")
            || (facts.lang == LangId::VisualBasic && name.eq_ignore_ascii_case("MyBase"))
        {
            let sup = facts
                .types
                .iter()
                .find(|t| Some(t.name.as_str()) == enclosing_type)?
                .supertypes
                .first()?;
            return Some((self.pinned_name(facts, sup), "super".to_string()));
        }

        if let Some(sym_idx) = enclosing_sym
            && let Some(sym) = facts.symbols.get(sym_idx)
        {
            // 1. Local bindings (prefer latest visible binding before `byte_offset`).
            if let Some((chosen, branches)) =
                local_with_branches(&sym.locals, name, byte_offset, ci)
            {
                return self.resolve_local(
                    file_path,
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    chosen,
                    &branches,
                    depth,
                );
            }

            // 2. Method/function parameters.
            for param in &sym.params {
                if eq_name(&param.name, name, ci)
                    && let Some(tr) = &param.type_ref
                {
                    return Some((self.pinned_type(facts, tr, None), "param".to_string()));
                }
            }
        }

        // 3. Fields on enclosing type (and supertypes).
        let bare_fields = !facts.lang.fields_need_receiver();
        if bare_fields
            && let Some(owner) = enclosing_type
            && let Some(field_ty) = self.resolve_field_type(owner, name, file_path)
        {
            return Some((field_ty, "field".to_string()));
        }
        // A local or parameter of an enclosing function, captured by a method of an anonymous
        // class (`new TypeAdapter<T>() { void write(..) { delegate.write(..); } }`).
        let mut outer = enclosing_sym.and_then(|i| enclosing_function(facts, i));
        while let Some(o) = outer {
            let sym = &facts.symbols[o];
            if let Some((chosen, branches)) =
                local_with_branches(&sym.locals, name, byte_offset, ci)
            {
                return self.resolve_local(
                    file_path,
                    facts,
                    Some(o),
                    sym.owner_type.as_deref(),
                    chosen,
                    &branches,
                    depth,
                );
            }
            if let Some(tr) = sym
                .params
                .iter()
                .find(|p| eq_name(&p.name, name, ci))
                .and_then(|p| p.type_ref.as_ref())
            {
                return Some((self.pinned_type(facts, tr, None), "param".to_string()));
            }
            outer = enclosing_function(facts, o);
        }
        // A field of an enclosing class is in scope in a nested one (a JUnit `@Nested` class).
        if bare_fields && let Some(inner) = enclosing_type {
            for outer in lexical_outers(facts, inner) {
                if let Some(field_ty) = self.resolve_field_type(&outer, name, file_path) {
                    return Some((field_ty, "field".to_string()));
                }
            }
        }

        // Module-level variables are visible inside functions after their own locals, params
        // and fields; a same-named parameter hides them even when its type is unknown.
        let param_shadows = enclosing_sym
            .and_then(|i| facts.symbols.get(i))
            .is_some_and(|sym| {
                // A destructured parameter's name is its pattern text (`{ o }`, `[a, o]`).
                sym.params.iter().any(|p| {
                    p.name
                        .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
                        .any(|t| eq_name(t, name, ci))
                })
            });
        if !param_shadows
            && let Some(binding) = facts.top_local(name, byte_offset, ci)
            && let Some(found) = self.resolve_type_source(
                file_path,
                facts,
                enclosing_sym,
                enclosing_type,
                binding.decl_byte,
                &binding.source,
                depth + 1,
            )
        {
            return Some(found);
        }

        // An imported module-level value (`import { repo } from './repo'` of
        // `export const repo = new Repo()`): its type where it is declared.
        if matches!(
            names::code_lang(&facts.path, facts.lang),
            LangId::TypeScript | LangId::JavaScript | LangId::Python
        ) && name.starts_with(char::is_lowercase)
            && let Some(imp) = facts.imports.iter().find(|i| i.local_name == name)
            && let Some(found) = self.imported_value_type(facts, imp, depth)
        {
            return Some(found);
        }

        // 4. Static/associated call on a type name (`UserService.save()` or `US.save()`), or SQL schema (`dbo.Proc`).
        let unaliased = resolve_import_alias(facts, name);
        if facts.lang == LangId::Sql {
            return Some((unaliased, "schema".to_string()));
        }
        if facts.types.iter().any(|t| eq_name(&t.name, &unaliased, ci))
            || facts
                .imports
                .iter()
                .any(|i| eq_name(&i.local_name, name, ci))
            || starts_uppercase(&unaliased)
        {
            let pinned = self.pin(facts, name, unaliased, Some(byte_offset));
            return Some((pinned, "static".to_string()));
        }
        // The browser's global `window` (its `interface Window` may be extended by the repo).
        if name == "window" && matches!(facts.lang, LangId::TypeScript | LangId::JavaScript) {
            return Some(("Window".to_string(), "global".to_string()));
        }

        None
    }

    /// A local's type from its visible binding and the branch reassignments that may follow it
    /// (see [`local_with_branches`]): a type only when all of them agree. A `null` binding says
    /// nothing when values come after it (`let found = None; .. found = Some(it)`).
    #[allow(clippy::too_many_arguments)]
    fn resolve_local(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        chosen: Option<&LocalBinding>,
        branches: &[&LocalBinding],
        depth: u8,
    ) -> Option<(String, String)> {
        let null = |b: &&LocalBinding| match &b.source {
            TypeSource::Branch(s) => s.is_null(),
            s => s.is_null(),
        };
        let mut values: Vec<&LocalBinding> =
            chosen.into_iter().chain(branches.iter().copied()).collect();
        if values.iter().any(|b| !null(b)) {
            values.retain(|b| !null(b));
        }
        let mut found: Option<(String, String)> = None;
        for b in values {
            let (ty, how) = self.resolve_type_source(
                file_path,
                facts,
                enclosing_sym,
                enclosing_type,
                b.decl_byte,
                &b.source,
                depth + 1,
            )?;
            match &found {
                // Same-named twins disagree as well.
                Some((t, _))
                    if normalize_type_name(t) != normalize_type_name(&ty)
                        || pin_of(t).zip(pin_of(&ty)).is_some_and(|(a, b)| a != b) =>
                {
                    return None;
                }
                Some(_) => {}
                None => found = Some((ty, how)),
            }
        }
        found
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_type_source(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        source: &TypeSource,
        depth: u8,
    ) -> Option<(String, String)> {
        if self.too_deep(depth) {
            return None;
        }
        match source {
            TypeSource::Explicit(tr) => {
                Some((self.pinned_type(facts, tr, None), "local".to_string()))
            }
            TypeSource::Constructed(t) => {
                Some((self.pinned_name(facts, t), "inferred new".to_string()))
            }
            TypeSource::CallReturn {
                receiver,
                method,
                arg_count,
            } => {
                let ret = self.resolve_call_return_type(
                    file_path,
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    receiver.as_ref(),
                    method,
                    *arg_count,
                    depth + 1,
                )?;
                Some((ret, format!("inferred via {method}()")))
            }
            TypeSource::FieldAccess { receiver, field } => {
                let dummy_call = CallSite {
                    callee_name: String::new(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                let (base_ty, _) =
                    self.resolve_receiver_type(file_path, facts, &dummy_call, receiver, depth + 1)?;
                let mut field_ty = self.resolve_field_type(&base_ty, field, file_path)?;
                if is_type_param(&field_ty)
                    && let Some(raw) = self
                        .receiver_declared_type(
                            facts,
                            enclosing_sym,
                            enclosing_type,
                            byte_offset,
                            receiver,
                        )
                        .and_then(|raw| self.member_raw(facts, &raw, field))
                {
                    field_ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                }
                Some((field_ty, format!("inferred field .{field}")))
            }
            TypeSource::Alias(other) => self.resolve_ident_type(
                file_path,
                facts,
                enclosing_sym,
                enclosing_type,
                byte_offset,
                other,
                depth + 1,
            ),
            TypeSource::Literal(p) => Some((p.canonical_name().to_string(), "literal".to_string())),
            TypeSource::Opaque => None,
            TypeSource::Branch(inner) => self.resolve_type_source(
                file_path,
                facts,
                enclosing_sym,
                enclosing_type,
                byte_offset,
                inner,
                depth,
            ),
            TypeSource::OneOf(all) => {
                let mut found: Option<(String, String)> = None;
                for s in all.iter().filter(|s| !s.is_null()) {
                    let (ty, how) = self.resolve_type_source(
                        file_path,
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        s,
                        depth + 1,
                    )?;
                    match &found {
                        Some((t, _)) if normalize_type_name(t) != normalize_type_name(&ty) => {
                            return None;
                        }
                        Some(_) => {}
                        None => found = Some((ty, how)),
                    }
                }
                found
            }
            TypeSource::FnParam { fn_type, index } => {
                // shortcut: only aliases the file itself declares are followed.
                let ci = facts.lang.is_case_insensitive();
                let tr = callback_param_via_aliases(facts, fn_type, *index, ci, 0)?;
                Some((self.pinned_type(facts, &tr, None), "param".to_string()))
            }
            TypeSource::Receiver(receiver) => {
                let dummy_call = CallSite {
                    callee_name: String::new(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                self.resolve_receiver_type(file_path, facts, &dummy_call, receiver, depth + 1)
            }
            TypeSource::ElementOf(receiver) => {
                let dummy_call = CallSite {
                    callee_name: String::new(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                if let Some(raw) = self.receiver_declared_type(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    receiver,
                ) {
                    // `foreach (var kv in dict)`: a pair whose `.Key`/`.Value` `resolve_field_type`
                    // reads.
                    if let Some((k, v)) = dictionary_args(&raw) {
                        return Some((format!("KeyValuePair<{k}, {v}>"), "element".to_string()));
                    }
                    // `var l = new List<Foo>()` resolves to `List`; its element is `Foo`.
                    let tr = TypeRef::from_raw(&raw);
                    if tr.unwrapped.is_some() {
                        return Some((self.pinned_type(facts, &tr, None), "element".to_string()));
                    }
                }
                // Collections unwrap to their element (`List<Storage>` -> `Storage`).
                let (ty, _) =
                    self.resolve_receiver_type(file_path, facts, &dummy_call, receiver, depth + 1)?;
                Some((ty, "element".to_string()))
            }
            TypeSource::CallbackParam {
                receiver,
                method,
                arg_count,
                arg_index,
                param_index,
            } => {
                let declared = self.resolve_declared_return_type(
                    file_path,
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    receiver.as_ref(),
                    method,
                    *arg_count,
                    Some((*arg_index, *param_index)),
                    depth + 1,
                );
                // Moq `mock.Setup(r => r.Get(1))` on a `Mock<IRepo<Order>>`: the lambda gets
                // the mocked type, a library's generic the repo never declares.
                let moq = || {
                    let raw = self.receiver_declared_type(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        receiver.as_ref()?,
                    )?;
                    (facts.lang == LangId::CSharp
                        && *arg_index == 0
                        && *param_index == Some(0)
                        && MOQ_LAMBDA_METHODS.contains(&method.as_str()))
                    .then_some(())?;
                    let inner = raw.trim().strip_prefix("Mock<")?.strip_suffix('>')?;
                    Some(inner.trim().to_string())
                };
                let ty = declared.or_else(moq)?;
                let via = if param_index.is_some() {
                    "callback"
                } else {
                    "out"
                };
                Some((ty, format!("{via} of {method}()")))
            }
        }
    }

    /// Return type of `receiver.method(...)`, plus two library-agnostic rules: a generic `T`
    /// comes from the receiver's declared type (`Repo<Storage>.find()` -> `Storage`), and
    /// collection/stream/Optional/LINQ methods that keep the element (`stream()`, `filter`,
    /// `get(0)`, `First()`) pass the receiver's element type on when no definition is found.
    #[allow(clippy::too_many_arguments)]
    fn resolve_call_return_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        depth: u8,
    ) -> Option<String> {
        // C# `Get(1)`, `this.Get(1)`, `base.Get(1)` in a `Repo<Customer>`: the own or inherited
        // method, the base's type arguments filled in, not a same-named one of another class.
        if matches!(
            facts.lang,
            LangId::CSharp | LangId::VisualBasic | LangId::Java
        ) && let Some(own) = enclosing_type
            && match receiver {
                None | Some(ReceiverExpr::This) => true,
                Some(ReceiverExpr::Ident(b)) => {
                    matches!(b.to_ascii_lowercase().as_str(), "base" | "mybase" | "super")
                }
                _ => false,
            }
        {
            // Loads the bases declaring it.
            self.nearest_declaring(own, method, facts);
            if let Some(raw) = self.member_raw_in(facts, own, method, Some(arg_count))
                && let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None)
                && !ty.is_empty()
                && !is_type_param(&ty)
            {
                return Some(ty);
            }
        }
        let ret = self.resolve_declared_return_type(
            file_path,
            facts,
            enclosing_sym,
            enclosing_type,
            byte_offset,
            receiver,
            method,
            arg_count,
            None,
            depth,
        );
        let Some(recv) = receiver else {
            if ret.is_some() {
                return ret;
            }
            // `const make = () => new Repo(); make().save()`: a local arrow's return.
            let factory = enclosing_sym
                .and_then(|i| facts.symbols.get(i))
                .and_then(|s| {
                    let name = format!("{method}()");
                    find_visible_local(&s.locals, &name, byte_offset, false)
                })
                .map(|b| (b.decl_byte, b.source.clone()));
            if let Some((decl, source)) = factory {
                return self
                    .resolve_type_source(
                        file_path,
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        decl,
                        &source,
                        depth + 1,
                    )
                    .map(|(t, _)| t);
            }
            return self.inferred_return(file_path, facts, None, method, depth);
        };
        match ret {
            // A method's own `T` (`T Get<T>(..)`) is not the receiver's type argument.
            Some(t) if is_type_param(&t) && self.method_type_param(facts, method, &t).is_none() => {
                Some(
                    self.receiver_declared_type(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        recv,
                    )
                    .and_then(|raw| self.type_arg_of(facts, &raw, &t))
                    .unwrap_or(t),
                )
            }
            Some(t) => Some(t),
            // NSubstitute `repo.Received(1).Save()` (`static T Received<T>(this T x, int n)`,
            // often imported by a `global using`) is the same mock, unless the repo defines one.
            None if (matches!(facts.lang, LangId::CSharp | LangId::VisualBasic)
                && MOCK_IDENTITY_METHODS.contains(&method))
                || (ELEMENT_PRESERVING_METHODS.contains(&method)
                    && depth <= MAX_RESOLVE_DEPTH
                    && self.is_collection_receiver(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        recv,
                    )) =>
            {
                let dummy = CallSite {
                    callee_name: method.to_string(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                // `var l = new List<Foo>(); l.ToList()`: the element comes from the declared type.
                self.receiver_declared_type(facts, enclosing_sym, enclosing_type, byte_offset, recv)
                    .map(|raw| match map_value(&raw).filter(|_| method == "get") {
                        // `handlers.get(key)` on a `Map<K, V>`: the value.
                        Some(v) => TypeRef::from_raw(&format!("List<{v}>")),
                        None => TypeRef::from_raw(&raw),
                    })
                    .filter(|tr| tr.unwrapped.is_some())
                    .map(|tr| self.pinned_type(facts, &tr, None))
                    .or_else(|| {
                        self.resolve_receiver_type(file_path, facts, &dummy, recv, depth + 1)
                            .map(|(t, _)| t)
                    })
            }
            None => {
                let dummy = CallSite {
                    callee_name: method.to_string(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                let owner = self
                    .resolve_receiver_type(file_path, facts, &dummy, recv, depth + 1)
                    .map(|(t, _)| normalize_type_name(&t))?;
                self.inferred_return(file_path, facts, Some(&owner), method, depth)
            }
        }
    }

    /// The return type of an unannotated TS/JS function (`function useCart() { return
    /// useContext(Cart); }`): its returned expression, resolved where it is returned. The calling
    /// file is searched first, then the loaded ones.
    fn inferred_return(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        owner: Option<&str>,
        method: &str,
        depth: u8,
    ) -> Option<String> {
        if self.too_deep(depth) {
            return None;
        }
        let script = |f: &FileFacts| {
            matches!(
                names::code_lang(&f.path, f.lang),
                LangId::TypeScript | LangId::JavaScript
            )
        };
        if !script(facts) {
            return None;
        }
        let key = (
            file_path.to_path_buf(),
            owner.map(str::to_string),
            method.to_string(),
        );
        if let Some(hit) = self.inferred_returns.get(&key) {
            return hit.clone();
        }
        // Set first: a function returning its own call stays unknown.
        self.inferred_returns.insert(key.clone(), None);
        let cutoffs = self.depth_cutoffs;
        let found = self.inferred_return_uncached(file_path, facts, owner, method, depth);
        if self.depth_cutoffs == cutoffs {
            self.inferred_returns.insert(key, found.clone());
        } else {
            // Cut off by depth here: a shallower call may still resolve it.
            self.inferred_returns.remove(&key);
        }
        found
    }

    fn inferred_return_uncached(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        owner: Option<&str>,
        method: &str,
        depth: u8,
    ) -> Option<String> {
        let script = |f: &FileFacts| {
            matches!(
                names::code_lang(&f.path, f.lang),
                LangId::TypeScript | LangId::JavaScript
            )
        };
        let find = |f: &FileFacts| {
            f.symbols.iter().enumerate().find_map(|(idx, s)| {
                (s.name == method && s.return_type.is_none() && s.owner_type.as_deref() == owner)
                    .then(|| s.locals.iter().find(|l| l.name == RETURN_LOCAL))?
                    .map(|l| (idx, s.owner_type.clone(), l.decl_byte, l.source.clone()))
            })
        };
        let (path, other, (idx, ty, decl, source)) = match find(facts) {
            Some(hit) => (file_path.to_path_buf(), facts.clone(), hit),
            None => {
                let mut paths: Vec<&PathBuf> = self.files.keys().collect();
                paths.sort();
                let (p, hit) = paths.into_iter().find_map(|p| {
                    let f = self.files.get(p).filter(|f| script(f))?;
                    Some((p.clone(), find(f)?))
                })?;
                let f = self.files.get(&p)?.clone();
                (p, f, hit)
            }
        };
        self.resolve_type_source(
            &path,
            &other,
            Some(idx),
            ty.as_deref(),
            decl,
            &source,
            depth + 1,
        )
        .map(|(t, _)| t)
    }

    /// Whether `recv` is known to be a collection, stream, Optional or task (`List<Storage>`,
    /// `Storage[]`, or a chain of element-keeping calls on one), so an element-keeping method
    /// without a definition may pass its element type on. A repo type whose method is merely
    /// not loaded must not.
    fn is_collection_receiver(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        recv: &ReceiverExpr,
    ) -> bool {
        let is_collection = |raw: &str| {
            let tr = TypeRef::from_raw(raw);
            tr.unwrapped.is_some() || raw.trim_end().ends_with("[]") || map_value(raw).is_some()
        };
        // Element-keeping links pass the question to their receiver; walked in a loop, as a
        // fluent chain may run to thousands of links.
        let mut recv = recv;
        while let ReceiverExpr::CallChain {
            receiver, method, ..
        }
        | ReceiverExpr::Lookup {
            receiver, method, ..
        } = recv
            && ELEMENT_PRESERVING_METHODS.contains(&method.as_str())
        {
            let Some(r) = receiver.as_deref() else {
                return false;
            };
            recv = r;
        }
        match recv {
            ReceiverExpr::CallChain { method, .. } | ReceiverExpr::Lookup { method, .. } => {
                let ci = facts.lang.is_case_insensitive();
                std::iter::once(facts)
                    .chain(self.files.values())
                    .flat_map(|f| f.symbols.iter())
                    .filter(|s| eq_name(&s.name, method, ci))
                    .filter_map(|s| s.return_type.as_ref())
                    .any(|tr| is_collection(&tr.raw))
                    // `repo.findById(1).get()` on a library repository: not declared in the repo.
                    || (facts.lang == LangId::Java
                        && LIBRARY_GENERICS
                        .iter()
                        .flat_map(|(_, _, ms)| ms.iter())
                        .any(|(m, ret)| m == method && is_collection(ret)))
            }
            // `xs.Select(x => x.Child)`, read as `xs.Child` (`project_element`): still a
            // collection, of children.
            ReceiverExpr::Field(inner, _)
                if self.is_collection_receiver(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    inner,
                ) =>
            {
                true
            }
            _ => self
                .receiver_declared_type(facts, enclosing_sym, enclosing_type, byte_offset, recv)
                .is_some_and(|raw| is_collection(&raw)),
        }
    }

    /// Declared, unnormalized type of a variable or field receiver (`Repo<Storage>`), for its
    /// generic arguments.
    fn receiver_declared_type(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        recv: &ReceiverExpr,
    ) -> Option<String> {
        let ci = facts.lang.is_case_insensitive();
        let field_raw = |owner: &str, field: &str| {
            std::iter::once(facts)
                .chain(self.files.values())
                .flat_map(|f| f.types.iter())
                .filter(|t| eq_name(&t.name, owner, ci))
                .flat_map(|t| t.fields.iter())
                .find(|f| eq_name(&f.name, field, ci))
                .and_then(|f| f.type_ref.as_ref())
                .map(|tr| tr.raw.clone())
        };
        let name = match recv {
            ReceiverExpr::Ident(n) => n.as_str(),
            // `this.items`, `_context.TodoItems`, `this.ctx.Orders`: follow declared field types.
            ReceiverExpr::FieldChain(parts) if parts.len() >= 2 => {
                let (first, rest) = parts.split_first()?;
                let mut raw = if first == "this" {
                    enclosing_type?.to_string()
                } else {
                    self.receiver_declared_type(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        &ReceiverExpr::Ident(first.clone()),
                    )?
                };
                for part in rest {
                    raw = match (part.as_str(), dictionary_args(&raw)) {
                        ("Keys", Some((k, _))) => format!("IEnumerable<{k}>"),
                        ("Values", Some((_, v))) => format!("IEnumerable<{v}>"),
                        _ => self.member_raw(facts, &raw, part)?,
                    };
                }
                return Some(raw);
            }
            // `n[0]`, `d["k"]`: one level of the indexed receiver's declared type.
            ReceiverExpr::Element(inner) => {
                return self
                    .receiver_declared_type(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        inner,
                    )
                    .and_then(|raw| element_raw(&raw));
            }
            // `new List<Invoice> { inv }`: the type as written.
            ReceiverExpr::Constructed(t) if !t.starts_with('<') => return Some(t.clone()),
            // `client.fetch(Foo.class, n)` of `<T> Optional<T> fetch(Class<T>, String)`.
            ReceiverExpr::Lookup { method, class, .. } if facts.lang == LangId::Java => {
                return std::iter::once(facts)
                    .chain(self.files.values())
                    .flat_map(|f| &f.symbols)
                    .filter(|s| s.name == *method)
                    .find_map(|s| {
                        let t = class_param(s)?;
                        Some(apply_subst(
                            &s.return_type.as_ref()?.raw,
                            &[(t, class.clone())],
                        ))
                    });
            }
            _ => return None,
        };
        let sym = enclosing_sym.and_then(|i| facts.symbols.get(i));
        let declared = |this: &Self, b: &LocalBinding| match &b.source {
            TypeSource::Explicit(tr) => Some(tr.raw.clone()),
            TypeSource::Constructed(t) => Some(t.clone()),
            // `var u = n[0]`; the declaration offset keeps the lookup finite.
            TypeSource::Receiver(r) => {
                this.receiver_declared_type(facts, enclosing_sym, enclosing_type, b.decl_byte, r)
            }
            // `var p = GetSutProvider()`: an own method's declared return type.
            TypeSource::CallReturn {
                receiver: receiver @ (None | Some(ReceiverExpr::This)),
                method,
                ..
            } => facts
                .symbols
                .iter()
                .find(|s| {
                    // Rust and Go: a free function of the file too (`let l = two()`).
                    let free = matches!(facts.lang, LangId::Rust | LangId::Go)
                        && s.owner_type.is_none()
                        && receiver.is_none()
                        && s.kind != SymbolKind::Test;
                    eq_name(&s.name, method, ci)
                        && (s.owner_type.is_some() || free)
                        && (s.owner_type.as_deref() == enclosing_type || free)
                })
                .and_then(|s| s.return_type.as_ref())
                .map(|tr| tr.raw.clone()),
            // `var s = provider.Sut`: the member's type, the receiver's type arguments filled in.
            TypeSource::FieldAccess { receiver, field } => this
                .receiver_declared_type(facts, enclosing_sym, enclosing_type, b.decl_byte, receiver)
                .and_then(|raw| this.member_raw(facts, &raw, field)),
            _ => None,
        };
        if let Some((b, branches)) =
            sym.and_then(|s| local_with_branches(&s.locals, name, byte_offset, ci))
        {
            return b
                .filter(|_| branches.is_empty())
                .and_then(|b| declared(self, b));
        }
        if let Some(sym) = sym
            && let Some(p) = sym.params.iter().find(|p| eq_name(&p.name, name, ci))
        {
            return p.type_ref.as_ref().map(|tr| tr.raw.clone());
        }
        if !facts.lang.fields_need_receiver()
            && let Some(raw) = field_raw(enclosing_type.unwrap_or_default(), name)
                .or_else(|| self.member_raw(facts, enclosing_type?, name))
        {
            return Some(raw);
        }
        let mut outer = enclosing_sym.and_then(|i| enclosing_function(facts, i));
        while let Some(o) = outer {
            let sym = &facts.symbols[o];
            if find_visible_local(&sym.locals, name, byte_offset, ci).is_some() {
                return self.receiver_declared_type(
                    facts,
                    Some(o),
                    sym.owner_type.as_deref(),
                    byte_offset,
                    recv,
                );
            }
            if let Some(p) = sym.params.iter().find(|p| eq_name(&p.name, name, ci)) {
                return p.type_ref.as_ref().map(|tr| tr.raw.clone());
            }
            outer = enclosing_function(facts, o);
        }
        if !facts.lang.fields_need_receiver()
            && let Some(raw) = lexical_outers(facts, enclosing_type.unwrap_or_default())
                .iter()
                .find_map(|o| field_raw(o, name))
        {
            return Some(raw);
        }
        if let Some(b) = facts.top_local(name, byte_offset, ci) {
            return declared(self, b);
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_declared_return_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        // `Some((arg, param))`: the type of a callback's parameter (`param` `None`: of the `out`
        // argument itself) instead of the return type.
        callback: Option<(usize, Option<usize>)>,
        depth: u8,
    ) -> Option<String> {
        if self.too_deep(depth) {
            return None;
        }
        let mut module = None;
        // The twin a pinned receiver type means: only its declarations answer.
        let mut owner_pin: Option<String> = None;
        let target_owner = if let Some(recv) = receiver {
            let dummy = CallSite {
                callee_name: method.to_string(),
                receiver: None,
                args: Vec::new(),
                enclosing_symbol: enclosing_sym,
                enclosing_type: enclosing_type.map(str::to_string),
                line: 0,
                byte_offset,
            };
            let resolved = self
                .resolve_receiver_type(file_path, facts, &dummy, recv, depth + 1)
                .map(|(ty, _)| ty);
            owner_pin = resolved
                .as_deref()
                .and_then(pin_of)
                .filter(|p| !is_marker(p))
                .map(str::to_string);
            let ty = resolved.map(|ty| normalize_type_name(&ty));
            let lowercase = |n: &str| n.starts_with(|c: char| c.is_lowercase());
            // A lowercase import (`storage.New()`) or Rust/C/C++ path (`storage::open()`) names
            // a module: only that module's free functions qualify, never a same-named one
            // elsewhere.
            module = match (&ty, recv) {
                // `ship.New()` of `import ship ".../shipping"` resolved through its alias.
                (Some(t), _) if lowercase(t) => facts
                    .imports
                    .iter()
                    .find(|i| {
                        i.local_name == *t
                            || matches!(recv, ReceiverExpr::Ident(n) if i.local_name == *n)
                    })
                    .map(module_dir_name),
                (None, ReceiverExpr::Ident(n))
                    if lowercase(n)
                        && matches!(facts.lang, LangId::Rust | LangId::C | LangId::Cpp) =>
                {
                    Some(n.clone())
                }
                _ => None,
            };
            ty.filter(|_| module.is_none())
        } else {
            None
        };
        // A callback type is never borrowed by name alone: `u.each(s => ...)` on an unknown `u`
        // must not take the type of some repo `each(cb: (s: Storage) => void)`.
        if callback.is_some() && receiver.is_some() && target_owner.is_none() && module.is_none() {
            return None;
        }
        let lookup = |this: &Self, f: &FileFacts| match module.as_deref() {
            Some(m) if !in_module(&f.path, m) => None,
            _ if owner_pin
                .as_deref()
                .zip(target_owner.as_deref())
                .is_some_and(|(p, o)| !this.may_declare(f, o, p)) =>
            {
                None
            }
            m => find_return_type_in_facts(
                this,
                f,
                target_owner.as_deref(),
                m.is_some(),
                method,
                arg_count,
                callback,
                &[],
                false,
            ),
        };

        // A receiver of unknown type: any same-named method may be meant, so its return type
        // counts only when every loaded definition agrees on it.
        let blind = receiver.is_some() && target_owner.is_none() && module.is_none();
        // Check current file first to avoid unnecessary ripgrep when helper is local.
        if !blind && let Some(ret) = lookup(self, facts) {
            return Some(ret);
        }

        let owner_key = target_owner
            .as_deref()
            .map(|o| {
                owner_pin
                    .as_ref()
                    .map_or_else(|| o.to_string(), |p| format!("{p}.{o}"))
            })
            .or_else(|| module.as_ref().map(|m| format!("mod {m}")))
            .or_else(|| blind.then(|| "?".to_string()));
        let cache_key = (
            owner_key,
            callback.map_or_else(
                || method.to_string(),
                |(a, p)| format!("{method} cb{a}.{p:?}"),
            ),
            arg_count,
        );
        if let Some(cached) = self.return_type_cache.get(&cache_key) {
            self.blind_hits += usize::from(blind && cached.is_some());
            return cached.clone();
        }
        if blind {
            let mut found: Option<String> = None;
            for f in std::iter::once(facts).chain(self.files.values()) {
                let Some(ret) = lookup(self, f) else {
                    continue;
                };
                let ci = f.lang.is_case_insensitive();
                let base = normalize_type_name(&ret);
                // Same-named methods of several types in one file must agree as well.
                let differs = found
                    .as_ref()
                    .is_some_and(|prev| normalize_type_name(prev) != base)
                    || f.symbols
                        .iter()
                        .filter(|s| eq_name(&s.name, method, ci) && s.params.len() == arg_count)
                        .filter_map(|s| s.return_type.as_ref())
                        .map(|tr| normalize_type_name(&qualified_type(f, tr)))
                        .any(|t| !t.is_empty() && t != "void" && t != base);
                if differs {
                    self.return_type_cache.insert(cache_key, None);
                    return None;
                }
                found.get_or_insert(ret);
            }
            if found.is_some() {
                self.blind_hits += 1;
                self.return_type_cache.insert(cache_key, found.clone());
                return found;
            }
        }

        // Check all already-loaded files in memory before touching the filesystem.
        for f in self.files.values() {
            if let Some(ret) = lookup(self, f) {
                self.return_type_cache.insert(cache_key, Some(ret.clone()));
                return Some(ret);
            }
        }

        let candidates = match target_owner.as_deref() {
            Some(owner) if !self.files_by_name.is_empty() => self.files_for_type(owner, facts),
            // `use crate::flags::parse::parse_low_raw`: an imported free function's module file.
            None if receiver.is_none()
                && !self.files_by_name.is_empty()
                && facts.imports.iter().any(|i| i.local_name == method) =>
            {
                self.files_for_type(method, facts)
            }
            _ if self.extra_walks_remaining > 0 => {
                self.extra_walks_remaining -= 1;
                self.search_ident(method, MAX_HELPER_FILES).ok()?.files
            }
            _ => Vec::new(),
        };
        self.load_files_parallel(&candidates);
        for p in &candidates {
            if let Some(f) = self.files.get(p)
                && let Some(ret) = lookup(self, f)
            {
                self.return_type_cache.insert(cache_key, Some(ret.clone()));
                return Some(ret);
            }
        }
        // Not declared on the type itself: an inherited method (`users.find(1)` declared by
        // `BaseService<T, ID>`), its `T` read through the `extends` clause.
        let mut found = match target_owner.as_deref() {
            Some(owner) if callback.is_none() && module.is_none() => {
                self.inherited_return_type(owner, method, arg_count, facts)
            }
            _ => None,
        };
        // A field holding a callable: TS `get!: HandlerInterface<E>`, whose call signatures are
        // the interface's own-named members.
        if found.is_none()
            && let Some(owner) = target_owner.as_deref()
            && let Some(ty) = self.resolve_field_type(owner, method, file_path)
            && let ty = normalize_type_name(&ty)
            && ty != method
        {
            found = self.resolve_declared_return_type(
                file_path,
                facts,
                enclosing_sym,
                enclosing_type,
                byte_offset,
                Some(&ReceiverExpr::Cast(ty.clone())),
                &ty,
                arg_count,
                callback,
                depth + 1,
            );
        }
        self.return_type_cache.insert(cache_key, found.clone());
        found
    }

    /// Return type of `method` declared by an ancestor of `owner`, with the ancestor's type
    /// parameters replaced by the arguments given along the `extends` / `implements` chain.
    /// An ancestor with the right parameter count wins over a nearer one with another count.
    fn inherited_return_type(
        &mut self,
        owner: &str,
        method: &str,
        arg_count: usize,
        hint: &FileFacts,
    ) -> Option<String> {
        self.inherited_walk(owner, method, arg_count, hint, true)
            .or_else(|| self.inherited_walk(owner, method, arg_count, hint, false))
    }

    fn inherited_walk(
        &mut self,
        owner: &str,
        method: &str,
        arg_count: usize,
        hint: &FileFacts,
        strict: bool,
    ) -> Option<String> {
        let mut queue: Vec<(String, Vec<(String, String)>)> = vec![(owner.to_string(), Vec::new())];
        let mut seen: HashSet<String> = HashSet::new();
        let mut steps = 0;
        while !queue.is_empty() && steps < 24 {
            steps += 1;
            let (ty, subst) = queue.remove(0);
            if !seen.insert(ty.clone()) {
                continue;
            }
            let supers = |this: &Self| -> Vec<(String, Vec<String>)> {
                this.files
                    .values()
                    .chain(std::iter::once(hint))
                    .flat_map(|f| f.generics.supers.iter())
                    .filter(|(t, _, _)| *t == ty)
                    .map(|(_, s, a)| (s.clone(), a.clone()))
                    .collect()
            };
            let mut sups = supers(self);
            if sups.is_empty() {
                // The type's own file may not be loaded yet.
                let files = self.files_for_type(&ty, hint);
                self.load_files_parallel(&files);
                sups = supers(self);
            }
            sups.sort();
            sups.dedup();
            for (sup, args) in sups {
                let files = self.files_for_type(&sup, hint);
                self.load_files_parallel(&files);
                let defines = |f: &FileFacts| f.types.iter().any(|t| t.name == sup);
                let in_project = self.files.values().any(defines) || defines(hint);
                // The library's own generic only when the project has no type of that name.
                if !in_project && let Some(ret) = library_return_type(&sup, &args, method, &subst) {
                    return Some(self.pinned_type(hint, &TypeRef::from_raw(&ret), None));
                }
                let params: Vec<String> = self
                    .files
                    .values()
                    .flat_map(|f| f.generics.params.iter())
                    .find(|(t, _)| *t == sup)
                    .map(|(_, ps)| ps.clone())
                    .unwrap_or_default();
                let sub: Vec<(String, String)> = params
                    .into_iter()
                    .zip(args.iter().map(|a| apply_subst(a, &subst)))
                    .collect();
                for f in self.files.values() {
                    if let Some(ret) = find_return_type_in_facts(
                        self,
                        f,
                        Some(&sup),
                        false,
                        method,
                        arg_count,
                        None,
                        &sub,
                        strict,
                    ) {
                        return Some(ret);
                    }
                }
                queue.push((sup, sub));
            }
        }
        None
    }

    /// Whether a loaded file declares `method` on `ty`.
    fn declares_method(&self, hint: &FileFacts, ty: &str, method: &str) -> bool {
        let ci = hint.lang.is_case_insensitive();
        std::iter::once(hint)
            .chain(self.files.values())
            .flat_map(|f| &f.symbols)
            .any(|s| {
                eq_name(&s.name, method, ci)
                    && s.owner_type.as_deref().is_some_and(|o| eq_name(o, ty, ci))
            })
    }

    /// `base.M()`: the nearest class from `sup` up that declares `method` (an override keeps the
    /// call exact), else `sup` itself.
    fn nearest_declaring(&mut self, sup: &str, method: &str, hint: &FileFacts) -> String {
        let ci = hint.lang.is_case_insensitive();
        let mut ty = sup.to_string();
        for _ in 0..8 {
            if self.declares_method(hint, &ty, method) {
                return ty;
            }
            let files = self.files_for_type(&ty, hint);
            self.load_files_parallel(&files);
            if self.declares_method(hint, &ty, method) {
                return ty;
            }
            // A class's first supertype is its base class unless it is an interface.
            let base = std::iter::once(hint)
                .chain(self.files.values())
                .flat_map(|f| &f.types)
                .find(|t| eq_name(&t.name, &ty, ci) && t.kind == TypeKind::Class)
                .and_then(|t| t.supertypes.first())
                .filter(|b| {
                    !std::iter::once(hint)
                        .chain(self.files.values())
                        .flat_map(|f| &f.types)
                        .any(|t| eq_name(&t.name, b, ci) && t.kind == TypeKind::Interface)
                })
                .cloned();
            match base {
                Some(b) => ty = b,
                None => break,
            }
        }
        sup.to_string()
    }

    /// Position of `t` among the type parameters a method named `method` declares itself
    /// (`T Get<T>()`), in any loaded definition of it.
    fn method_type_param(&self, facts: &FileFacts, method: &str, t: &str) -> Option<usize> {
        let ci = facts.lang.is_case_insensitive();
        std::iter::once(facts)
            .chain(self.files.values())
            .flat_map(|f| &f.symbols)
            .filter(|s| eq_name(&s.name, method, ci))
            .find_map(|s| own_type_params(s).iter().position(|p| *p == t))
    }

    /// Type parameters of the generic type `raw` names paired with its arguments
    /// (`SutProvider<Cipher>` -> `[(TSut, Cipher)]`); empty when the type is not loaded.
    fn generic_subst(&self, facts: &FileFacts, raw: &str) -> Vec<(String, String)> {
        let args = generic_args(raw);
        if args.is_empty() {
            return Vec::new();
        }
        let name = normalize_type_name(raw);
        std::iter::once(facts)
            .chain(self.files.values())
            .flat_map(|f| &f.generics.params)
            .find(|(t, ps)| *t == name && ps.len() == args.len())
            .map(|(_, ps)| {
                ps.iter()
                    .cloned()
                    .zip(args.iter().map(|a| a.to_string()))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// The argument `raw` (`Repo<Storage, Long>`) gives type parameter `t`: by position when the
    /// generic type is loaded, else guessed from the parameter's name.
    fn type_arg_of(&self, facts: &FileFacts, raw: &str, t: &str) -> Option<String> {
        let subst = self.generic_subst(facts, raw);
        match subst.iter().find(|(p, _)| p == t) {
            Some((_, a)) => Some(self.pinned_type(facts, &TypeRef::from_raw(a), None))
                .filter(|ty| !ty.is_empty() && !is_type_param(ty)),
            None if subst.is_empty() => pick_generic_arg(raw, t),
            None => None,
        }
    }

    /// Declared type of member `member` of the type `owner_raw` (`SutProvider<Cipher>`), inherited
    /// ones too, with the type parameters along the way replaced by their arguments.
    fn member_raw(&self, facts: &FileFacts, owner_raw: &str, member: &str) -> Option<String> {
        self.member_raw_in(facts, owner_raw, member, None)
    }

    /// `member_raw`, or with `args` the return type of a method taking that many arguments.
    fn member_raw_in(
        &self,
        facts: &FileFacts,
        owner_raw: &str,
        member: &str,
        args: Option<usize>,
    ) -> Option<String> {
        let ci = facts.lang.is_case_insensitive();
        let mut queue = vec![owner_raw.to_string()];
        let mut seen = HashSet::new();
        let mut steps = 0;
        while let Some(raw) = queue.pop() {
            steps += 1;
            let name = normalize_type_name(&raw);
            if steps > 12 || !seen.insert(name.clone()) {
                continue;
            }
            let subst = self.generic_subst(facts, &raw);
            let files = || std::iter::once(facts).chain(self.files.values());
            let found = match args {
                None => files()
                    .flat_map(|f| &f.types)
                    .filter(|t| eq_name(&t.name, &name, ci))
                    .flat_map(|t| &t.fields)
                    .find(|f| eq_name(&f.name, member, ci))
                    .and_then(|f| match (&f.type_ref, &f.init) {
                        (Some(tr), _) => Some(tr.raw.as_str()),
                        // `private s = new Svc<Logger>()`: the created type, arguments included.
                        (None, Some(TypeSource::Constructed(raw))) => Some(raw.as_str()),
                        _ => None,
                    }),
                Some(n) => files()
                    .flat_map(|f| &f.symbols)
                    .filter(|s| {
                        s.owner_type
                            .as_deref()
                            .is_some_and(|o| eq_name(o, &name, ci))
                    })
                    .find(|s| eq_name(&s.name, member, ci) && arity_fits(s, n))
                    .and_then(|s| s.return_type.as_ref())
                    .map(|tr| tr.raw.as_str()),
            };
            if let Some(tr) = found {
                return Some(apply_subst(tr, &subst));
            }
            queue.extend(
                files()
                    .flat_map(|f| &f.generics.supers)
                    .filter(|(t, _, _)| *t == name)
                    .map(|(_, sup, args)| {
                        if args.is_empty() {
                            sup.clone()
                        } else {
                            let args: Vec<String> =
                                args.iter().map(|a| apply_subst(a, &subst)).collect();
                            format!("{sup}<{}>", args.join(", "))
                        }
                    }),
            );
        }
        None
    }

    fn resolve_field_type(
        &mut self,
        owner_type: &str,
        field_name: &str,
        hint_file: &Path,
    ) -> Option<String> {
        if owner_type.starts_with('{') {
            return inline_member_type(owner_type, field_name);
        }
        if let Some(inner) = owner_type
            .strip_prefix("KeyValuePair<")
            .and_then(|r| r.strip_suffix('>'))
            && let [k, v] = split_top_level(inner, ',')[..]
        {
            let part = match field_name {
                "Key" => k,
                "Value" => v,
                _ => return None,
            };
            return Some(TypeRef::from_raw(part).effective_type().to_string());
        }
        let owner = normalize_type_name(owner_type);
        let pin = pin_of(owner_type).filter(|p| !is_marker(p));
        self.resolve_field_type_rec(&owner, pin, field_name, hint_file, 0)
    }

    fn resolve_field_type_rec(
        &mut self,
        owner_type: &str,
        // The twin of `owner_type` meant: other same-named types' fields do not answer.
        pin: Option<&str>,
        field_name: &str,
        hint_file: &Path,
        depth: u8,
    ) -> Option<String> {
        if depth > 3 {
            return None;
        }
        let skip =
            |this: &Self, f: &FileFacts| pin.is_some_and(|p| !this.may_declare(f, owner_type, p));
        let cache_key = match pin {
            Some(p) => (format!("{p}.{owner_type}"), field_name.to_string()),
            None => (owner_type.to_string(), field_name.to_string()),
        };
        if let Some(facts) = self.files.get(hint_file)
            && !skip(self, facts)
            && let Some(hit) = lookup_field_in_facts(self, facts, owner_type, field_name)
        {
            return match hit {
                FieldHit::Typed(t) => Some(t),
                init => self.field_hit(init, hint_file.to_path_buf(), owner_type, cache_key, depth),
            };
        }

        if let Some(cached) = self.field_type_cache.get(&cache_key) {
            return cached.clone();
        }

        // Search already-loaded files in memory first.
        let mut supertypes = Vec::new();
        let mut hit = None;
        for facts in self.files.values() {
            if skip(self, facts) {
                continue;
            }
            let ci = facts.lang.is_case_insensitive();
            if let Some(found) = lookup_field_in_facts(self, facts, owner_type, field_name) {
                hit = Some((found, facts.path.clone()));
                break;
            }
            for td in &facts.types {
                if eq_name(&td.name, owner_type, ci) {
                    for sup in &td.supertypes {
                        let sup = self.pinned_name(facts, sup);
                        if !supertypes.contains(&sup) {
                            supertypes.push(sup);
                        }
                    }
                }
            }
        }
        if let Some((found, path)) = hit {
            return self.field_hit(found, path, owner_type, cache_key, depth);
        }

        let candidates = if !supertypes.is_empty() {
            Vec::new()
        } else if !self.files_by_name.is_empty() {
            match self.files.get(hint_file) {
                Some(from) => self.files_for_type(owner_type, from),
                None => self.files_named(owner_type),
            }
        } else if self.extra_walks_remaining > 0 {
            self.extra_walks_remaining -= 1;
            self.search_ident(owner_type, MAX_HELPER_FILES)
                .map(|s| s.files)
                .unwrap_or_default()
        } else {
            Vec::new()
        };
        self.load_files_parallel(&candidates);
        for p in &candidates {
            let Some(facts) = self.files.get(p).filter(|f| !skip(self, f)) else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            if let Some(found) = lookup_field_in_facts(self, facts, owner_type, field_name) {
                return self.field_hit(found, p.clone(), owner_type, cache_key, depth);
            }
            for td in &facts.types {
                if eq_name(&td.name, owner_type, ci) {
                    for sup in &td.supertypes {
                        let sup = self.pinned_name(facts, sup);
                        if !supertypes.contains(&sup) {
                            supertypes.push(sup);
                        }
                    }
                }
            }
        }

        let found = self.supertype_field(&supertypes, field_name, hint_file, depth);
        self.field_type_cache.insert(cache_key, found.clone());
        found
    }

    /// The type of `field_name` as the first of `supertypes` (pinned names) declaring it has it.
    fn supertype_field(
        &mut self,
        supertypes: &[String],
        field_name: &str,
        hint_file: &Path,
        depth: u8,
    ) -> Option<String> {
        supertypes.iter().find_map(|sup| {
            let pin = pin_of(sup).filter(|p| !is_marker(p));
            let owner = normalize_type_name(sup);
            self.resolve_field_type_rec(&owner, pin, field_name, hint_file, depth + 1)
        })
    }

    /// The type of a found field: declared, or read from its initializer in the declaring class
    /// (once per field; a field initialized from itself, directly or not, stays unknown).
    fn field_hit(
        &mut self,
        hit: FieldHit,
        path: PathBuf,
        owner_type: &str,
        cache_key: (String, String),
        depth: u8,
    ) -> Option<String> {
        let (source, at) = match hit {
            FieldHit::Typed(t) => {
                self.field_type_cache.insert(cache_key, Some(t.clone()));
                return Some(t);
            }
            FieldHit::Init(source, at) => (source, at),
        };
        if let Some(cached) = self.field_type_cache.get(&cache_key) {
            return cached.clone();
        }
        self.field_type_cache.insert(cache_key.clone(), None);
        let facts = self.files.get(&path)?.clone();
        let mut found = self
            .resolve_type_source(&path, &facts, None, Some(owner_type), at, &source, 1)
            .map(|(t, _)| t);
        if found.is_none() {
            // `this.router = options.router` in a subclass assigns the field a supertype declares.
            let ci = facts.lang.is_case_insensitive();
            let sups: Vec<String> = (facts.types.iter())
                .filter(|t| eq_name(&t.name, owner_type, ci))
                .flat_map(|t| t.supertypes.iter().map(|s| self.pinned_name(&facts, s)))
                .collect();
            found = self.supertype_field(&sups, &cache_key.1, &path, depth);
        }
        self.field_type_cache.insert(cache_key, found.clone());
        found
    }

    /// Whether `actual` extends or implements `exp` through types the repo declares.
    fn is_subtype_of(&self, actual: &str, exp: &str) -> bool {
        let target = normalize_type_name(exp);
        // The JDK's collections are its `Collection`s, which the repo does not declare.
        if matches!(target.as_str(), "Collection" | "Iterable")
            && matches!(
                normalize_type_name(actual).as_str(),
                "List"
                    | "Set"
                    | "Queue"
                    | "Deque"
                    | "SortedSet"
                    | "NavigableSet"
                    | "ArrayList"
                    | "LinkedList"
                    | "HashSet"
                    | "LinkedHashSet"
                    | "TreeSet"
                    | "ArrayDeque"
                    | "Collection"
            )
        {
            return true;
        }
        let mut stack = vec![normalize_type_name(actual)];
        let mut seen: HashSet<String> = HashSet::new();
        while let Some(t) = stack.pop() {
            if t == target {
                return true;
            }
            if !seen.insert(t.clone()) || seen.len() > 32 {
                continue;
            }
            for td in self.files.values().flat_map(|f| f.types.iter()) {
                if td.name == t {
                    stack.extend(td.supertypes.iter().map(|s| normalize_type_name(s)));
                }
            }
        }
        false
    }

    /// A mismatch that cannot be judged: one of the types is declared nowhere in the repo and
    /// neither is a plain value type (`String`, `int`), which overloads are told apart by.
    fn is_unrelated_unknown(&self, actual: &str, exp: &str) -> bool {
        let known = |t: &str| {
            let n = normalize_type_name(t);
            self.files
                .values()
                .any(|f| f.types.iter().any(|td| td.name == n))
        };
        let value = |t: &str| {
            let n = normalize_type_name(t);
            canonical_primitive_name(&n).is_some()
                || matches!(
                    n.as_str(),
                    "String"
                        | "Object"
                        | "Boolean"
                        | "Character"
                        | "Number"
                        | "BigDecimal"
                        | "BigInteger"
                        | "Date"
                        | "LocalDate"
                        | "LocalDateTime"
                        | "Instant"
                        | "UUID"
                        | "Class"
                        | "List"
                        | "Map"
                        | "Set"
                        | "Collection"
                        | "Optional"
                )
        };
        !value(actual) && !value(exp) && (!known(actual) || !known(exp))
    }

    fn match_call_args(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        expected: &[String],
        variadic: bool,
    ) -> Option<Confidence> {
        if variadic && !expected.is_empty() {
            if call.args.len() + 1 < expected.len() {
                return None;
            }
        } else if call.args.len() != expected.len() {
            return None;
        }

        let mut all_known = true;
        for (idx, arg) in call.args.iter().enumerate() {
            // `M(b: x)` binds by name; positional expected types cannot judge it.
            if matches!(arg, ArgExpr::Named { .. }) {
                all_known = false;
                continue;
            }
            let exp_idx = if variadic && idx >= expected.len() {
                expected.len() - 1
            } else {
                idx
            };
            let exp = &expected[exp_idx];
            // A declared `Set<String> all` passes the set, not the `String` it holds.
            let wrapper = match arg {
                ArgExpr::Ident(n) => self
                    .receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        &ReceiverExpr::Ident(n.clone()),
                    )
                    .map(|raw| TypeRef::from_raw(&raw))
                    .filter(|t| t.unwrapped.is_some())
                    .map(|t| t.base),
                _ => None,
            };
            match wrapper.or_else(|| self.resolve_arg_type(file_path, facts, call, arg)) {
                Some(actual) => {
                    if !types_compatible(&actual, exp) {
                        if self.is_subtype_of(&actual, exp) {
                            // A subtype is an `exp`: `mockAuth(SimpleGrantedAuthority)` for
                            // `mockAuth(GrantedAuthority...)`.
                        } else if self.is_unrelated_unknown(&actual, exp) {
                            // A type outside the repo: its supertypes are not known.
                            all_known = false;
                        } else {
                            return None;
                        }
                    }
                }
                None => {
                    all_known = false;
                }
            }
        }
        Some(if all_known {
            Confidence::Exact
        } else {
            Confidence::Probable
        })
    }

    /// Whether C# method `def` can take `call`: its arity fits and no argument of known type
    /// is plainly unconvertible to its parameter (`Challenge(props, scheme)` with an
    /// `AuthenticationProperties` against `string`). `recv.Ext(..)` fills the `this` parameter.
    fn cs_def_accepts(call: &CallSite, def: &SymbolDef, arg_types: &[Option<String>]) -> bool {
        let n = call.args.len();
        let ext = def.trait_name.is_some();
        'shift: for shift in 0..=usize::from(ext) {
            if !arity_fits(def, n + shift) {
                continue;
            }
            for (i, arg) in call.args.iter().enumerate() {
                let param = match arg {
                    ArgExpr::Named { name, .. } => {
                        def.params.iter().find(|p| eq_name(&p.name, name, true))
                    }
                    // Positional extras beyond the list land in `params T[] rest`.
                    _ => def
                        .params
                        .get(i + shift)
                        .or_else(|| def.params.last().filter(|p| p.is_variadic)),
                };
                if let Some(param) = param
                    && let Some(actual) = arg_types[i].as_deref()
                    && !cs_param_accepts(param, actual)
                {
                    continue 'shift;
                }
            }
            return true;
        }
        false
    }

    fn resolve_arg_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        arg: &ArgExpr,
    ) -> Option<String> {
        match arg {
            ArgExpr::Literal(p) => Some(p.canonical_name().to_string()),
            ArgExpr::Constructed(t) => Some(self.pinned_name(facts, t)),
            ArgExpr::Ident(name) => self
                .resolve_ident_type(
                    file_path,
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    name,
                    0,
                )
                .map(|(ty, _)| ty),
            ArgExpr::Call {
                receiver,
                method,
                arg_count,
            } => self.resolve_call_return_type(
                file_path,
                facts,
                call.enclosing_symbol,
                call.enclosing_type.as_deref(),
                call.byte_offset,
                receiver.as_deref(),
                method,
                *arg_count,
                0,
            ),
            ArgExpr::Unknown => None,
            ArgExpr::Named { value, .. } => self.resolve_arg_type(file_path, facts, call, value),
        }
    }

    /// Callee labels, repository ones first, and where the repository ones are defined when a
    /// loaded file declares them (no extra walk; see `callee_lookup`).
    /// Outgoing calls of `defs`: all labels (repository ones first), the definitions found for
    /// them, and the labels on repository or other domain types (the rest are calls on builtin
    /// types, trivial names and receivers of unknown type).
    fn collect_outgoing_callees(
        &mut self,
        defs: &[MatchedDef],
    ) -> (Vec<String>, Vec<CalleeDef>, Vec<String>) {
        let mut repo_known = Vec::new();
        let mut domain_other = Vec::new();
        let mut builtin_noise = Vec::new();
        let mut unknown = Vec::new();
        let mut located: Vec<CalleeDef> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        let mut located_calls: HashSet<(String, usize, Option<String>)> = HashSet::new();
        if defs.is_empty() {
            return (repo_known, located, Vec::new());
        }
        let saved_walks = self.extra_walks_remaining;
        self.extra_walks_remaining = 0;

        let mut by_path: HashMap<&PathBuf, Vec<usize>> = HashMap::new();
        let mut ordered_paths: Vec<&PathBuf> = Vec::new();
        for d in defs {
            let entry = by_path.entry(&d.path).or_insert_with(|| {
                ordered_paths.push(&d.path);
                Vec::new()
            });
            entry.push(d.sym_idx);
        }

        for path in ordered_paths {
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            let Some(sym_indices) = by_path.get(path) else {
                continue;
            };
            for call in &facts.calls {
                let Some(encl) = call.enclosing_symbol else {
                    continue;
                };
                if !sym_indices.contains(&encl) {
                    continue;
                }
                // The type whose method a repository call runs; `None` without receiver.
                let mut owner: Option<String> = None;
                // `com.a.Repo` and `com.b.Repo`: the twin the receiver's type names.
                let mut pin: Option<String> = None;
                // A library's type named like a repo type: its methods are not the repo's.
                let mut library = false;
                let (tier, label) = match &call.receiver {
                    Some(recv) => {
                        if let Some((ty, _)) =
                            self.resolve_receiver_type(path, &facts, call, recv, 0)
                        {
                            // A twin's pin picks its callee; the name itself is compared below.
                            let base = normalize_type_name(&ty);
                            let twin_pin = pin_of(&ty)
                                .filter(|p| {
                                    is_marker(p) || self.twin_homes(&base, Some(&facts)).is_some()
                                })
                                .map(str::to_string);
                            let ty = if twin_pin.is_some() { base } else { ty };
                            // `import { Logger } from '@nestjs/common'` beside a repo `Logger`.
                            library = twin_pin.as_deref() == Some(LIBRARY)
                                || (twin_pin.is_none()
                                    && self.names_repo_type(
                                        path,
                                        &facts,
                                        &normalize_type_name(&ty),
                                    ) == Some(false));
                            pin = twin_pin.filter(|p| !is_marker(p));
                            // `items.push(x)` on an `Item[]` is the array's method, not `Item.push`.
                            let on_element = self.files.values().any(|f| {
                                f.symbols.iter().any(|s| {
                                    s.name == call.callee_name
                                        && s.owner_type.as_deref() == Some(ty.as_str())
                                })
                            });
                            let collection = (!on_element
                                && self.is_collection_receiver(
                                    &facts,
                                    call.enclosing_symbol,
                                    call.enclosing_type.as_deref(),
                                    call.byte_offset,
                                    recv,
                                ))
                            .then(|| {
                                self.receiver_declared_type(
                                    &facts,
                                    call.enclosing_symbol,
                                    call.enclosing_type.as_deref(),
                                    call.byte_offset,
                                    recv,
                                )
                                // `svc.ids().includes(x)`: the chained method's declared return.
                                .or_else(|| match recv {
                                    ReceiverExpr::CallChain { method, .. } => {
                                        std::iter::once(&facts)
                                            .chain(self.files.values())
                                            .flat_map(|f| f.symbols.iter())
                                            .filter(|s| s.name == *method)
                                            .filter_map(|s| s.return_type.as_ref())
                                            .map(|tr| tr.raw.clone())
                                            .find(|raw| {
                                                TypeRef::from_raw(raw).unwrapped.is_some()
                                                    || raw.trim_end().ends_with("[]")
                                            })
                                    }
                                    _ => None,
                                })
                            })
                            .flatten();
                            let display_ty = collection.as_deref().unwrap_or(ty.as_str());
                            let locally_imported_type = collection.is_none()
                                && facts.imports.iter().any(|i| {
                                    (i.local_name == ty || i.original_name == ty)
                                        && is_local_import(&i.module_path)
                                });
                            let in_repo = on_element
                                || locally_imported_type
                                || (collection.is_none()
                                    && self
                                        .files
                                        .values()
                                        .any(|f| f.types.iter().any(|t| t.name == ty)));
                            let is_builtin = collection.is_some()
                                || IGNORED_UNIVERSAL_TYPES.contains(&display_ty)
                                || TypeRef::from_raw(display_ty).unwrapped.is_some()
                                || TRIVIAL_CALLEE_NAMES.contains(&call.callee_name.as_str());
                            let tier = if in_repo && !library {
                                0
                            } else if is_builtin {
                                2
                            } else {
                                1
                            };
                            if collection.is_none() {
                                owner = Some(normalize_type_name(&ty));
                            }
                            (tier, format!("{display_ty}.{}()", call.callee_name))
                        } else {
                            (3, format!("?.{}()", call.callee_name))
                        }
                    }
                    None => {
                        let locally_imported = facts.imports.iter().any(|i| {
                            (i.local_name == call.callee_name
                                || i.original_name == call.callee_name)
                                && is_local_import(&i.module_path)
                        });
                        let in_repo = locally_imported
                            || self.files.values().any(|f| {
                                f.symbols.iter().any(|s| s.name == call.callee_name)
                                    || f.types.iter().any(|t| t.name == call.callee_name)
                            });
                        let is_builtin = TRIVIAL_CALLEE_NAMES.contains(&call.callee_name.as_str());
                        let tier = if in_repo {
                            0
                        } else if is_builtin {
                            2
                        } else {
                            1
                        };
                        (tier, format!("{}()", call.callee_name))
                    }
                };
                let first = seen.insert(label.clone());
                // Per argument count: `save("a", 1)` and `save("b")` run different overloads.
                // The receiver's or constructed type's file by its name: a parse, no scan.
                let ty = owner
                    .clone()
                    .or_else(|| call.receiver.is_none().then(|| call.callee_name.clone()));
                if tier <= 1
                    && located.len() < MAX_SHOWN_CALLEES
                    && let Some(ty) = &ty
                {
                    let files = self.files_for_type(ty, &facts);
                    self.load_files_parallel(&files);
                }
                let pkg = pin.filter(|_| tier <= 1);
                if tier <= 1
                    && !library
                    && located.len() < MAX_SHOWN_CALLEES
                    && located_calls.insert((label.clone(), call.args.len(), pkg.clone()))
                {
                    let owner_in = match (&pkg, &owner) {
                        (Some(p), Some(o)) => Some(format!("{p}.{o}")),
                        _ => owner.clone(),
                    };
                    let (hits, candidate) = callees::pick_callee(self.callee_lookup(
                        &facts,
                        call,
                        owner_in.as_deref(),
                        false,
                    ));
                    // A definition this answer prints (recursion included) needs no pointer.
                    let shown = |p: &PathBuf, line: usize| {
                        defs.iter().any(|d| {
                            d.path == *p
                                && d.def.span.start_line <= line
                                && line <= d.def.span.end_line
                        })
                    };
                    for h in hits {
                        let path = self.rel_path(&h.path);
                        // By name too: Lombok's `@Data` puts every generated setter on one line.
                        let listed = located.iter().any(|c| {
                            c.path == path && c.start_line == h.span.start_line && c.name == h.name
                        });
                        if !shown(&h.path, h.span.start_line) && !listed {
                            located.push(CalleeDef {
                                name: h.name,
                                path,
                                start_line: h.span.start_line,
                                end_line: h.span.end_line,
                                signature: h.signature,
                                line: call.line,
                                candidate,
                                outside_diff: None,
                                callee: label.clone(),
                            });
                        }
                    }
                }
                if first {
                    match tier {
                        0 => repo_known.push(label),
                        1 => domain_other.push(label),
                        2 => builtin_noise.push(label),
                        _ => unknown.push(label),
                    }
                }
            }
        }

        self.extra_walks_remaining = saved_walks;
        let domain = repo_known.iter().chain(&domain_other).cloned().collect();
        repo_known.extend(domain_other);
        repo_known.extend(builtin_noise);
        repo_known.extend(unknown);
        (repo_known, located, domain)
    }

    fn collect_type_usages(&self, candidates: &[PathBuf], ident: &str) -> Vec<MatchedCall> {
        let mut usages: Vec<MatchedCall> = Vec::new();
        let mut seen: HashSet<(PathBuf, usize)> = HashSet::new();
        let def_files: Vec<&Path> = self
            .files
            .iter()
            .filter(|(_, f)| {
                let ci = f.lang.is_case_insensitive();
                f.types.iter().any(|t| eq_name(&t.name, ident, ci))
            })
            .map(|(p, _)| p.as_path())
            .collect();

        for path in candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            let src = self.sources.get(path).map(String::as_str).unwrap_or("");
            let ci = facts.lang.is_case_insensitive();
            // `progress.Model` is another package's `Model` unless the queried one lives there.
            let mentions = |tr: &TypeRef, names: &[&str]| {
                type_ref_mentions(tr, names, ci)
                    && type_package(&qualified_type(facts, tr))
                        .is_none_or(|pkg| def_files.iter().any(|p| self.in_package(p, pkg)))
            };

            let mut local_names: Vec<&str> = vec![ident];
            for imp in &facts.imports {
                if eq_name(&imp.original_name, ident, ci)
                    && !local_names.iter().any(|n| eq_name(n, &imp.local_name, ci))
                {
                    local_names.push(imp.local_name.as_str());
                }
            }

            // 1. Supertypes (`implements` / `extends`)
            for td in &facts.types {
                if eq_name(&td.name, ident, ci) {
                    continue;
                }
                if td
                    .supertypes
                    .iter()
                    .any(|s| local_names.iter().any(|n| eq_name(s, n, ci)))
                {
                    let line = find_token_line_in_span(
                        src,
                        td.span.start_line,
                        td.span.end_line.min(td.span.start_line + 8),
                        &local_names,
                        ci,
                    )
                    .unwrap_or(td.span.start_line);
                    if seen.insert((path.clone(), line)) {
                        usages.push(MatchedCall {
                            path: path.clone(),
                            line,
                            enclosing: td.name.clone(),
                            confidence: Confidence::Exact,
                            reason: "implements".to_string(),
                            snippet: line_snippet_1based(src, line),
                            sort_rank: 0,
                            arity: None,
                        });
                    }
                }

                // 2. Fields / injected dependencies
                for f in &td.fields {
                    if let Some(tr) = &f.type_ref
                        && mentions(tr, &local_names)
                    {
                        let line = find_token_line_in_span(
                            src,
                            f.span.start_line,
                            f.span.end_line,
                            &local_names,
                            ci,
                        )
                        .unwrap_or(f.span.start_line);
                        if seen.insert((path.clone(), line)) {
                            usages.push(MatchedCall {
                                path: path.clone(),
                                line,
                                enclosing: td.name.clone(),
                                confidence: Confidence::Exact,
                                reason: "field".to_string(),
                                snippet: line_snippet_1based(src, line),
                                sort_rank: 1,
                                arity: None,
                            });
                        }
                    }
                }
            }

            // 3. Function/method parameters, return types, and local bindings
            for sym in &facts.symbols {
                let enclosing = match &sym.owner_type {
                    Some(o) => format!("{o}.{}", sym.name),
                    None => sym.name.clone(),
                };
                let is_own_method = sym
                    .owner_type
                    .as_deref()
                    .is_some_and(|o| eq_name(o, ident, ci));

                if !is_own_method {
                    let in_params = sym.params.iter().any(|p| {
                        p.type_ref
                            .as_ref()
                            .is_some_and(|tr| mentions(tr, &local_names))
                    });
                    let in_ret = sym
                        .return_type
                        .as_ref()
                        .is_some_and(|tr| mentions(tr, &local_names));
                    if let Some(reason) = match (in_params, in_ret) {
                        (true, true) => Some("param, return"),
                        (true, false) => Some("param"),
                        (false, true) => Some("return"),
                        (false, false) => None,
                    } {
                        let line = find_token_line_in_span(
                            src,
                            sym.span.start_line,
                            sym.span.end_line.min(sym.span.start_line + 12),
                            &local_names,
                            ci,
                        )
                        .unwrap_or(sym.span.start_line);
                        if seen.insert((path.clone(), line)) {
                            usages.push(MatchedCall {
                                path: path.clone(),
                                line,
                                enclosing: enclosing.clone(),
                                confidence: Confidence::Exact,
                                reason: reason.to_string(),
                                snippet: line_snippet_1based(src, line),
                                sort_rank: 2,
                                arity: None,
                            });
                        }
                    }
                }

                // 4a. Local bindings
                for loc in &sym.locals {
                    let match_kind = match &loc.source {
                        TypeSource::Explicit(tr) if mentions(tr, &local_names) => Some("local"),
                        TypeSource::Constructed(t)
                            if local_names
                                .iter()
                                .any(|n| eq_name(&normalize_type_name(t), n, ci)) =>
                        {
                            Some("new")
                        }
                        _ => None,
                    };
                    if let Some(kind) = match_kind {
                        let line = line_from_byte(src, loc.decl_byte);
                        if seen.insert((path.clone(), line)) {
                            usages.push(MatchedCall {
                                path: path.clone(),
                                line,
                                enclosing: enclosing.clone(),
                                confidence: Confidence::Exact,
                                reason: kind.to_string(),
                                snippet: line_snippet_1based(src, line),
                                sort_rank: 3,
                                arity: None,
                            });
                        }
                    }
                }
            }

            // 4b. Static calls & constructor invocations
            for call in &facts.calls {
                let reason = match &call.receiver {
                    Some(ReceiverExpr::Constructed(t))
                        if local_names.iter().any(|n| eq_name(&normalize_type_name(t), n, ci)) =>
                    {
                        Some("new")
                    }
                    Some(ReceiverExpr::Ident(t))
                        if local_names.iter().any(|n| eq_name(&normalize_type_name(t), n, ci)) =>
                    {
                        Some("static")
                    }
                    _ if local_names.iter().any(|n| eq_name(&call.callee_name, n, ci)) => {
                        if facts.lang == LangId::Sql {
                            Some("ref")
                        } else {
                            Some("new")
                        }
                    }
                    _ if call.args.iter().any(|a| {
                        matches!(a, ArgExpr::Constructed(t) if local_names.iter().any(|n| eq_name(&normalize_type_name(t), n, ci)))
                    }) =>
                    {
                        Some("new")
                    }
                    _ => None,
                };
                let Some(kind) = reason else {
                    continue;
                };
                if seen.insert((path.clone(), call.line)) {
                    let enclosing = enclosing_label(facts, call);
                    usages.push(MatchedCall {
                        path: path.clone(),
                        line: call.line,
                        enclosing,
                        confidence: Confidence::Exact,
                        reason: kind.to_string(),
                        snippet: self.call_snippet(path, call.byte_offset, call.line),
                        sort_rank: 3,
                        arity: None,
                    });
                }
            }
        }

        usages.sort_by(|a, b| {
            let a_test = is_non_prod_path(Path::new(&self.rel_path(&a.path)));
            let b_test = is_non_prod_path(Path::new(&self.rel_path(&b.path)));
            a_test
                .cmp(&b_test)
                .then_with(|| a.sort_rank.cmp(&b.sort_rank))
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.line.cmp(&b.line))
        });

        usages
    }

    fn suggest_similar_names(&mut self, ident: &str) -> Vec<String> {
        if ident.len() < 2 {
            return Vec::new();
        }
        let exts = all_extensions();
        let pat = format!(r"(?i-u){}", regex_escape(ident));
        let Ok(scan) = find_candidate_files(&self.root, &pat, &exts, 30) else {
            return Vec::new();
        };
        let paths = scan.files;
        self.load_files_parallel(&paths);

        let lower_q = ident.to_lowercase();
        let mut ranked: Vec<(u8, String)> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();

        for p in &paths {
            let Some(facts) = self.files.get(p) else {
                continue;
            };
            if facts.lang == LangId::Markdown {
                continue; // headings are prose, not names worth suggesting
            }
            let names = facts
                .types
                .iter()
                .map(|t| t.name.as_str())
                .chain(facts.symbols.iter().map(|s| s.name.as_str()));
            for name in names {
                if name.len() < 2 {
                    continue;
                }
                let lower_n = name.to_lowercase();
                let rank = if lower_n == lower_q {
                    0
                } else if lower_n.starts_with(&lower_q) {
                    1
                } else if lower_n.contains(&lower_q)
                    || (lower_n.len() >= 4 && lower_q.contains(&lower_n))
                {
                    2
                } else {
                    continue;
                };
                if seen.insert(name.to_string()) {
                    ranked.push((rank, name.to_string()));
                }
            }
        }

        ranked.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        if ranked.is_empty() && ident.len() >= 4 {
            let prefix_len = ident.len().min(4);
            let prefix = ident.chars().take(prefix_len).collect::<String>();
            if prefix.is_ascii() {
                let prefix_pat = format!(r"(?i-u){}", regex_escape(&prefix));
                if let Ok(mut p_scan) = find_candidate_files(&self.root, &prefix_pat, &exts, 400) {
                    // Common words (`Flyway`, `auth`) hit hundreds of files; the defining one is
                    // usually named after the word, so parse those first.
                    p_scan.files.sort_by_key(|f| {
                        let stem = f.file_stem().and_then(|s| s.to_str()).unwrap_or("");
                        !stem.to_lowercase().contains(&prefix.to_lowercase())
                    });
                    p_scan.files.truncate(60);
                    self.load_files_parallel(&p_scan.files);
                    let max_dist = if ident.len() <= 8 { 2 } else { 3 };
                    let mut fuzzy: Vec<(usize, String)> = Vec::new();
                    for p in &p_scan.files {
                        let Some(facts) = self.files.get(p) else {
                            continue;
                        };
                        if facts.lang == LangId::Markdown {
                            continue; // headings are prose, not names worth suggesting
                        }
                        let names = facts
                            .types
                            .iter()
                            .map(|t| t.name.as_str())
                            .chain(facts.symbols.iter().map(|s| s.name.as_str()));
                        for name in names {
                            if name.len() < 3 || !seen.insert(name.to_string()) {
                                continue;
                            }
                            // Distance 0 is otherwise impossible here: exact and substring
                            // matches were handled above.
                            let dist = if shares_name_token(&lower_q, name) {
                                0
                            } else {
                                levenshtein(&lower_q, &name.to_lowercase())
                            };
                            if dist <= max_dist {
                                fuzzy.push((dist, name.to_string()));
                            }
                        }
                    }
                    fuzzy.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
                    return fuzzy.into_iter().take(8).map(|(_, n)| n).collect();
                }
            }
        }
        ranked.into_iter().take(8).map(|(_, n)| n).collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn build_result(
        &self,
        raw_query: &str,
        symbol_label: &str,
        defs: &[MatchedDef],
        type_defs: &[(PathBuf, TypeDef)],
        calls: &[MatchedCall],
        filtered_out: usize,
        callees: &[String],
        suggestions: &[String],
        max_results: usize,
        include_source: bool,
        result_kind: ResultKind,
    ) -> ExploreResult {
        let is_type_query = result_kind == ResultKind::TypeUsages;
        let mut total_lines = 0usize;
        let (mut defs, mut type_defs, mut calls) =
            (defs.to_vec(), type_defs.to_vec(), calls.to_vec());
        if let Some(pref) = &self.prefer_path {
            defs.sort_by_key(|d| d.path != *pref);
            type_defs.sort_by_key(|(p, _)| p != pref);
            // Past the same file, nearer directories go first (stable within a rank), so the
            // `max_results` cut and impact's per-hop expansion keep the callers nearest the hint.
            // Confidence and usage rank still come first: a near weak match must not push out
            // a far exact one.
            calls.sort_by_cached_key(|c| {
                let shared = pref
                    .components()
                    .zip(c.path.components())
                    .take_while(|(a, b)| a == b)
                    .count();
                (
                    c.path != *pref,
                    c.confidence,
                    c.sort_rank,
                    std::cmp::Reverse(shared),
                )
            });
        }

        let mut type_results = Vec::new();
        for (idx, (path, td)) in type_defs.iter().take(max_results).enumerate() {
            let mut source = None;
            let mut source_truncated_lines = 0usize;
            let want_type_src = include_source && (is_type_query || defs.is_empty());
            if want_type_src
                && idx < 2
                && total_lines < MAX_TOTAL_SOURCE_LINES
                && let Some(src) = self.sources.get(path)
            {
                let line_cap = if is_type_query {
                    MAX_TYPE_SOURCE_PREVIEW_LINES
                } else {
                    MAX_SOURCE_LINES_PER_DEF
                };
                let start = td.span.start_line;
                let end = td.span.end_line.min(start + line_cap - 1);
                let lines: Vec<&str> = src
                    .lines()
                    .skip(start.saturating_sub(1))
                    .take(end - start + 1)
                    .collect();
                total_lines += lines.len();
                source_truncated_lines = td.span.end_line.saturating_sub(end);
                source = Some(lines.join("\n"));
            }
            type_results.push(TypeResult {
                path: self.rel_path(path),
                name: td.name.clone(),
                kind: type_kind_str(td.kind),
                supertypes: td.supertypes.clone(),
                start_line: td.span.start_line,
                end_line: td.span.end_line,
                source,
                source_truncated_lines,
            });
        }

        let has_type_source = type_results.iter().any(|t| t.source.is_some());
        let mut def_results = Vec::new();
        for (idx, d) in defs.iter().take(max_results).enumerate() {
            let mut source = None;
            let mut truncated = 0usize;
            if include_source
                && !(is_type_query && has_type_source)
                && idx < 5
                && total_lines < MAX_TOTAL_SOURCE_LINES
                && let Some(src) = self.sources.get(&d.path)
            {
                let start = d.def.span.start_line;
                let end = d
                    .def
                    .span
                    .end_line
                    .min(start + MAX_SOURCE_LINES_PER_DEF - 1);
                let lines: Vec<&str> = src
                    .lines()
                    .skip(start.saturating_sub(1))
                    .take(end - start + 1)
                    .collect();
                total_lines += lines.len();
                truncated = d.def.span.end_line.saturating_sub(end);
                source = Some(lines.join("\n"));
            }
            def_results.push(DefResult {
                path: self.rel_path(&d.path),
                name: d.def.name.clone(),
                owner_type: d.def.owner_type.clone(),
                kind: symbol_kind_str(d.def.kind),
                signature: d.def.signature.clone(),
                start_line: d.def.span.start_line,
                end_line: d.def.span.end_line,
                source,
                source_truncated_lines: truncated,
            });
        }

        let at_symbol = format!("@{symbol_label}");
        let to_call_result = |c: &MatchedCall, is_test: bool| CallResult {
            path: self.rel_path(&c.path),
            line: c.line,
            enclosing: c.enclosing.clone(),
            confidence: c.confidence.label(),
            // `@PreAuthorize(..)` is read as a construction (`new`) or a direct call.
            reason: if matches!(c.reason.as_str(), "new" | "direct call")
                && c.snippet.trim_start().starts_with(&at_symbol)
            {
                "annotation".to_string()
            } else {
                c.reason.clone()
            },
            snippet: c.snippet.clone(),
            is_test,
            arity: c.arity,
        };

        let mut prod_calls: Vec<&MatchedCall> = Vec::new();
        let mut test_only_calls: Vec<&MatchedCall> = Vec::new();
        // Each file's test functions, gathered once: thousands of calls in a file of thousands of
        // symbols cost no square.
        let mut tests: HashMap<&Path, Vec<(usize, usize)>> = HashMap::new();
        for c in &calls {
            tests.entry(c.path.as_path()).or_insert_with(|| {
                self.files.get(&c.path).map_or(Vec::new(), |f| {
                    f.symbols
                        .iter()
                        .filter(|s| s.kind == SymbolKind::Test)
                        .map(|s| (s.span.start_line, s.span.end_line))
                        .collect()
                })
            });
        }
        let in_test_fn = |c: &MatchedCall| {
            tests
                .get(c.path.as_path())
                .is_some_and(|t| t.iter().any(|&(a, b)| a <= c.line && c.line <= b))
        };
        for c in &calls {
            if is_non_prod_path(Path::new(&self.rel_path(&c.path))) || in_test_fn(c) {
                test_only_calls.push(c);
            } else {
                prod_calls.push(c);
            }
        }

        let (call_results, test_call_results, total_prod_calls, total_test_calls): (
            Vec<CallResult>,
            Vec<CallResult>,
            usize,
            usize,
        ) = if !prod_calls.is_empty() && !test_only_calls.is_empty() {
            let prod_res = prod_calls
                .iter()
                .take(max_results)
                .map(|c| to_call_result(c, false))
                .collect();
            // Rows of unknown receivers do not crowd out the tests' exact ones.
            let test_cap = if prod_calls.iter().all(|c| c.reason == UNKNOWN_RECEIVER) {
                max_results
            } else {
                max_results.min(MAX_TEST_RESULTS)
            };
            let test_res = test_only_calls
                .iter()
                .take(test_cap)
                .map(|c| to_call_result(c, true))
                .collect();
            (prod_res, test_res, prod_calls.len(), test_only_calls.len())
        } else {
            let all_tests = prod_calls.is_empty() && !test_only_calls.is_empty();
            let main_res = calls
                .iter()
                .take(max_results)
                .map(|c| to_call_result(c, all_tests))
                .collect();
            (main_res, Vec::new(), calls.len(), 0)
        };

        let trunc_defs = if is_type_query {
            type_defs.len().saturating_sub(type_results.len())
        } else {
            (defs.len() + type_defs.len()).saturating_sub(type_results.len() + def_results.len())
        };
        let trunc_prod = total_prod_calls.saturating_sub(call_results.len());
        let trunc_test = total_test_calls.saturating_sub(test_call_results.len());
        let term_count = |n: usize| {
            if n > 0 {
                vec![(symbol_label.to_string(), n)]
            } else {
                Vec::new()
            }
        };

        ExploreResult {
            query: raw_query.to_string(),
            symbol: symbol_label.to_string(),
            total_defs: defs.len() + type_defs.len(),
            total_types: type_defs.len(),
            total_calls: calls.len(),
            filtered_out,
            unresolved_out: 0,
            truncated_files: self.truncated_files,
            scope_note: None,
            uses_note: self.resolve_budget_note(),
            types: type_results,
            defs: def_results,
            calls: call_results,
            test_calls: test_call_results,
            callees: callees.to_vec(),
            callee_defs: Vec::new(),
            domain_callees: Vec::new(),
            suggestions: suggestions.to_vec(),
            overload_misses: self
                .overload_misses
                .iter()
                .flatten()
                .map(|c| {
                    let is_test =
                        is_non_prod_path(Path::new(&self.rel_path(&c.path))) || in_test_fn(c);
                    to_call_result(c, is_test)
                })
                .collect(),
            max_results,
            include_source,
            result_kind,
            total_prod_calls,
            total_test_calls,
            filtered_terms: term_count(filtered_out),
            truncated_defs: term_count(trunc_defs),
            truncated_prod_calls: term_count(trunc_prod),
            truncated_test_calls: term_count(trunc_test),
        }
    }
}

/// Languages where a file's own free function shadows same-named ones elsewhere. Not C/C++
/// (headers declare what sources define), nor Kotlin, C#, Swift... (overloads across files).
pub(crate) fn own_function_shadows(lang: LangId) -> bool {
    matches!(
        lang,
        LangId::Rust | LangId::Python | LangId::JavaScript | LangId::TypeScript | LangId::Go
    )
}

fn is_local_import(module_path: &str) -> bool {
    let m = module_path.trim_matches(['"', '\'', '`']);
    m.starts_with("crate::")
        || m.starts_with("super::")
        || m.starts_with("self::")
        || m.starts_with("./")
        || m.starts_with("../")
        || m.starts_with('.')
}

/// True when a camelCase/snake_case word of `name` (4+ chars) is a prefix of the lowercase query
/// or vice versa: `antivirus` ~ `AntivirServices`, `authentication` ~ `AuthController`.
fn shares_name_token(lower_q: &str, name: &str) -> bool {
    let mut tokens: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut prev_lower = false;
    for c in name.chars() {
        if (!c.is_alphanumeric() || (c.is_uppercase() && prev_lower)) && !cur.is_empty() {
            tokens.push(std::mem::take(&mut cur));
        }
        if c.is_alphanumeric() {
            cur.extend(c.to_lowercase());
        }
        prev_lower = c.is_lowercase();
    }
    tokens.push(cur);
    tokens
        .iter()
        .any(|t| t.len() >= 4 && (lower_q.starts_with(t.as_str()) || t.starts_with(lower_q)))
}

fn levenshtein(a: &str, b: &str) -> usize {
    let a_bytes = a.as_bytes();
    let b_bytes = b.as_bytes();
    let m = a_bytes.len();
    let n = b_bytes.len();
    let mut prev: Vec<usize> = (0..=n).collect();
    let mut curr = vec![0usize; n + 1];
    for i in 1..=m {
        curr[0] = i;
        for j in 1..=n {
            let cost = usize::from(a_bytes[i - 1] != b_bytes[j - 1]);
            curr[j] = (curr[j - 1] + 1).min(prev[j] + 1).min(prev[j - 1] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[n]
}

fn is_zero(v: &usize) -> bool {
    *v == 0
}

pub(crate) fn ident_boundary_pattern(ident: &str) -> String {
    let base = word_pattern(ident);
    // `try (Scope s = ..) { }` closes `s` without writing `close`, so such a file is a candidate.
    if ident == "close" {
        return format!(r"{base}|(?-u)\btry\s*\(");
    }
    base
}

fn line_contains_selector_in_string(line: &str, selector: &str) -> bool {
    if !line.contains(selector) {
        return false;
    }
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if matches!(b, b'\'' | b'"' | b'`') {
            let q = b;
            let start = i + 1;
            i += 1;
            while i < bytes.len() && bytes[i] != q {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            let lit = &line[start..i];
            if contains_selector_token(lit, selector) {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn contains_selector_token(haystack: &str, needle: &str) -> bool {
    let mut offset = 0usize;
    while let Some(rel) = haystack[offset..].find(needle) {
        let start = offset + rel;
        let end = start + needle.len();
        let left_ok = start == 0 || !is_selector_ident_byte(haystack.as_bytes()[start - 1]);
        let right_ok = end == haystack.len() || !is_selector_ident_byte(haystack.as_bytes()[end]);
        if left_ok && right_ok {
            return true;
        }
        offset = start + haystack[start..].chars().next().map_or(1, char::len_utf8);
    }
    false
}

fn is_selector_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

fn eq_name(a: &str, b: &str, ci: bool) -> bool {
    if ci { eq_ignore_case(a, b) } else { a == b }
}

fn set_contains(set: &HashSet<String>, name: &str, ci: bool) -> bool {
    if ci {
        set.iter().any(|s| eq_ignore_case(s, name))
    } else {
        set.contains(name)
    }
}

fn type_ref_mentions(tr: &TypeRef, names: &[&str], ci: bool) -> bool {
    if names.iter().any(|n| {
        eq_name(&tr.base, n, ci) || tr.unwrapped.as_deref().is_some_and(|u| eq_name(u, n, ci))
    }) {
        return true;
    }
    tr.raw
        .split(|c: char| !c.is_alphanumeric() && c != '_' && c != '$')
        .any(|tok| !tok.is_empty() && names.iter().any(|n| eq_name(tok, n, ci)))
}

fn find_token_line_in_span(
    src: &str,
    start_line: usize,
    end_line: usize,
    names: &[&str],
    ci: bool,
) -> Option<usize> {
    let start = start_line.max(1);
    let end = end_line.max(start);
    for (offset, line_txt) in src
        .lines()
        .enumerate()
        .skip(start - 1)
        .take(end - start + 1)
    {
        if line_txt
            .split(|c: char| !c.is_alphanumeric() && c != '_' && c != '$')
            .any(|tok| !tok.is_empty() && names.iter().any(|n| eq_name(tok, n, ci)))
        {
            return Some(offset + 1);
        }
    }
    None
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

fn symbol_kind_str(kind: SymbolKind) -> &'static str {
    match kind {
        SymbolKind::Method => "method",
        SymbolKind::Function => "function",
        SymbolKind::Constructor => "constructor",
        SymbolKind::Test => "test",
        SymbolKind::Variable => "variable",
    }
}

fn find_visible_local<'a>(
    locals: &'a [LocalBinding],
    name: &str,
    byte_offset: usize,
    ci: bool,
) -> Option<&'a LocalBinding> {
    locals
        .iter()
        .filter(|b| {
            eq_name(&b.name, name, ci)
                && b.decl_byte < byte_offset
                && byte_offset <= b.scope_span.end_byte
        })
        .max_by_key(|b| b.decl_byte)
}

/// The binding of `name` visible at `byte_offset` and the conditional reassignments after it
/// (`if (c) x = new B()`, their block closed before the use) that may have replaced its value.
/// `None` when neither exists.
// shortcut: a reassignment later in an enclosing loop also reaches an earlier use; it is not
// collected.
fn local_with_branches<'a>(
    locals: &'a [LocalBinding],
    name: &str,
    byte_offset: usize,
    ci: bool,
) -> Option<(Option<&'a LocalBinding>, Vec<&'a LocalBinding>)> {
    let chosen = find_visible_local(locals, name, byte_offset, ci);
    let after = chosen.map_or(0, |c| c.decl_byte + 1);
    let closed = |b: &LocalBinding| {
        eq_name(&b.name, name, ci) && b.decl_byte >= after && b.scope_span.end_byte < byte_offset
    };
    let branches: Vec<&LocalBinding> = locals
        .iter()
        .filter(|b| matches!(b.source, TypeSource::Branch(_)) && closed(b))
        // One of a variable declared in a block that closed since is another variable's.
        .filter(|b| {
            !locals.iter().any(|d| {
                !matches!(d.source, TypeSource::Branch(_))
                    && closed(d)
                    && d.decl_byte < b.decl_byte
                    && b.decl_byte <= d.scope_span.end_byte
            })
        })
        .collect();
    (chosen.is_some() || !branches.is_empty()).then_some((chosen, branches))
}

/// `callback_param_type`, following aliases of aliases and unions of them:
/// `type H = Handler<E> | Middleware<E>` where each is `(c: Context) => R`.
// shortcut: aliases are looked up in the callee's own file only, to depth 4.
fn callback_param_via_aliases(
    facts: &FileFacts,
    raw: &str,
    idx: usize,
    ci: bool,
    depth: u8,
) -> Option<TypeRef> {
    if let Some(t) = callback_param_type(raw, idx) {
        return Some(t);
    }
    if depth >= 4 {
        return None;
    }
    split_top_level(raw, '|').into_iter().find_map(|part| {
        let name = normalize_type_name(part.trim());
        let (_, value) = facts
            .fn_aliases
            .iter()
            .find(|(n, _)| eq_name(n, &name, ci))?;
        callback_param_via_aliases(facts, value, idx, ci, depth + 1)
    })
}

/// Java: a bare `helper()` inside a nested or inner class (`@Nested class XTest`) that does not
/// declare `helper` calls the one the enclosing class declares.
// shortcut: a supertype of the inner class that also declares it would win in Java, and an
// explicit `this.helper()` is read like the bare call; neither is checked.
fn outer_declaring(facts: &FileFacts, inner: &str, method: &str) -> Option<String> {
    let owns = |t: &str| {
        facts.symbols.iter().any(|s| {
            eq_name(&s.name, method, false) && s.owner_type.as_deref().is_some_and(|o| o == t)
        })
    };
    if owns(inner) {
        return None;
    }
    lexical_outers(facts, inner).into_iter().find(|t| owns(t))
}

/// The function whose body declares symbol `idx` (a method of an anonymous or local class, a
/// nested function): its locals and parameters are in scope there.
fn enclosing_function(facts: &FileFacts, idx: usize) -> Option<usize> {
    let span = facts.symbols.get(idx)?.span;
    facts
        .symbols
        .iter()
        .enumerate()
        .filter(|(i, s)| {
            *i != idx
                && s.kind != SymbolKind::Variable
                && s.span != span
                && s.span.start_byte <= span.start_byte
                && span.end_byte <= s.span.end_byte
        })
        .min_by_key(|(_, s)| s.span.end_byte - s.span.start_byte)
        .map(|(i, _)| i)
}

/// Java: the classes lexically enclosing `inner` in this file, innermost first.
fn lexical_outers(facts: &FileFacts, inner: &str) -> Vec<String> {
    if facts.lang != LangId::Java {
        return Vec::new();
    }
    let Some(span) = facts.types.iter().find(|t| t.name == inner).map(|t| t.span) else {
        return Vec::new();
    };
    let mut outers: Vec<&TypeDef> = facts
        .types
        .iter()
        .filter(|t| {
            t.name != inner
                && t.span.start_byte <= span.start_byte
                && span.end_byte <= t.span.end_byte
        })
        .collect();
    outers.sort_by_key(|t| std::cmp::Reverse(t.span.start_byte));
    outers.into_iter().map(|t| t.name.clone()).collect()
}

/// Return type of a library generic's method with its parameters read as `args`.
fn library_return_type(
    sup: &str,
    args: &[String],
    method: &str,
    outer: &[(String, String)],
) -> Option<String> {
    let (_, params, methods) = LIBRARY_GENERICS
        .iter()
        .find(|(names, _, _)| names.contains(&sup))?;
    let ret = methods.iter().find(|(m, _)| *m == method)?.1;
    let sub: Vec<(String, String)> = params
        .iter()
        .zip(args)
        .map(|(p, a)| ((*p).to_string(), apply_subst(a, outer)))
        .collect();
    Some(apply_subst(ret, &sub))
}

/// Top-level type arguments of `raw` (`Map<K, List<V>>` -> `[K, List<V>]`).
fn generic_args(raw: &str) -> Vec<&str> {
    let raw = raw.trim().trim_end_matches('?');
    match (raw.find('<'), raw.rfind('>')) {
        (Some(a), Some(b)) if a < b => split_top_level(&raw[a + 1..b], ',')
            .into_iter()
            .map(str::trim)
            .collect(),
        _ => Vec::new(),
    }
}

/// Type parameters a method declares itself, read from its signature: `T Get<T>(..)` (C#, TS),
/// `<T> T get(..)` (Java), `fun <T> get(..)` (Kotlin), `Get(Of T)(..)` (VB).
fn own_type_params(sym: &SymbolDef) -> Vec<String> {
    let sig = sym.signature.as_str();
    let name = sym.name.as_str();
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let Some(at) = sig
        .match_indices(name)
        .map(|(i, _)| i)
        .find(|&i| !sig[..i].ends_with(ident) && sig[i + name.len()..].starts_with(['<', '(']))
    else {
        return Vec::new();
    };
    // The text after an opening bracket up to its match.
    let inside = |s: &str, open: char, close: char| -> Option<String> {
        let mut depth = 1;
        for (i, c) in s.char_indices() {
            if c == open {
                depth += 1;
            } else if c == close {
                depth -= 1;
                if depth == 0 {
                    return Some(s[..i].to_string());
                }
            }
        }
        None
    };
    let after = &sig[at + name.len()..];
    let head = &sig[..at];
    let list = if let Some(rest) = after.strip_prefix('<') {
        inside(rest, '<', '>')
    } else if let Some(rest) = after
        .get(..4)
        .filter(|p| p.eq_ignore_ascii_case("(Of "))
        .and_then(|_| after.get(4..))
    {
        inside(rest, '(', ')')
    } else {
        head.char_indices()
            .find(|&(i, c)| c == '<' && (i == 0 || head[..i].ends_with(char::is_whitespace)))
            .and_then(|(i, _)| inside(&head[i + 1..], '<', '>'))
    };
    let Some(list) = list else {
        return Vec::new();
    };
    split_top_level(&list, ',')
        .into_iter()
        .filter_map(|p| {
            let p = p.trim();
            let p = ["in ", "out ", "reified ", "const "]
                .iter()
                .fold(p, |p, k| p.strip_prefix(k).unwrap_or(p));
            let end = p.find(|c: char| !ident(c)).unwrap_or(p.len());
            (end > 0).then(|| p[..end].to_string())
        })
        .collect()
}

/// The type parameter `T` a Java method fixes through a `Class<T>` parameter.
fn class_param(sym: &SymbolDef) -> Option<String> {
    own_type_params(sym).into_iter().find(|t| {
        [format!("Class<{t}>"), format!("Class<? extends {t}>")]
            .iter()
            .any(|c| sym.signature.contains(c))
    })
}

/// `List<T>` with `T` -> `User` gives `List<User>`: whole identifiers only.
fn apply_subst(raw: &str, subst: &[(String, String)]) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        if !word.is_empty() {
            out.push_str(
                subst
                    .iter()
                    .find(|(p, _)| p == word)
                    .map_or(word.as_str(), |(_, a)| a.as_str()),
            );
            word.clear();
        }
    };
    for c in raw.chars() {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out.push(c);
        }
    }
    flush(&mut word, &mut out);
    out
}

fn resolve_import_alias(facts: &FileFacts, name: &str) -> String {
    let norm = normalize_type_name(name);
    let ci = facts.lang.is_case_insensitive();
    for imp in &facts.imports {
        // A whole-module import (Sass `@use 'x' as ns`) keeps its local name.
        if eq_name(&imp.local_name, &norm, ci) && imp.original_name != "*" {
            return imp.original_name.clone();
        }
    }
    norm
}

/// The type of member `name` of an inline object type (`{ app: App; scene?: Scene }`): an inline
/// type again as is, any other one normalized. Methods and index signatures are skipped.
fn inline_member_type(object: &str, name: &str) -> Option<String> {
    let body = object.trim().strip_prefix('{')?.strip_suffix('}')?;
    let mut depth = 0i32;
    let mut start = 0;
    let mut members = Vec::new();
    for (i, c) in body.char_indices() {
        match c {
            '{' | '(' | '[' | '<' => depth += 1,
            '}' | ')' | ']' => depth -= 1,
            // `=>` closes nothing.
            '>' if !body[..i].ends_with('=') => depth -= 1,
            ';' | ',' | '\n' if depth == 0 => {
                members.push(&body[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    members.push(&body[start..]);
    members.into_iter().find_map(|m| {
        let (key, ty) = m.split_once(':')?;
        let key = key
            .trim()
            .trim_start_matches("readonly ")
            .trim_end_matches('?');
        (key == name).then(|| {
            let ty = ty.trim();
            if ty.starts_with('{') {
                ty.to_string()
            } else {
                TypeRef::from_raw(ty).effective_type().to_string()
            }
        })
    })
}

/// A field found by name: its declared type, or its initializer and where that is read.
enum FieldHit {
    Typed(String),
    Init(TypeSource, usize),
}

fn lookup_field_in_facts(
    sess: &QuerySession,
    facts: &FileFacts,
    owner_type: &str,
    field_name: &str,
) -> Option<FieldHit> {
    let ci = facts.lang.is_case_insensitive();
    for td in &facts.types {
        if !eq_name(&td.name, owner_type, ci) {
            continue;
        }
        for f in &td.fields {
            if !eq_name(&f.name, field_name, ci) {
                continue;
            }
            // TS `h: { app: App }`: the inline type itself, its members read by name.
            if let Some(tr) = f.type_ref.as_ref().filter(|t| t.raw.starts_with('{')) {
                return Some(FieldHit::Typed(tr.raw.clone()));
            }
            if let Some(tr) = &f.type_ref {
                return Some(FieldHit::Typed(sess.pinned_type(
                    facts,
                    tr,
                    Some(f.span.start_byte),
                )));
            }
            if let Some(init) = &f.init {
                return Some(FieldHit::Init(init.clone(), f.span.start_byte));
            }
        }
    }
    None
}

/// Bound on nested type resolution (receiver -> local -> call chain -> ...); stream chains like
/// `all.stream().filter(..).forEach(s -> ..)` need about six levels, and each call of a fluent
/// builder chain (`X.builder().a(..).b(..)...build()`) about three.
const MAX_RESOLVE_DEPTH: u8 = 32;

/// The inner receivers of a chain, outermost first, each with the context the resolver asks for
/// it in (a call link names its method as the callee).
fn receiver_spine<'r>(
    call: &CallSite,
    recv: &'r ReceiverExpr,
) -> Vec<(CallSite, &'r ReceiverExpr)> {
    let mut ctx = CallSite {
        callee_name: call.callee_name.clone(),
        receiver: None,
        args: Vec::new(),
        enclosing_symbol: call.enclosing_symbol,
        enclosing_type: call.enclosing_type.clone(),
        line: 0,
        byte_offset: call.byte_offset,
    };
    let mut out = Vec::new();
    let mut cur = recv;
    loop {
        cur = match cur {
            ReceiverExpr::CallChain {
                receiver: Some(r),
                method,
                ..
            }
            | ReceiverExpr::Lookup {
                receiver: Some(r),
                method,
                ..
            } => {
                ctx.callee_name.clone_from(method);
                r
            }
            ReceiverExpr::Field(r, _) | ReceiverExpr::Element(r) => r,
            _ => return out,
        };
        out.push((ctx.clone(), cur));
    }
}

/// Receiver resolutions one query may run; a safety net under the memo for inputs it does not
/// cover, far above what real code needs.
const MAX_RESOLVE_STEPS: usize = 200_000;

/// A plain collection type (`List<Cart>`, `Vec<Cart>`, `list[Cart]`), not a wrapper such as
/// `Optional<Cart>` or `Task<Cart>` whose members are the element's.
fn is_plain_collection(raw: &str) -> bool {
    let tr = TypeRef::from_raw(raw);
    tr.unwrapped.is_some()
        && matches!(
            tr.base.as_str(),
            "List"
                | "IList"
                | "ICollection"
                | "IEnumerable"
                | "HashSet"
                | "ISet"
                | "Set"
                | "Collection"
                | "ArrayList"
                | "LinkedList"
                | "Queue"
                | "Stack"
                | "Deque"
                | "Vec"
                | "VecDeque"
                | "list"
                | "set"
                | "frozenset"
                | "IReadOnlyList"
                | "IReadOnlyCollection"
        )
}

/// The extended type of a C# extension method that every type has: `this object o`, `this T x`.
fn extends_any(t: &str) -> bool {
    is_type_param(t) || matches!(t, "object" | "Object")
}

/// `T`, `E`, `TEntity`: a generic parameter rather than a concrete type.
fn is_type_param(t: &str) -> bool {
    let mut chars = t.chars();
    match (chars.next(), chars.next()) {
        (Some(c), None) => c.is_ascii_uppercase(),
        (Some('T'), Some(c)) => {
            c.is_ascii_uppercase() && t.chars().all(|c| c.is_ascii_alphanumeric())
        }
        _ => false,
    }
}

/// The value type of a map that is no .NET dictionary: TS `Map<K, V>`, Java `HashMap<K, V>`.
fn map_value(raw: &str) -> Option<&str> {
    let raw = raw.trim().trim_end_matches('?');
    let (base, args) = raw.split_once('<')?;
    let map = matches!(
        normalize_type_name(base).as_str(),
        "Map"
            | "ReadonlyMap"
            | "WeakMap"
            | "HashMap"
            | "LinkedHashMap"
            | "TreeMap"
            | "SortedMap"
            | "ConcurrentHashMap"
            | "ConcurrentMap"
            | "MutableMap"
    );
    match split_top_level(args.strip_suffix('>')?, ',').as_slice() {
        [_, v] if map => Some(v.trim()),
        _ => None,
    }
}

/// One indexing step: a dictionary's value, a collection's first type argument or an array's
/// element (`Dictionary<K, List<V>>` -> `List<V>`, `List<List<V>>` -> `List<V>`, `V[]` -> `V`).
fn element_raw(raw: &str) -> Option<String> {
    if let Some((_, v)) = dictionary_args(raw) {
        return Some(v.to_string());
    }
    let raw = raw.trim();
    if let Some(elem) = raw.strip_suffix("[]") {
        return Some(elem.to_string());
    }
    TypeRef::from_raw(raw).unwrapped.as_ref()?;
    let inner = raw.get(raw.find('<')? + 1..raw.rfind('>')?)?;
    split_top_level(inner, ',')
        .first()
        .map(|a| a.trim().to_string())
}

/// The generic argument a type parameter stands for in `raw` (`Repo<Storage, Long>`): values
/// (`V`, `TValue`) are last, everything else (`T`, `K`, `TEntity`) first.
fn pick_generic_arg(raw: &str, param: &str) -> Option<String> {
    let start = raw.find('<')?;
    let end = raw.rfind('>')?;
    let args = split_top_level(raw.get(start + 1..end)?, ',');
    let arg = if matches!(param, "V" | "TValue") {
        args.last()
    } else {
        args.first()
    }?;
    let ty = normalize_type_name(arg);
    (!ty.is_empty() && !is_type_param(&ty)).then_some(ty)
}

/// Go `progress.Model` (an imported package's type) stays qualified as `<package dir>.Model`,
/// so it is not mistaken for a local `Model`; other types resolve to their bare name.
fn qualified_type(facts: &FileFacts, tr: &TypeRef) -> String {
    // A type this file defines under a wrapper's name (`class Result<T>`) is that type itself,
    // not its type argument. shortcut: same file only, a definition elsewhere still unwraps.
    let ci = facts.lang.is_case_insensitive();
    // `Page` / `ResponseEntity` wrap their argument only as Spring's: the project may have its
    // own `Page<T>`, and Spring's is always imported by name.
    let own_wrapper = ["Page", "Slice", "ResponseEntity", "HttpEntity"].contains(&tr.base.as_str())
        && !facts
            .imports
            .iter()
            .any(|i| i.local_name == tr.base && i.module_path.starts_with("org.springframework"));
    let defined_here = tr.unwrapped.is_some()
        && (own_wrapper || facts.types.iter().any(|t| eq_name(&t.name, &tr.base, ci)));
    let effective = if defined_here {
        tr.base.as_str()
    } else {
        tr.effective_type()
    };
    let base = resolve_import_alias(facts, effective);
    if facts.lang != LangId::Go {
        return base;
    }
    let suffix = format!(".{effective}");
    tr.raw
        .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
        .find_map(|tok| tok.strip_suffix(suffix.as_str()))
        .and_then(|q| facts.imports.iter().find(|i| i.local_name == q))
        .map_or(base, |imp| format!("{}.{effective}", module_dir_name(imp)))
}

/// The `package` (Java, Kotlin, Scala, Go) or `namespace` (C#) a source file declares.
fn source_package(src: &str) -> Option<&str> {
    src.lines().take(80).find_map(|l| {
        let l = l.trim_start();
        l.strip_prefix("package ")
            .or_else(|| l.strip_prefix("namespace "))
            // Only the name: `namespace App { public class B ... }` may share its line.
            .map(|n| {
                let n = n.trim_start();
                let end = n
                    .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | '\\')))
                    .unwrap_or(n.len());
                &n[..end]
            })
            .filter(|n| !n.is_empty())
    })
}

/// Packages a file opens whole: Java `import a.b.*;`, Scala `import a.b._`, Kotlin `import
/// a.b.*`, C# `using A.B;` (the extractors record only single-type and aliased imports).
fn wildcard_imports(src: &str) -> Vec<&str> {
    src.lines()
        .take(200)
        .flat_map(|l| l.split(';'))
        .filter_map(|l| {
            let l = l.trim();
            if let Some(rest) = l.strip_prefix("import ") {
                let rest = rest.trim_start_matches("static ").trim();
                rest.strip_suffix(".*").or_else(|| rest.strip_suffix("._"))
            } else {
                l.strip_prefix("using ")
                    .filter(|r| !r.contains(['=', ' ', '(']))
            }
        })
        .collect()
}

/// Moq methods whose first argument is a lambda over the mocked type.
const MOQ_LAMBDA_METHODS: &[&str] = &[
    "Setup",
    "SetupGet",
    "SetupSet",
    "SetupSequence",
    "Verify",
    "VerifyGet",
    "VerifySet",
];

/// The package dir of a type qualified by [`qualified_type`] (`progress` in `progress.Model`).
fn type_package(ty: &str) -> Option<&str> {
    ty.rsplit_once('.')
        .map(|(pkg, _)| pkg)
        .filter(|p| !p.is_empty())
}

/// Directory or file stem a module import lives in: the last segment of `"github.com/x/storage"`.
fn module_dir_name(import: &Import) -> String {
    let path = import
        .module_path
        .trim_matches(|c| c == '"' || c == '\'' || c == '`');
    path.rsplit(['/', '\\', ':', '.'])
        .find(|seg| !seg.is_empty())
        .unwrap_or(&import.local_name)
        .to_string()
}

/// Receiver of a member access from the source text before its `.`: `s`, `this.a.b`,
/// `$this`, `get()`, `repo.find(1)`, `items[0]`, `x!`.
fn text_receiver(head: &str) -> Option<ReceiverExpr> {
    let is_ident = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let head = head.trim_end_matches('!');
    if let Some(inner) = head.strip_suffix(']') {
        let open = matching_open(inner, '[', ']')?;
        return text_receiver(&inner[..open]);
    }
    if let Some(inner) = head.strip_suffix(')') {
        let open = matching_open(inner, '(', ')')?;
        let args = &inner[open + 1..];
        let before = &inner[..open];
        let name_start = before.trim_end_matches(is_ident).len();
        let method = &before[name_start..];
        if method.is_empty() || method.starts_with(|c: char| c.is_ascii_digit()) {
            return None;
        }
        let rest = &before[..name_start];
        let receiver = match rest
            .strip_suffix("?.")
            .or_else(|| rest.strip_suffix('.'))
            .or_else(|| rest.strip_suffix("->"))
        {
            Some(r) => Some(Arc::new(text_receiver(r)?)),
            None if rest.ends_with(is_ident) => return None,
            None => None,
        };
        let mut depth = 0i32;
        let commas = args
            .chars()
            .filter(|c| {
                match c {
                    '(' | '[' | '{' | '<' => depth += 1,
                    ')' | ']' | '}' | '>' => depth -= 1,
                    _ => {}
                }
                *c == ',' && depth == 0
            })
            .count();
        let arg_count = if args.trim().is_empty() {
            0
        } else {
            commas + 1
        };
        return Some(ReceiverExpr::CallChain {
            receiver,
            method: method.to_string(),
            arg_count,
        });
    }
    let start = head
        .trim_end_matches(|c: char| is_ident(c) || c == '.')
        .len();
    let text = &head[start..];
    if text.is_empty() || head[..start].ends_with([')', ']', '>', '?', '!']) {
        return None;
    }
    let parts: Vec<String> = text
        .split('.')
        .map(|p| p.trim_start_matches('$').to_string())
        .collect();
    if parts
        .iter()
        .any(|p| p.is_empty() || p.starts_with(|c: char| c.is_ascii_digit()))
    {
        return None;
    }
    Some(match parts.as_slice() {
        [one] if matches!(one.as_str(), "this" | "self" | "Me") => ReceiverExpr::This,
        [one] => ReceiverExpr::Ident(one.clone()),
        _ => ReceiverExpr::FieldChain(parts),
    })
}

/// `./a/../b.ts` taken from the directory of `from`.
fn join_relative(from: &Path, rel: &str) -> PathBuf {
    let mut target = from.parent().map(Path::to_path_buf).unwrap_or_default();
    for seg in rel.split('/') {
        match seg {
            "." | "" => {}
            ".." => {
                target.pop();
            }
            s => target.push(s),
        }
    }
    target
}

/// The templates a `.ts` file's `templateUrl`s name, each with its class: a decorator's class is
/// the first one declared after it.
fn template_urls(ts: &Path, src: &str) -> Vec<(PathBuf, String)> {
    let mut out = Vec::new();
    for (at, key) in src.match_indices("templateUrl") {
        let Some(rest) = src[at + key.len()..].trim_start().strip_prefix(':') else {
            continue;
        };
        let rest = rest.trim_start();
        let Some(q) = rest
            .chars()
            .next()
            .filter(|c| matches!(c, '\'' | '"' | '`'))
        else {
            continue;
        };
        let Some(end) = rest[1..].find(q).map(|e| e + 1) else {
            continue;
        };
        let template = join_relative(ts, &rest[1..end]);
        let after = &rest[end..];
        let class = after.match_indices("class ").find_map(|(i, _)| {
            // `export default class X`, `}) class X`; not `// the class below`.
            let line = after[..i].rsplit('\n').next().unwrap_or_default();
            let word_start = (line.split_whitespace())
                .all(|w| matches!(w, "export" | "default" | "abstract") || w.ends_with(')'));
            let name: String = after[i + 6..]
                .trim_start()
                .chars()
                .take_while(|c| c.is_alphanumeric() || matches!(c, '_' | '$'))
                .collect();
            (word_start && !name.is_empty()).then_some(name)
        });
        out.extend(class.map(|c| (template, c)));
    }
    out
}

/// Lowercase name without `.`, `_`, `-`, so `repo_service`, `repo.service` and `RepoService`
/// compare equal.
fn flat_name(s: &str) -> String {
    s.chars()
        .filter(|c| !matches!(c, '.' | '_' | '-'))
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

/// Whether `src[from..to]` declares `name` through destructuring (`const { name } = ...`,
/// `let [a, name] = ...`), which the extractors do not record as typed locals.
fn destructures(src: &str, from: usize, to: usize, name: &str) -> bool {
    let Some(body) = src.get(from..to) else {
        return false;
    };
    let is_ident = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    ["const", "let", "var"].iter().any(|kw| {
        body.match_indices(kw).any(|(i, _)| {
            if body[..i].ends_with(is_ident) {
                return false;
            }
            let rest = body[i + kw.len()..].trim_start();
            let (inner, end) = match (rest.strip_prefix('{'), rest.strip_prefix('[')) {
                (Some(r), _) => (r, '}'),
                (_, Some(r)) => (r, ']'),
                _ => return false,
            };
            // `{ key: bound = default }` binds `bound`; nested patterns keep their innermost name.
            inner.split(end).next().is_some_and(|pat| {
                pat.split(',').any(|item| {
                    let bound = item.rsplit(':').next().unwrap_or(item);
                    let bound = bound.split('=').next().unwrap_or(bound);
                    bound.trim_matches(|c: char| !is_ident(c)) == name
                })
            })
        })
    })
}

/// Type of the object initializer `new T { ..., ` that `before` ends inside of, when the member
/// is assigned there (`{ Title = ` or `, Title = `); collection initializers have no `=`.
fn initializer_type(before: &str, after: &str) -> Option<String> {
    let assigned = after.trim_start().strip_prefix('=');
    if !before.trim_end().ends_with(['{', ',']) || assigned.is_none_or(|a| a.starts_with('=')) {
        return None;
    }
    let open = matching_open(before, '{', '}')?;
    let mut pre = before[..open].trim_end();
    if let Some(inner) = pre.strip_suffix(')') {
        pre = inner[..matching_open(inner, '(', ')')?].trim_end();
    }
    // Type args may contain spaces (`Dictionary<string, int>`), so skip them as one group.
    let name_end = match pre.strip_suffix('>') {
        Some(inner) => matching_open(inner, '<', '>')?,
        None => pre.len(),
    };
    let ty_start = pre[..name_end]
        .trim_end_matches(|c: char| c.is_alphanumeric() || matches!(c, '_' | '.'))
        .len();
    let ty = &pre[ty_start..];
    let new_kw = pre[..ty_start].trim_end();
    let is_new = new_kw
        .strip_suffix("new")
        .is_some_and(|b| !b.ends_with(|c: char| c.is_alphanumeric() || c == '_'));
    (!ty.is_empty() && is_new).then(|| normalize_type_name(ty))
}

/// Byte index of the bracket opening the group that ends `s` (the closer already stripped).
fn matching_open(s: &str, open: char, close: char) -> Option<usize> {
    let mut depth = 0usize;
    for (i, c) in s.char_indices().rev() {
        if c == close {
            depth += 1;
        } else if c == open {
            if depth == 0 {
                return Some(i);
            }
            depth -= 1;
        }
    }
    None
}

/// `Storage.save` for a call inside it; the type for a decorator or field initializer.
fn enclosing_label(facts: &FileFacts, call: &CallSite) -> String {
    call.enclosing_symbol
        .and_then(|idx| facts.symbols.get(idx))
        .map(|s| match &s.owner_type {
            Some(o) => format!("{o}.{}", s.name),
            None => s.name.clone(),
        })
        .or_else(|| call.enclosing_type.clone())
        .unwrap_or_else(|| "<top-level>".to_string())
}

/// `import * as utils from './utils'`, Go `import "x/storage"`: the import is the module named
/// `owner` itself, not a class imported from a package (`import { ModuleRef } from '@nestjs/core'`).
fn is_module_import(import: &Import, owner: &str) -> bool {
    import.local_name == owner
        && (import.original_name == "*" || module_dir_name(import).eq_ignore_ascii_case(owner))
}

/// Whether `def` accepts `n` arguments (Rust methods list `self` among params).
fn arity_fits(def: &SymbolDef, n: usize) -> bool {
    let params: Vec<_> = def
        .params
        .iter()
        .filter(|p| !matches!(p.name.as_str(), "self" | "&self" | "&mut self" | "mut self"))
        .collect();
    let required = params
        .iter()
        .filter(|p| !p.is_optional && !p.is_variadic)
        .count();
    n >= required && (n <= params.len() || params.last().is_some_and(|p| p.is_variadic))
}

/// `storage` lives in `storage/…` (Go package, Rust `storage/mod.rs`) or `storage.rs`.
fn in_module(path: &Path, module: &str) -> bool {
    let stem = path.file_stem().and_then(|s| s.to_str());
    path.parent()
        .into_iter()
        .flat_map(Path::components)
        .filter_map(|c| c.as_os_str().to_str())
        // A Sass partial `_x.scss` is the module `x`.
        .chain(stem)
        .chain(stem.and_then(|s| s.strip_prefix('_')))
        .any(|seg| seg.eq_ignore_ascii_case(module))
}

#[expect(
    clippy::too_many_arguments,
    reason = "one lookup shared by the callers, each flag a distinct mode"
)]
fn find_return_type_in_facts(
    sess: &QuerySession,
    facts: &FileFacts,
    owner_type: Option<&str>,
    free_only: bool,
    method: &str,
    arg_count: usize,
    callback: Option<(usize, Option<usize>)>,
    // Type parameters of the owner read as the arguments of an inheriting type (`T` -> `User`).
    subst: &[(String, String)],
    // Only a method taking exactly `arg_count` arguments counts (no other-arity fallback).
    strict: bool,
) -> Option<String> {
    let ci = facts.lang.is_case_insensitive();
    // (rank, type): an owner match beats a loose extension match, then the exact arity wins.
    let mut fallback: Option<(u8, String)> = None;
    let mut exact: Option<String> = None;
    for sym in &facts.symbols {
        if !eq_name(&sym.name, method, ci) || (free_only && sym.owner_type.is_some()) {
            continue;
        }
        // C# extension `M(this Ext x, ...)` called as `recv.M(...)` (not `Exts.M(recv, ...)`):
        // the receiver fills `x`, so arguments shift by one.
        let ext = facts.lang == LangId::CSharp
            && sym
                .trait_name
                .as_deref()
                .is_some_and(|t| owner_type.is_none_or(|o| !eq_name(t, o, ci)));
        let this_t = ext && sym.owner_type.as_deref().is_some_and(extends_any);
        let mut loose = false;
        if let Some(owner) = owner_type
            && !sym
                .owner_type
                .as_deref()
                .is_some_and(|o| eq_name(o, owner, ci))
        {
            // `this T` extends every type; a delegate parameter's type may come from an
            // extension of the receiver's interface (`ServiceCollection` -> `IServiceCollection`).
            // Any other extended type must not lend its callback (Moq `mock.Setup(x => ..)`).
            // shortcut: only the `I`-prefixed name is tried, not the receiver's real hierarchy;
            // walk it if extensions of other supertypes matter.
            let of_interface = sym
                .owner_type
                .as_deref()
                .and_then(|o| o.strip_prefix('I'))
                .is_some_and(|o| eq_name(o, owner, ci));
            if !(this_t || (ext && callback.is_some() && of_interface)) {
                continue;
            }
            loose = true;
        }
        let shift = usize::from(ext);
        let ty = match callback {
            None => sym.return_type.clone(),
            Some((a, p)) => arg_param_type(&sym.params, a + shift)
                .as_ref()
                .and_then(|t| match p {
                    Some(p) => {
                        // `h: Handler` with `type Handler = (c: Context) => void` in this file.
                        let raw = facts
                            .fn_aliases
                            .iter()
                            .find(|(n, _)| eq_name(n, &t.base, ci))
                            .map_or(t.raw.as_str(), |(_, v)| v.as_str());
                        callback_param_via_aliases(facts, raw, p, ci, 0)
                    }
                    None => Some(t.clone()),
                }),
        };
        let Some(ret) = ty else {
            continue;
        };
        let ret = if subst.is_empty() {
            ret
        } else {
            TypeRef::from_raw(&apply_subst(&ret.raw, subst))
        };
        // `static T Received<T>(this T x)` returns the receiver's own type.
        let resolved = match owner_type {
            Some(owner) if this_t && sym.owner_type.as_deref() == Some(ret.base.as_str()) => {
                owner.to_string()
            }
            // A fluent `rule(..): this` returns its receiver.
            _ if callback.is_none()
                && matches!(ret.base.as_str(), "this" | "Self" | "static" | "self") =>
            {
                match owner_type.or(sym.owner_type.as_deref()) {
                    Some(o) => o.to_string(),
                    None => continue,
                }
            }
            _ => sess.pinned_type(facts, &ret, Some(sym.span.start_byte)),
        };
        if resolved.is_empty()
            || resolved == "void"
            || ((callback.is_some() || this_t) && is_type_param(&resolved))
        {
            continue;
        }
        let rank = 2 * u8::from(loose) + u8::from(sym.params.len() != arg_count + shift);
        if rank == 0 {
            // shortcut: no argument-type match, so same-arity overloads that disagree on a callback
            // or `out` type (`Pick(int, out Baz)` / `Pick(string, out Foo)`) leave it untyped;
            // return types keep the first match.
            if callback.is_none() {
                return Some(resolved);
            }
            if exact.as_ref().is_some_and(|e| *e != resolved) {
                return None;
            }
            exact = Some(resolved);
        } else if fallback.as_ref().is_none_or(|(r, _)| rank < *r) {
            fallback = Some((rank, resolved));
        }
    }
    exact.or(fallback.filter(|_| !strict).map(|(_, t)| t))
}

/// The declared type of argument `i`: its parameter's, or an element of a trailing rest
/// parameter (TS `...hs: [H<A>, H<B> & M]` by position, `...hs: H[]` any).
fn arg_param_type(params: &[ParamDef], i: usize) -> Option<TypeRef> {
    let last = params.len().checked_sub(1)?;
    let p = params.get(i.min(last))?;
    let raw = p.type_ref.as_ref()?.raw.trim();
    if !p.is_variadic {
        return (i <= last).then(|| p.type_ref.clone())?;
    }
    if let Some(tuple) = raw.strip_prefix('[').and_then(|r| r.strip_suffix(']')) {
        let elem = *split_top_level(tuple, ',').get(i.checked_sub(last)?)?;
        return Some(TypeRef::from_raw(split_top_level(elem, '&').first()?));
    }
    Some(TypeRef::from_raw(raw.strip_suffix("[]").unwrap_or(raw)))
}

fn def_matches_arg_types(sym: &SymbolDef, expected: &[String]) -> bool {
    let variadic = sym.params.last().is_some_and(|p| p.is_variadic);
    if variadic {
        if expected.len() + 1 < sym.params.len() {
            return false;
        }
    } else if sym.params.len() != expected.len() {
        return false;
    }
    for (idx, exp) in expected.iter().enumerate() {
        let p_idx = if variadic && idx >= sym.params.len() {
            sym.params.len() - 1
        } else {
            idx
        };
        // `Collection<String> parts` is asked for as `Collection`.
        if let Some(tr) = &sym.params[p_idx].type_ref
            && !types_compatible(tr.effective_type(), exp)
            && !types_compatible(&tr.base, exp)
        {
            return false;
        }
    }
    true
}

/// The primitive a C# parameter demands (`params int[] xs` takes `int`): only primitive
/// parameters are judged, as user types rarely convert implicitly to `string`/`int`.
fn cs_primitive_param(param: &ParamDef) -> Option<&'static str> {
    let ty = normalize_type_name(param.type_ref.as_ref()?.effective_type());
    let target = if param.is_variadic {
        ty.strip_suffix("[]").unwrap_or(&ty)
    } else {
        &ty
    };
    canonical_primitive_name(&normalize_type_name(target))
}

/// Whether a C# value of `actual` may pass as `param`; among primitives only `string`/`bool`
/// mismatches are judged (numbers widen implicitly).
fn cs_param_accepts(param: &ParamDef, actual: &str) -> bool {
    let Some(p) = cs_primitive_param(param) else {
        return true;
    };
    let a = normalize_type_name(actual);
    match canonical_primitive_name(&a) {
        Some(pa) => pa == p || ![pa, p].iter().any(|t| matches!(*t, "string" | "bool")),
        None => {
            matches!(a.as_str(), "null" | "object" | "Object" | "dynamic" | "var")
                || is_type_param(&a)
        }
    }
}

fn types_compatible(actual: &str, expected: &str) -> bool {
    let a = normalize_type_name(actual);
    let e = normalize_type_name(expected);
    if a == e {
        return true;
    }
    if a == "null" {
        return canonical_primitive_name(&e).is_none();
    }
    if let (Some(ca), Some(ce)) = (canonical_primitive_name(&a), canonical_primitive_name(&e)) {
        return ca == ce;
    }
    false
}

/// Extracts exact type, supertypes/subtypes, producer functions/methods, holder types and their
/// fields of the owner type
/// from Phase 1 files mentioning `owner`.
/// Returns `(exact_types, supertypes, subtypes, extra_tokens)`.
fn collect_owner_context(
    owner_files: &[PathBuf],
    loaded: &BTreeMap<PathBuf, FileFacts>,
    owner: &str,
    queried_symbol: &str,
) -> (
    HashSet<String>,
    HashSet<String>,
    HashSet<String>,
    Vec<String>,
) {
    let mut exact = HashSet::new();
    exact.insert(owner.to_string());
    let mut supers = HashSet::new();
    let mut subs = HashSet::new();

    for path in owner_files {
        let Some(facts) = loaded.get(path) else {
            continue;
        };
        let ci = facts.lang.is_case_insensitive();
        for td in &facts.types {
            if eq_name(&td.name, owner, ci) {
                for sup in &td.supertypes {
                    if !IGNORED_UNIVERSAL_TYPES.contains(&sup.as_str()) {
                        supers.insert(sup.clone());
                    }
                }
            } else if td.supertypes.iter().any(|s| eq_name(s, owner, ci)) {
                subs.insert(td.name.clone());
            }
        }
    }
    supers.remove(owner);
    subs.remove(owner);
    let hierarchy: HashSet<String> = supers.union(&subs).cloned().collect();

    let mut extra_set: HashSet<String> = hierarchy.iter().cloned().collect();

    for path in owner_files {
        let Some(facts) = loaded.get(path) else {
            continue;
        };
        let ci = facts.lang.is_case_insensitive();
        for sym in &facts.symbols {
            if sym
                .owner_type
                .as_deref()
                .is_some_and(|o| eq_name(o, owner, ci))
                || eq_name(&sym.name, queried_symbol, ci)
            {
                continue;
            }
            if GENERIC_PRODUCER_NAMES.contains(&sym.name.as_str()) || sym.name.len() < 3 {
                continue;
            }
            let is_owner = |tr: &TypeRef| {
                let name = resolve_import_alias(facts, tr.effective_type());
                set_contains(&exact, &name, ci) || set_contains(&hierarchy, &name, ci)
            };
            // Producers, and methods handing the owner to a callback (`AddLib(cfg => ...)`).
            if sym.return_type.as_ref().is_some_and(is_owner)
                || sym
                    .params
                    .iter()
                    .filter_map(|p| p.type_ref.as_ref())
                    .any(|t| {
                        (0..4).any(|i| callback_param_type(&t.raw, i).is_some_and(|c| is_owner(&c)))
                    })
            {
                extra_set.insert(sym.name.clone());
            }
        }
        for td in &facts.types {
            if eq_name(&td.name, owner, ci) || IGNORED_UNIVERSAL_TYPES.contains(&td.name.as_str()) {
                continue;
            }
            for f in &td.fields {
                if let Some(tr) = &f.type_ref {
                    let f_ty = resolve_import_alias(facts, tr.effective_type());
                    if set_contains(&exact, &f_ty, ci) || set_contains(&hierarchy, &f_ty, ci) {
                        extra_set.insert(td.name.clone());
                        // `args.sep.into_bytes()` where `args` comes from a helper in another
                        // file: the caller names neither the owner nor the holder type.
                        if f.name.len() >= 3 {
                            extra_set.insert(f.name.clone());
                        }
                        break;
                    }
                }
            }
        }
    }

    extra_set.remove(owner);
    let mut extra_tokens: Vec<String> = extra_set.into_iter().collect();
    extra_tokens.sort();
    (exact, supers, subs, extra_tokens)
}

fn span_within(inner: &Span, outer: &Span) -> bool {
    outer.start_byte <= inner.start_byte && inner.end_byte <= outer.end_byte && inner != outer
}

/// The type lexically enclosing `span` (`Response` around Ruby `Response::Helpers`).
fn enclosing_type<'a>(facts: &'a FileFacts, span: &Span) -> Option<&'a TypeDef> {
    facts
        .types
        .iter()
        .filter(|t| span_within(span, &t.span))
        .min_by_key(|t| t.span.end_byte - t.span.start_byte)
}

/// Enclosing type name of the `name` a bare reference at `at` in `facts` denotes: the one
/// declared in the innermost scope around `at`. `None` when no enclosing scope declares it.
fn denoted_parent(facts: &FileFacts, name: &str, at: &Span, ci: bool) -> Option<String> {
    facts
        .types
        .iter()
        .filter(|t| eq_name(&t.name, name, ci))
        .filter_map(|t| enclosing_type(facts, &t.span))
        .filter(|p| p.span == *at || span_within(at, &p.span))
        .min_by_key(|p| p.span.end_byte - p.span.start_byte)
        .map(|p| p.name.clone())
}

/// True when `name` as seen at `at` in `path` is in the hierarchy only by its name: every linked
/// subtype naming it denotes another, differently nested `name` declared in its own file
/// (`Response::Raw` includes the `Response::Helpers` beside it, so a call in `Request::Helpers`
/// is not one of its calls). Without such evidence the name still counts.
fn shadowed_supertype(
    files: &BTreeMap<PathBuf, FileFacts>,
    path: &Path,
    at: &Span,
    name: &str,
    exact: &HashSet<String>,
    hierarchy: &HashSet<String>,
    ci: bool,
) -> bool {
    let Some(here) = files.get(path) else {
        return false;
    };
    let linked = |n: &str| set_contains(exact, n, ci) || set_contains(hierarchy, n, ci);
    // The `name` around the call; a descendant of a linked type is never shadowed.
    let Some(ours) = here
        .types
        .iter()
        .filter(|t| eq_name(&t.name, name, ci) && span_within(at, &t.span))
        .min_by_key(|t| t.span.end_byte - t.span.start_byte)
    else {
        return false;
    };
    let Some(our_parent) = enclosing_type(here, &ours.span).map(|p| p.name.as_str()) else {
        return false;
    };
    if ours.supertypes.iter().any(|s| linked(s)) {
        return false;
    }
    let mut shadowed = false;
    for f in files.values() {
        for td in &f.types {
            if !linked(&td.name) || !td.supertypes.iter().any(|s| eq_name(s, name, ci)) {
                continue;
            }
            match denoted_parent(f, name, &td.span, ci) {
                Some(p) if p != our_parent => shadowed = true,
                _ => return false,
            }
        }
    }
    shadowed
}

/// True when `td` can never have subtypes, so walking the tree for its children is wasted.
/// Misjudging toward `false` only costs a walk; toward `true` it would drop descendants.
fn type_is_leaf(lang: LangId, src: &str, td: &TypeDef) -> bool {
    match td.kind {
        TypeKind::Enum => return true,
        TypeKind::Interface | TypeKind::Trait => return false,
        TypeKind::Struct if matches!(lang, LangId::Rust | LangId::CSharp | LangId::Swift) => {
            return true;
        }
        _ => {}
    }
    // Tokenize into words and single punctuation chars so annotations/attributes such as
    // `@Entity(name = "User")` or `[Obsolete("static")]` are never read as modifiers.
    let end = td.span.end_byte.min(td.span.start_byte.saturating_add(400));
    let head = src.get(td.span.start_byte..end).unwrap_or("");
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let mut toks: Vec<&str> = Vec::new();
    let mut word_start = None;
    for (i, c) in head.char_indices() {
        if is_word(c) {
            word_start.get_or_insert(i);
            continue;
        }
        if let Some(s) = word_start.take() {
            toks.push(&head[s..i]);
        }
        if !c.is_whitespace() {
            toks.push(&head[i..i + c.len_utf8()]);
        }
    }
    if let Some(s) = word_start {
        toks.push(&head[s..]);
    }
    let ci = lang.is_case_insensitive();
    const DECL_KEYWORDS: &[&str] = &[
        "class",
        "interface",
        "object",
        "record",
        "struct",
        "trait",
        "enum",
        "module",
    ];
    // The type name right after its declaration keyword; modifiers run back to punctuation.
    let Some(name_at) = (1..toks.len()).find(|&i| {
        eq_name(toks[i], &td.name, ci)
            && DECL_KEYWORDS.iter().any(|k| eq_name(toks[i - 1], k, true))
    }) else {
        return false;
    };
    let words: Vec<&str> = toks[..name_at]
        .iter()
        .rev()
        .take_while(|t| t.starts_with(is_word))
        .copied()
        .collect();
    let has = |m: &str| words.iter().any(|w| eq_name(w, m, ci));
    match lang {
        // Kotlin classes are final unless declared otherwise.
        // shortcut: ignores the `allopen` compiler plugin (Spring/JPA annotations open classes);
        // annotation-aware handling would re-walk every `@Singleton`-style class.
        LangId::Kotlin => !(has("open") || has("abstract") || has("sealed")),
        LangId::CSharp => has("sealed") || has("static"),
        LangId::VisualBasic => has("NotInheritable") || has("Module"),
        // shortcut: treats `case class` as final (extending one is legal but discouraged).
        LangId::Scala => has("final") || has("case") || has("object"),
        LangId::Java => has("final") || has("record"),
        // Dart `final class` can still be extended inside its own library.
        LangId::Dart => false,
        _ => has("final"),
    }
}
