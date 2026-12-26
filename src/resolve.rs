use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use serde::Serialize;

use crate::ir::{
    ArgExpr, CallSite, FileFacts, Import, LangId, LocalBinding, MOD_NAMESPACE, ParamDef,
    ReceiverExpr, Span, Spot, SymbolDef, SymbolKind, TypeDef, TypeKind, TypeRef, TypeSource, UNION,
    callback_param_type, canonical_primitive_name, cs_delegate_sig, dictionary_args,
    eq_ignore_case, is_zero, normalize_type_name, split_top_level,
};
use crate::lang::{
    all_extensions, for_path, line_from_byte, line_snippet_1based, line_snippet_at,
    parse_files_parallel, python, read_source_utf8_or_cp1250, web::other_tag_spelling,
    web::pascal_case,
};
use crate::sandbox::validate_path_within_root;
use crate::search::{
    CandidateScan, ScanCacheGuard, cached_source_files, filter_paths_matching,
    find_candidate_files, find_candidate_files_in, is_non_prod_path, open_scan_cache, regex_escape,
    scan_cached, scan_owner_and_symbol, word_lines, word_pattern,
};
use crate::text::{has_word, is_ident, is_ident_dollar, line_of, word_hits};

mod args;
mod callees;
mod calls;
mod entry;
mod format;
mod hierarchy;
mod infer;
mod java_types;
mod kotlin;
mod mentions;
mod modes;
pub(crate) use modes::has_spaced_key;
mod modules;
mod names;
pub(crate) use names::spots;
mod origin;
mod query;
mod ruby;
mod rules;
mod session;
mod sql;
mod symbols;
mod tables;
mod twins;
mod vb;

use args::*;
pub use entry::*;
use infer::*;
pub(crate) use mentions::{Unclassified, count_unparsed, path_under};
pub(crate) use sql::is_sql_change;

pub use callees::{CalleeDef, ChangedFile, MAX_CALLEE_LOOKUPS, resolve_callees};
pub(crate) use callees::{short_name, write_located};

pub(crate) use query::looks_like_sentence;
use query::{
    ParsedQuery, attribute_phrases, extract_query_tokens, extract_quoted_phrases, is_identifier,
    is_prose, looks_like_file_path, opens_with_filler, parse_query, query_names, skipped_fillers,
    starts_uppercase,
};
use tables::{
    BUILTIN_RECEIVER_TYPES, COLLECTION_OWN_METHODS, CS_FRAMEWORK_TYPES, CsFramework,
    ELEMENT_PRESERVING_METHODS, EXTRA_TEXT_EXTENSIONS, GENERIC_PRODUCER_NAMES,
    IGNORED_UNIVERSAL_TYPES, LIBRARY_GENERICS, MOCK_IDENTITY_METHODS, SCALA_KEEPS_ELEMENTS,
    SCALA_OPTION_METHODS, TRIVIAL_CALLEE_NAMES,
};
use twins::{LIBRARY, UNDECIDED, is_marker, pin_of, shown, written_at};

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
/// Test rows beside production ones, unless a request asks for more rows than the default.
const MAX_TEST_RESULTS: usize = 8;
pub const DEFAULT_MAX_RESULTS: usize = 20;
/// Caps of the section listing calls on a receiver of unknown type.
const MAX_UNKNOWN_FILES: usize = 10;
const MAX_UNKNOWN_LINES: usize = 8;
/// A file outline is asked for whole: one line per def, so list up to the `max_results` ceiling.
const MIN_OUTLINE_RESULTS: usize = 200;
/// Most terms a multi-term query looks up one by one before falling back to scoring.
const MAX_EXACT_TERMS: usize = 6;

thread_local! {
    /// Set by `impact` around the lookup of a removed overload or a changed signature: see
    /// `with_overload_misses`.
    static KEEP_OVERLOAD_MISSES: Cell<bool> = const { Cell::new(false) };
    /// Set around the first lookup of each name of a list: one not found is asked for again alone,
    /// and only that answer suggests names.
    static NO_SUGGESTIONS: Cell<bool> = const { Cell::new(false) };
    /// Set by `impact` around its lookups: see `for_impact`.
    static FOR_IMPACT: Cell<bool> = const { Cell::new(false) };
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

/// Whether type `name` of `path` is one `with_removed_defs` added back: in Rust a removed
/// `impl Trait for T`, after which `T` is no `Trait`.
fn removed_type(path: &Path, name: &str) -> bool {
    REMOVED_DEFS.with_borrow(|all| {
        all.get(path)
            .is_some_and(|g| g.types.iter().any(|t| t.name == name))
    })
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

/// Runs `f` as a lookup of `impact`: a C# `Ex.X` means the explicit `void IEx.X()` of `Ex` too
/// where a public `X` stands beside it (the name asked by is that of both), and what the
/// definitions call is not looked up, as no one reads it.
pub(crate) fn for_impact<T>(f: impl FnOnce() -> T) -> T {
    FOR_IMPACT.set(true);
    let out = f();
    FOR_IMPACT.set(false);
    out
}

pub struct ExploreRequest {
    pub query: String,
    pub path: PathBuf,
    pub max_results: usize,
    pub include_source: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct FieldResult {
    pub name: String,
    pub line: usize,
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
    /// In a file's outline: its fields.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<FieldResult>,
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
    /// Of a query of several names, the one this row answers.
    #[serde(skip)]
    pub(crate) asked: String,
}

impl ExploreRequest {
    fn with_query(&self, query: String) -> Self {
        Self {
            query,
            path: self.path.clone(),
            ..*self
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
enum ResultKind {
    #[default]
    Calls,
    TypeUsages,
    TextMatches,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct ExploreResult {
    pub query: String,
    pub symbol: String,
    pub total_defs: usize,
    pub total_calls: usize,
    pub filtered_out: usize,
    /// Of `filtered_out`, the calls whose receiver's type was not resolved: maybe calls after all.
    pub unresolved_out: usize,
    /// Where those calls are (path as call rows print it, line); name matches have no place.
    #[serde(
        skip_serializing_if = "Vec::is_empty",
        serialize_with = "format::serialize_places"
    )]
    pub unresolved_at: Vec<(String, usize)>,
    /// Those of them inside a test function.
    #[serde(skip)]
    pub(crate) unresolved_in_tests: Vec<(String, usize)>,
    /// Lines naming the symbol that no row, place or count above speaks for, and their files.
    pub unclassified_out: usize,
    pub unclassified_files: usize,
    /// Those lines, per name asked.
    #[serde(skip)]
    pub(crate) unclassified: Vec<Unclassified>,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub truncated_files: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope_note: Option<String>,
    /// Uses of the queried name were not searched (a language the name lookup does not cover).
    #[serde(skip)]
    pub uses_note: Option<String>,
    /// What the caller should know about how the query was read (words left out, a line range).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
    /// Names of a query of several that match nothing.
    #[serde(skip)]
    missing: Vec<String>,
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
    /// A file's outline: every def is in the one file the heading names.
    #[serde(skip)]
    outline: bool,
    /// The outlined file, and the numbered lines a `file:a-b` query asked for.
    #[serde(skip)]
    outline_file: Option<PathBuf>,
    #[serde(skip)]
    lines: Vec<(usize, String)>,
    /// A locations-only outline of a programming language: a callable's row is its kind and name.
    #[serde(skip)]
    names_only: bool,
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
    fn is_empty(&self) -> bool {
        self.total_defs == 0 && self.total_calls == 0
    }

    /// `include_calls=false`: the definitions and their source alone. The heading still counts
    /// the uses; the matches of a text search are the answer and stay.
    // shortcut: the uses are still searched (definitions and uses share one candidate scan);
    // skip the search itself if queries for definitions alone turn out to be slow.
    pub fn without_calls(mut self) -> Self {
        if self.result_kind != ResultKind::TextMatches {
            if self.total_defs == 0 && self.total_calls > 0 {
                self.uses_note
                    .get_or_insert_with(|| "uses left out (include_calls=false)".to_string());
            }
            self.calls.clear();
            self.test_calls.clear();
            self.callees.clear();
            self.callee_defs.clear();
            self.unresolved_at.clear();
        }
        self
    }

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
    /// The answer to one name, its rows marked as that name's for `absorb`. A place with a row
    /// of its own needs no listing.
    fn of_one_name(mut self) -> Self {
        if !self.symbol.contains(' ') {
            for c in self.calls.iter_mut().chain(&mut self.test_calls) {
                c.asked.clone_from(&self.symbol);
            }
            let rows = self.places_of(&self.symbol);
            self.unresolved_at.retain(|at| !rows.contains(at));
        }
        self
    }

    /// Where the rows of the asked `name` are.
    fn places_of(&self, name: &str) -> HashSet<(String, usize)> {
        (self.calls.iter().chain(&self.test_calls))
            .filter(|c| c.asked == name)
            .map(|c| (c.path.clone(), c.line))
            .collect()
    }

    /// Joins the result of another term of the same multi-term query. Terms can overlap
    /// (`save UserService.save`), so repeated entries are dropped and not counted twice; two
    /// names used on one line keep a row each, unless both would read the same.
    // shortcut: overlap beyond the shown entries (truncated by max_results) still counts twice.
    fn absorb(&mut self, mut other: ExploreResult) {
        // `save Repo.save`: the bare name lists a call the other only places.
        // shortcut: a place of a third name's join (`Repo.save load save`) stays beside its row.
        let rows = self.places_of(&other.symbol);
        other.unresolved_at.retain(|at| !rows.contains(at));
        if self.symbol == other.symbol {
            let rows = other.places_of(&other.symbol);
            self.unresolved_at.retain(|at| !rows.contains(at));
        }
        // A term that matched nothing does not decide how the other's rows are shown.
        if self.is_empty() {
            self.result_kind = other.result_kind;
        } else if !other.is_empty() && self.result_kind != other.result_kind {
            self.result_kind = ResultKind::Calls;
        }
        // `other_list` is the sibling call list: one term may split prod/test calls while
        // another keeps them all in `calls`, so a call must not land in both.
        fn add<T>(
            into: &mut Vec<T>,
            other_list: &[T],
            from: Vec<T>,
            repeats: bool,
            same: impl Fn(&T, &T) -> bool,
        ) -> usize {
            let had = if repeats { into.len() } else { usize::MAX };
            let mut dropped = 0;
            for item in from {
                if (into.iter().take(had).chain(other_list)).any(|x| same(x, &item)) {
                    dropped += 1;
                } else {
                    into.push(item);
                }
            }
            dropped
        }
        let dup_types = add(&mut self.types, &[], other.types, false, |a, b| {
            a.start_line == b.start_line && a.path == b.path && a.name == b.name
        });
        let dup_syms = add(&mut self.defs, &[], other.defs, false, |a, b| {
            a.start_line == b.start_line && a.path == b.path && a.name == b.name
        });
        let same = |a: &CallResult, b: &CallResult| {
            let label = |c: &CallResult| (c.confidence, c.reason.clone());
            a.line == b.line && a.path == b.path && (a.asked == b.asked || label(a) == label(b))
        };
        // Two calls of one name on one line are two rows, as they are when it is asked alone.
        let named = |calls: &[CallResult]| calls.iter().all(|c| !c.asked.is_empty());
        let (named_calls, named_tests) = (named(&other.calls), named(&other.test_calls));
        let dup_calls = add(
            &mut self.calls,
            &self.test_calls,
            other.calls,
            named_calls,
            same,
        );
        let dup_tests = add(
            &mut self.test_calls,
            &self.calls,
            other.test_calls,
            named_tests,
            same,
        );
        if !self.symbol.split(' ').any(|t| t == other.symbol) {
            self.unresolved_out += other.unresolved_out;
            self.unresolved_at.extend(other.unresolved_at);
        } else {
            // `A.save B.save` leave out the same untyped `x.save()`: once.
            // shortcut: calls without a place count as the larger of the two terms.
            let seen: HashSet<_> = self.unresolved_at.iter().cloned().collect();
            let new = other
                .unresolved_at
                .into_iter()
                .filter(|p| !seen.contains(p));
            self.unresolved_at.extend(new);
            self.unresolved_out =
                (self.unresolved_out.max(other.unresolved_out)).max(self.unresolved_at.len());
        }
        if !self.symbol.split(' ').any(|t| t == other.symbol) {
            self.symbol = format!("{} {}", self.symbol, other.symbol);
        }
        self.total_defs += other.total_defs.saturating_sub(dup_types + dup_syms);
        self.total_types += other.total_types.saturating_sub(dup_types);
        self.total_calls += other.total_calls.saturating_sub(dup_calls + dup_tests);
        self.filtered_out += other.filtered_out;
        self.absorb_unclassified(other.unclassified);
        self.unresolved_in_tests.extend(other.unresolved_in_tests);
        self.truncated_files = self.truncated_files.max(other.truncated_files);
        self.uses_note = self.uses_note.take().or(other.uses_note);
        self.notes.extend(other.notes);
        self.missing.extend(other.missing);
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
        for (p, _) in &mut self.unresolved_at {
            add(p);
        }
        for c in &mut self.callee_defs {
            add(&mut c.path);
        }
        for u in &mut self.unclassified {
            u.prefix = format!("{prefix}/{}", u.prefix);
        }
    }
}

/// How the reason of a call listed though its receiver's type is unknown starts: never a proven
/// break.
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

impl MatchedDef {
    fn new(path: &Path, sym_idx: usize, def: &SymbolDef) -> Self {
        Self {
            path: path.to_path_buf(),
            sym_idx,
            def: def.clone(),
        }
    }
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

/// Where an expression stands: its file, the function and the type around it, its byte.
#[derive(Clone, Copy)]
struct Scope<'a> {
    facts: &'a FileFacts,
    sym: Option<usize>,
    owner: Option<&'a str>,
    byte: usize,
}

impl<'a> Scope<'a> {
    fn new(facts: &'a FileFacts, sym: Option<usize>, owner: Option<&'a str>, byte: usize) -> Self {
        Self {
            facts,
            sym,
            owner,
            byte,
        }
    }
}

impl CallSite {
    fn scope<'a>(&'a self, facts: &'a FileFacts) -> Scope<'a> {
        let owner = self.enclosing_type.as_deref();
        Scope::new(facts, self.enclosing_symbol, owner, self.byte_offset)
    }
}

/// Everything an answer is built from; what a lookup does not have stays empty.
#[derive(Clone, Copy, Default)]
struct Answer<'a> {
    defs: &'a [MatchedDef],
    type_defs: &'a [(PathBuf, TypeDef)],
    calls: &'a [MatchedCall],
    filtered_out: usize,
    callees: &'a [String],
    suggestions: &'a [String],
    kind: ResultKind,
}

/// Candidate files of a qualified query, the owner's exact types, its hierarchy and, where types
/// share a name, which of them belong to it.
type OwnerScope = (
    Vec<PathBuf>,
    HashSet<String>,
    HashSet<String>,
    Option<twins::Kin>,
);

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
    files_by_dir: session::DirIndex,
    truncated_files: usize,
    /// The files the scan for the asked name found, and whether it stopped at its cap.
    naming: (Vec<PathBuf>, bool),
    /// File passed as `path`; its matches sort first, before results are truncated.
    prefer_path: Option<PathBuf>,
    /// Rust `module::function` and an alias: only the definitions in `prefer_path` are asked for.
    only_home: bool,
    /// `explore_terms` searched the query as a phrase and found none.
    phrase_missed: bool,
    /// Declaration patterns callee lookups already scanned for: one scan per type or name.
    declaring_scanned: HashSet<String>,
    /// `Some` under `with_overload_misses`: the calls kept aside.
    overload_misses: Option<Vec<MatchedCall>>,
    /// Resolved receivers by a hash of the call context and the receiver expression: a chain's
    /// inner receiver is asked for by several rules, and without the memo each link multiplied
    /// the work.
    receiver_memo: HashMap<u64, MemoEntry>,
    /// The expressions the rules were asked to type (by hash), and the types with their reasons.
    rule_types: HashMap<u64, Option<(String, String)>>,
    /// Return types taken from every loaded same-named method agreeing, the receiver unknown.
    blind_hits: usize,
    /// Times a resolution stopped at `MAX_RESOLVE_DEPTH`. An answer reached past such a stop holds
    /// only for requests as deep or deeper; a shallower one may get further.
    depth_cutoffs: usize,
    /// Receiver resolutions left before the query gives up on the rest (`resolve_budget_note`).
    resolve_budget: usize,
    /// A chain's links are being resolved innermost first (`receiver_spine`).
    warming: bool,
    /// `names_repo_type` by (file, type name).
    origins: HashMap<(PathBuf, String), Option<bool>>,
    /// C#: the types the receiver rules gave the arguments of the calls they list, by call.
    rule_args: HashMap<(PathBuf, usize), Vec<Option<String>>>,
    /// Rust: whether a loaded declaration of a type (by name) sits in a crate named like an
    /// import's first segment; asked for every file importing the type.
    holder_crates: HashMap<(String, String), bool>,
    /// Rust: whether an import's first segment names the file's own module or crate, by
    /// (file, segment): a file's imports share a few, and each answer reads its whole source.
    own_heads: HashMap<(PathBuf, String), bool>,
    /// Aliases and dependencies the npm config files of a directory declare.
    npm_dirs: HashMap<PathBuf, origin::NpmDir>,
    /// TS/JS: what each import read so far binds.
    ts_binds: rules::ts::Binds,
    /// TS/JS: the repository's own packages by name.
    ts_packages: Option<HashMap<String, PathBuf>>,
    /// Go: the root's modules and package names, for the receiver rules' imports.
    go_tree: Option<origin::GoTree>,
    /// Go: the package the query's owner names (`store.New`), while its member is asked for.
    go_pkg: Option<session::GoPkg>,
    /// The types related to the query's owner, where others share a name of theirs.
    related: Option<twins::Kin>,
    /// Dart: the file a directive's URI names, by (directory, URI): a barrel's exports are
    /// followed for every file importing it.
    dart_uris: HashMap<(PathBuf, String), Option<PathBuf>>,
    /// Kotlin, Scala, Swift: the loaded files' aliases and type parameters by name.
    type_aliases: HashMap<String, twins::AliasUses>,
    /// Loaded types by case-folded name, with the homes of names several share.
    named_types: HashMap<String, twins::NamedTypes>,
    /// C#: the directories with a project file, once asked for.
    cs_projects: OnceCell<HashSet<PathBuf>>,
    /// C, C++: `unity_units`, once asked for.
    units: OnceCell<Vec<HashSet<std::ffi::OsString>>>,
    /// Java: what the headers of the loaded types name.
    java_supers: java_types::JavaSupers,
    /// Loaded symbols by case-folded name: (file, index into its `symbols`), sorted, so a lookup
    /// reads only the files that declare the name, in `files` order.
    members: HashMap<String, Vec<(PathBuf, usize)>>,
    /// An owner query's files naming the owner, for the receiver rules.
    rule_scan: Option<Vec<PathBuf>>,
    /// The family's sources, read once for the declaration scans of the receiver rules.
    scan_cache: Option<ScanCacheGuard>,
    /// The receiver rules stopped at `MAX_RULE_ROUNDS` or `MAX_RULE_FILES`.
    rules_cut: bool,
    /// `add_indirect_subtypes` stopped at a limit.
    subtypes_cut: bool,
    /// Files naming the symbol were left unparsed (`MAX_SYMBOL_ONLY_PARSE`).
    rules_unjudged: bool,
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

/// Rust: the methods a source calls without writing them, each with the text that implies it.
const RUST_IMPLIED: &[(&str, &str)] = &[
    ("into_iter", r"(?-u)\bfor\b"),
    ("next", r"(?-u)\bfor\b"),
    ("deref", r"(?-u)[.*&]"),
    ("deref_mut", r"(?-u)[.*&]"),
    ("add", OP_ARITH),
    ("sub", OP_ARITH),
    ("mul", OP_ARITH),
    ("div", OP_ARITH),
    ("rem", OP_ARITH),
    ("bitand", OP_ARITH),
    ("bitor", OP_ARITH),
    ("bitxor", OP_ARITH),
    ("shl", OP_ARITH),
    ("shr", OP_ARITH),
    ("add_assign", OP_ARITH),
    ("sub_assign", OP_ARITH),
    ("mul_assign", OP_ARITH),
    ("div_assign", OP_ARITH),
    ("rem_assign", OP_ARITH),
    ("bitand_assign", OP_ARITH),
    ("bitor_assign", OP_ARITH),
    ("bitxor_assign", OP_ARITH),
    ("shl_assign", OP_ARITH),
    ("shr_assign", OP_ARITH),
    ("eq", r"(?-u)[=!<>]=|[<>]|assert_(?:eq|ne)!"),
    ("ne", OP_CMP),
    ("lt", OP_CMP),
    ("le", OP_CMP),
    ("gt", OP_CMP),
    ("ge", OP_CMP),
    ("partial_cmp", OP_CMP),
    ("index", r"(?-u)\["),
    ("index_mut", r"(?-u)\["),
    ("neg", r"(?-u)-"),
    ("not", r"(?-u)!"),
    ("fmt", r"(?-u)\{[A-Za-z0-9_]*(:[^}]*)?\}|to_string"),
    ("from", r"(?-u)\binto\b|\?"),
    ("from_str", r"(?-u)\bparse\b"),
];
// shortcut: such a query parses up to MAX_SYMBOL_ONLY_PARSE `.rs` files; restrict to files
// naming the owner if evidence shows more than 3x a plain query.
const OP_ARITH: &str = r"(?-u)[-+*/%&|^<>]";
const OP_CMP: &str = r"(?-u)[=!<>]=|[<>]";

/// Rust: what a file shows when it may call `ident` without writing it (`for` loops).
pub(crate) fn rust_implied_pattern(ident: &str) -> Option<&'static str> {
    RUST_IMPLIED.iter().find(|r| r.0 == ident).map(|r| r.1)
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
    let head = head.trim_end_matches('!');
    if let Some(inner) = head.strip_suffix(']') {
        let open = matching_open(inner, '[', ']')?;
        return text_receiver(&inner[..open]);
    }
    if let Some(inner) = head.strip_suffix(')') {
        let open = matching_open(inner, '(', ')')?;
        let args = &inner[open + 1..];
        let before = &inner[..open];
        let name_start = before.trim_end_matches(is_ident_dollar).len();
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
            None if rest.ends_with(is_ident_dollar) => return None,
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
        return Some(ReceiverExpr::call(receiver, method, arg_count));
    }
    let start = head
        .trim_end_matches(|c: char| is_ident_dollar(c) || c == '.')
        .len();
    let text = &head[start..];
    if text.is_empty() || head[..start].ends_with([')', ']', '>', '?']) {
        return None;
    }
    let parts: Vec<String> = text
        .split('.')
        .map(|p| p.trim_start_matches('$').to_string())
        .collect();
    // A number is no receiver; Rust's `j.0` is one.
    let number = |p: &String| p.starts_with(|c: char| c.is_ascii_digit());
    if parts.iter().any(String::is_empty) || parts.first().is_some_and(number) {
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
    ["const", "let", "var"].iter().any(|kw| {
        body.match_indices(kw).any(|(i, _)| {
            if body[..i].ends_with(is_ident_dollar) {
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
                    bound.trim_matches(|c: char| !is_ident_dollar(c)) == name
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
        .is_some_and(|b| !b.ends_with(is_ident));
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
        .map(|s| s.qualified_name())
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
    let mut toks: Vec<&str> = Vec::new();
    let mut word_start = None;
    for (i, c) in head.char_indices() {
        if is_ident(c) {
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
        .take_while(|t| t.starts_with(is_ident))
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
