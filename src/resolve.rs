use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use serde::Serialize;

use crate::ir::{
    ArgExpr, CallSite, FileFacts, LangId, LocalBinding, ReceiverExpr, SymbolDef, SymbolKind,
    TypeDef, TypeKind, TypeRef, TypeSource, canonical_primitive_name, normalize_type_name,
};
use crate::lang::{
    all_extensions, for_path, line_from_byte, line_snippet_1based, line_snippet_at,
    parse_files_parallel,
};
use crate::sandbox::validate_path_within_root;
use crate::search::{
    filter_paths_matching, find_candidate_files, is_non_prod_path, regex_escape,
    scan_owner_and_symbol,
};

const MAX_OWNER_FILES: usize = 250;
const MAX_OWNER_ONLY_PARSE: usize = 50;
const MAX_OWNER_ONLY_TEST_PARSE: usize = 15;
const MAX_SYMBOL_ONLY_FILES: usize = 600;
const MAX_SCAN_FILES: usize = 250;
const MAX_HELPER_FILES: usize = 40;
const MAX_SOURCE_LINES_PER_DEF: usize = 80;
const MAX_TOTAL_SOURCE_LINES: usize = 200;
const MAX_TEST_RESULTS: usize = 8;

const IGNORED_UNIVERSAL_TYPES: &[&str] = &[
    "Object",
    "Error",
    "Exception",
    "RuntimeException",
    "Throwable",
    "Serializable",
    "Cloneable",
    "Comparable",
    "Closeable",
    "AutoCloseable",
    "IDisposable",
    "IEnumerable",
    "IEquatable",
    "IComparable",
    "Clone",
    "Copy",
    "Debug",
    "Display",
    "Default",
    "Send",
    "Sync",
    "PartialEq",
    "Eq",
    "Hash",
    "Ord",
    "PartialOrd",
    "Drop",
    "Any",
    "String",
    "Record",
    "Readonly",
    "Partial",
    "Required",
    "Promise",
    "Task",
    "ValueTask",
];

const GENERIC_PRODUCER_NAMES: &[&str] = &[
    "get", "set", "new", "build", "run", "init", "clone", "from", "into", "default", "unwrap",
    "ok", "next", "read", "write", "call", "create", "make", "of", "parse", "value", "apply",
    "handle",
];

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
}

#[derive(Debug, Clone, Serialize)]
pub struct ExploreResult {
    pub query: String,
    pub symbol: String,
    pub total_defs: usize,
    pub total_calls: usize,
    pub filtered_out: usize,
    pub types: Vec<TypeResult>,
    pub defs: Vec<DefResult>,
    pub calls: Vec<CallResult>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub test_calls: Vec<CallResult>,
    pub callees: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub suggestions: Vec<String>,
    #[serde(skip)]
    max_results: usize,
    #[serde(skip)]
    include_source: bool,
    #[serde(skip)]
    is_type_query: bool,
    #[serde(skip)]
    total_prod_calls: usize,
    #[serde(skip)]
    total_test_calls: usize,
}

impl ExploreResult {
    pub fn format_text(&self) -> String {
        let mut out = String::new();
        if self.symbol.is_empty() && self.total_defs == 0 && self.total_calls == 0 {
            let _ = writeln!(
                out,
                "# {} — 0 defs, 0 calls (no searchable terms)",
                self.query
            );
            return out;
        }
        let item_noun = if self.is_type_query { "usage" } else { "call" };
        if self.filtered_out > 0 {
            let _ = writeln!(
                out,
                "# {} — {} def(s), {} {item_noun}(s) (filtered {} other '{}' call(s))",
                self.query, self.total_defs, self.total_calls, self.filtered_out, self.symbol
            );
        } else {
            let _ = writeln!(
                out,
                "# {} — {} def(s), {} {item_noun}(s)",
                self.query, self.total_defs, self.total_calls
            );
        }

        if !self.types.is_empty() || !self.defs.is_empty() {
            out.push_str("\n## Defs\n");
            for td in &self.types {
                let sups = if td.supertypes.is_empty() {
                    String::new()
                } else {
                    format!(" : {}", td.supertypes.join(", "))
                };
                let _ = writeln!(
                    out,
                    "- {}:{}-{} `type {}{}`",
                    td.path, td.start_line, td.end_line, td.name, sups
                );
            }
            for d in &self.defs {
                let owner_tag = d
                    .owner_type
                    .as_deref()
                    .map(|o| format!("[{o}] "))
                    .unwrap_or_default();
                let _ = writeln!(
                    out,
                    "- {}:{}-{} {owner_tag}`{}`",
                    d.path, d.start_line, d.end_line, d.signature
                );
            }
        }

        if !self.calls.is_empty() {
            if self.is_type_query {
                out.push_str("\n## Usages\n");
            } else {
                out.push_str("\n## Calls\n");
            }
            for c in &self.calls {
                let _ = writeln!(
                    out,
                    "- {}:{} in `{}` [{}: {}]\n  {}",
                    c.path, c.line, c.enclosing, c.confidence, c.reason, c.snippet
                );
            }
            if self.total_prod_calls > self.calls.len() {
                let _ = writeln!(
                    out,
                    "- ... ({} more {item_noun}s truncated by max_results={})",
                    self.total_prod_calls - self.calls.len(),
                    self.max_results
                );
            }
        }

        if !self.test_calls.is_empty() {
            out.push_str("\n## Tests\n");
            for c in &self.test_calls {
                let _ = writeln!(
                    out,
                    "- {}:{} in `{}` [{}: {}]\n  {}",
                    c.path, c.line, c.enclosing, c.confidence, c.reason, c.snippet
                );
            }
            if self.total_test_calls > self.test_calls.len() {
                let _ = writeln!(
                    out,
                    "- ... ({} more test {item_noun}s)",
                    self.total_test_calls - self.test_calls.len()
                );
            }
        }

        if !self.callees.is_empty() {
            out.push_str("\n## Callees\n");
            let shown: Vec<&str> = self.callees.iter().take(20).map(String::as_str).collect();
            let _ = writeln!(out, "- {}", shown.join(", "));
        }

        if !self.suggestions.is_empty() {
            out.push_str("\n## Did you mean\n");
            let _ = writeln!(out, "- {}", self.suggestions.join(", "));
        }

        if self.include_source && (!self.defs.is_empty() || !self.types.is_empty()) {
            let has_any_src = self.defs.iter().any(|d| d.source.is_some())
                || self.types.iter().any(|t| t.source.is_some());
            if has_any_src {
                out.push_str("\n## Source\n");
                let mut total_lines = 0usize;
                for t in &self.types {
                    let Some(src) = &t.source else { continue };
                    let _ = writeln!(out, "### {}", t.path);
                    for (offset, line_txt) in src.lines().enumerate() {
                        let _ = writeln!(out, "{:>4}: {line_txt}", t.start_line + offset);
                        total_lines += 1;
                    }
                    if total_lines >= MAX_TOTAL_SOURCE_LINES {
                        out.push_str("... (source truncated)\n");
                        return out;
                    }
                }
                for d in &self.defs {
                    let Some(src) = &d.source else { continue };
                    let _ = writeln!(out, "### {}", d.path);
                    for (offset, line_txt) in src.lines().enumerate() {
                        let _ = writeln!(out, "{:>4}: {line_txt}", d.start_line + offset);
                        total_lines += 1;
                    }
                    if d.source_truncated_lines > 0 {
                        let _ = writeln!(out, "... ({} more lines)", d.source_truncated_lines);
                    }
                    if total_lines >= MAX_TOTAL_SOURCE_LINES {
                        out.push_str("... (source truncated)\n");
                        break;
                    }
                }
            }
        }

        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ParsedQuery {
    Qualified {
        owner_type: Option<String>,
        symbol: String,
        arg_types: Option<Vec<String>>,
    },
    SingleIdent {
        ident: String,
        selector_hint: bool,
    },
    Natural(Vec<String>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Confidence {
    Exact,
    Hierarchy,
    Probable,
}

impl Confidence {
    fn label(self) -> &'static str {
        match self {
            Confidence::Exact => "exact",
            Confidence::Hierarchy => "hierarchy",
            Confidence::Probable => "probable",
        }
    }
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
}

pub fn explore(req: &ExploreRequest) -> Result<String, String> {
    explore_structured(req).map(|r| r.format_text())
}

pub fn explore_structured(req: &ExploreRequest) -> Result<ExploreResult, String> {
    if req.query.trim().is_empty() {
        return Err("query must not be empty".to_string());
    }
    if !req.path.exists() {
        return Err(format!("path does not exist: {}", req.path.display()));
    }

    let trimmed_q = req.query.trim();
    if looks_like_file_path(trimmed_q) {
        let q_path = Path::new(trimmed_q);
        let candidate = if q_path.is_absolute() {
            q_path.to_path_buf()
        } else {
            req.path.join(q_path)
        };
        if candidate.exists() {
            let safe_path = validate_path_within_root(&candidate, &req.path)?;
            if safe_path.is_file() && for_path(&safe_path).is_some() {
                let mut session = QuerySession::new(req.path.clone());
                return session.explore_file_outline(&req.query, &safe_path, req.max_results);
            }
        } else if trimmed_q.contains("..") {
            return Err(format!("access denied or file not found: `{trimmed_q}`"));
        }
    }

    let parsed = parse_query(&req.query);
    let mut session = QuerySession::new(req.path.clone());

    match parsed {
        ParsedQuery::Qualified {
            owner_type,
            symbol,
            arg_types,
        } => session.explore_symbol(
            &req.query,
            owner_type.as_deref(),
            &symbol,
            arg_types.as_deref(),
            false,
            req.max_results,
            req.include_source,
        ),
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
            session.explore_natural(&req.query, &tokens, req.max_results, req.include_source)
        }
    }
}

fn parse_query(raw: &str) -> ParsedQuery {
    let trimmed = raw.trim();

    // Check for `Owner.method(Arg1, Arg2)` / `Owner::method(...)` / `method(Arg1)`
    if let Some((head, args_part)) = split_call_signature(trimmed) {
        let arg_types: Vec<String> = if args_part.trim().is_empty() {
            Vec::new()
        } else {
            args_part
                .split(',')
                .map(|s| normalize_type_name(s.trim()))
                .filter(|s| !s.is_empty())
                .collect()
        };
        if let Some((owner, sym)) = split_qualified_name(head) {
            return ParsedQuery::Qualified {
                owner_type: Some(owner),
                symbol: sym,
                arg_types: Some(arg_types),
            };
        }
        if is_identifier(head) {
            return ParsedQuery::Qualified {
                owner_type: None,
                symbol: head.to_string(),
                arg_types: Some(arg_types),
            };
        }
    }

    if !trimmed.contains(char::is_whitespace) {
        // HTML tag query `<gov-button>` -> `gov-button`
        if let Some(inner) = trimmed.strip_prefix('<').and_then(|s| s.strip_suffix('>'))
            && (is_identifier(inner) || is_web_identifier(inner))
        {
            return ParsedQuery::SingleIdent {
                ident: inner.to_string(),
                selector_hint: true,
            };
        }
        // CSS selector query `.gov-navigation` / `#main-nav`
        if let Some(rest) = trimmed
            .strip_prefix('.')
            .or_else(|| trimmed.strip_prefix('#'))
            && (is_identifier(rest) || is_web_identifier(rest))
        {
            return ParsedQuery::SingleIdent {
                ident: rest.to_string(),
                selector_hint: true,
            };
        }
        if let Some((owner, sym)) = split_qualified_name(trimmed) {
            return ParsedQuery::Qualified {
                owner_type: Some(owner),
                symbol: sym,
                arg_types: None,
            };
        }
        if is_identifier(trimmed) {
            return ParsedQuery::SingleIdent {
                ident: trimmed.to_string(),
                selector_hint: false,
            };
        }
        if is_web_identifier(trimmed) {
            return ParsedQuery::SingleIdent {
                ident: trimmed.to_string(),
                selector_hint: true,
            };
        }
    }

    // Natural-language / multi-term query.
    let tokens = extract_query_tokens(trimmed);
    if tokens.len() == 2 && starts_uppercase(&tokens[0]) && !starts_uppercase(&tokens[1]) {
        return ParsedQuery::Qualified {
            owner_type: Some(tokens[0].clone()),
            symbol: tokens[1].clone(),
            arg_types: None,
        };
    }
    if tokens.len() == 1 {
        let tok = &tokens[0];
        if let Some((owner, sym)) = split_qualified_name(tok) {
            return ParsedQuery::Qualified {
                owner_type: Some(owner),
                symbol: sym,
                arg_types: None,
            };
        }
        return ParsedQuery::SingleIdent {
            ident: tok.clone(),
            selector_hint: is_web_identifier(tok),
        };
    }
    ParsedQuery::Natural(tokens)
}

fn split_call_signature(s: &str) -> Option<(&str, &str)> {
    let open = s.find('(')?;
    let close = s.rfind(')')?;
    if close <= open || close != s.len() - 1 {
        return None;
    }
    let head = s[..open].trim();
    if head.contains(char::is_whitespace) {
        return None;
    }
    Some((head, &s[open + 1..close]))
}

fn split_qualified_name(s: &str) -> Option<(String, String)> {
    for sep in ["::", ".", "#"] {
        if let Some((left, right)) = s.rsplit_once(sep) {
            let l = normalize_type_name(left);
            let r = right.trim();
            if is_identifier(&l) && is_identifier(r) {
                return Some((l, r.to_string()));
            }
        }
    }
    None
}

fn is_identifier(s: &str) -> bool {
    !s.is_empty()
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
        && s.chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == '$')
}

fn is_web_identifier(s: &str) -> bool {
    !s.is_empty()
        && s.contains('-')
        && s.chars().any(|c| c.is_ascii_alphabetic())
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '$'))
}

fn starts_uppercase(s: &str) -> bool {
    s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
}

fn extract_query_tokens(raw: &str) -> Vec<String> {
    const STOPWORDS: &[&str] = &[
        "how",
        "does",
        "do",
        "is",
        "are",
        "where",
        "what",
        "who",
        "which",
        "when",
        "why",
        "the",
        "a",
        "an",
        "in",
        "on",
        "of",
        "to",
        "for",
        "with",
        "from",
        "by",
        "and",
        "or",
        "call",
        "calls",
        "called",
        "calling",
        "use",
        "uses",
        "used",
        "using",
        "method",
        "function",
        "class",
        "struct",
        "interface",
        "trait",
        "find",
        "show",
        "get",
        // Czech stopwords
        "kde",
        "jak",
        "co",
        "kdo",
        "se",
        "je",
        "jsou",
        "vola",
        "volá",
        "pouziva",
        "používá",
        "metoda",
        "metodu",
        "tridy",
        "třídy",
        "trida",
        "třída",
        "funkce",
        "najdi",
        "ukaz",
    ];
    let mut out = Vec::new();
    for raw_tok in
        raw.split(|c: char| !c.is_ascii_alphanumeric() && !matches!(c, '_' | '.' | ':' | '-'))
    {
        let tok = raw_tok.trim_matches(|c: char| c == '.' || c == ':');
        if tok.len() < 2 {
            continue;
        }
        let lower = tok.to_ascii_lowercase();
        if STOPWORDS.contains(&lower.as_str()) {
            continue;
        }
        if !out.iter().any(|existing: &String| existing == tok) {
            out.push(tok.to_string());
        }
    }
    out
}

/// Ephemeral per-query parsing and resolution session. Dropped after every `explore` call.
struct QuerySession {
    root: PathBuf,
    files: HashMap<PathBuf, FileFacts>,
    sources: HashMap<PathBuf, String>,
    ident_search_cache: HashMap<String, (usize, Vec<PathBuf>)>,
    return_type_cache: HashMap<(Option<String>, String, usize), Option<String>>,
    field_type_cache: HashMap<(String, String), Option<String>>,
    extra_walks_remaining: usize,
}

impl QuerySession {
    fn new(root: PathBuf) -> Self {
        Self {
            root,
            files: HashMap::new(),
            sources: HashMap::new(),
            ident_search_cache: HashMap::new(),
            return_type_cache: HashMap::new(),
            field_type_cache: HashMap::new(),
            extra_walks_remaining: 0,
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
        for (path, content, facts) in parse_files_parallel(&missing) {
            self.sources.insert(path.clone(), content);
            self.files.insert(path, facts);
        }
    }

    fn search_ident(&mut self, ident: &str, max_files: usize) -> Result<Vec<PathBuf>, String> {
        if let Some((cached_max, cached_paths)) = self.ident_search_cache.get(ident)
            && (*cached_max >= max_files || cached_paths.len() < *cached_max)
        {
            let mut res = cached_paths.clone();
            res.truncate(max_files);
            return Ok(res);
        }
        let exts = all_extensions();
        let pat = ident_boundary_pattern(ident);
        let found = find_candidate_files(&self.root, &pat, &exts, max_files)?;
        self.ident_search_cache
            .insert(ident.to_string(), (max_files, found.clone()));
        Ok(found)
    }

    fn search_any_ident(
        &self,
        idents: &[String],
        max_files: usize,
    ) -> Result<Vec<PathBuf>, String> {
        let exts = all_extensions();
        let alts: Vec<String> = idents.iter().map(|s| ident_boundary_pattern(s)).collect();
        let pat = alts.join("|");
        find_candidate_files(&self.root, &pat, &exts, max_files)
    }

    fn rel_path(&self, path: &Path) -> String {
        if let Ok(rel) = path.strip_prefix(&self.root) {
            return rel.to_string_lossy().into_owned();
        }
        if let Ok(canon_root) = std::fs::canonicalize(&self.root)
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
            return Err(format!("could not parse file `{}`", file_path.display()));
        };
        let type_defs: Vec<(PathBuf, TypeDef)> = facts
            .types
            .iter()
            .cloned()
            .map(|td| (file_path.to_path_buf(), td))
            .collect();
        let mut seen_defs: HashSet<(usize, usize, String)> = HashSet::new();
        let defs: Vec<MatchedDef> = facts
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
                        reason: reason.to_string(),
                        snippet: self.call_snippet(file_path, c.byte_offset, c.line),
                        sort_rank: 0,
                    });
                }
            }
        }

        let label = self.rel_path(file_path);
        Ok(self.build_result(
            raw_query,
            &label,
            &defs,
            &type_defs,
            &outline_calls,
            0,
            &[],
            &[],
            max_results,
            false,
            false,
        ))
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
        let (candidates, exact_types, hierarchy_types) = if let Some(owner) = owner_type {
            // Qualified queries resolve completely from single-walk context — zero fallback walks.
            self.extra_walks_remaining = 0;
            let exts = all_extensions();
            let owner_esc = regex_escape(owner);
            let sym_esc = regex_escape(symbol);
            let owner_pat = format!(r"(?-u)\b{owner_esc}\b");
            let sym_pat = format!(r"(?-u)\b{sym_esc}\b");
            let combined_pat = format!(r"(?-u)\b({owner_esc}|{sym_esc})\b");

            let scan = scan_owner_and_symbol(
                &self.root,
                &owner_pat,
                &sym_pat,
                &combined_pat,
                &exts,
                MAX_OWNER_FILES,
                MAX_SYMBOL_ONLY_FILES,
            )?;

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

            let (exact, hierarchy, extra_tokens) =
                collect_owner_context(&owner_parse_list, &self.files, owner, symbol);

            let mut symbol_candidates = scan.owner_and_symbol;
            if !extra_tokens.is_empty() && !scan.symbol_only.is_empty() {
                let alts: Vec<String> = extra_tokens.iter().map(|t| regex_escape(t)).collect();
                let extra_pat = format!(r"(?-u)\b({})\b", alts.join("|"));
                if let Ok(phase2) =
                    filter_paths_matching(&scan.symbol_only, &extra_pat, MAX_SCAN_FILES)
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
                if !companion_htmls.is_empty() {
                    self.load_files_parallel(&companion_htmls);
                    symbol_candidates.extend(companion_htmls);
                }
            }
            symbol_candidates.sort();
            symbol_candidates.dedup();
            (symbol_candidates, exact, hierarchy)
        } else {
            // Only allow 1 helper lookup when overload argument types need resolving.
            self.extra_walks_remaining = usize::from(arg_types.is_some());
            let candidates = self.search_ident(symbol, MAX_SCAN_FILES)?;
            self.load_files_parallel(&candidates);
            (candidates, HashSet::new(), HashSet::new())
        };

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
                        || set_contains(&hierarchy_types, sym_owner, ci);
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

        let mut calls: Vec<MatchedCall> = Vec::new();
        let mut filtered_out = 0usize;

        for path in &candidates {
            let has_match = self.files.get(path).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                f.calls.iter().any(|c| eq_name(&c.callee_name, symbol, ci))
            });
            if !has_match {
                continue;
            }
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            for call in &facts.calls {
                if !eq_name(&call.callee_name, symbol, ci) {
                    continue;
                }
                let mut confidence = Confidence::Exact;

                let reason = if owner_type.is_some() {
                    let Some(recv) = &call.receiver else {
                        filtered_out += 1;
                        continue;
                    };
                    let Some((resolved_ty, how)) =
                        self.resolve_receiver_type(path, &facts, call, recv, 0)
                    else {
                        filtered_out += 1;
                        continue;
                    };
                    let resolved_base = normalize_type_name(&resolved_ty);
                    if set_contains(&exact_types, &resolved_base, ci) {
                        format!("{resolved_base} ({how})")
                    } else if set_contains(&hierarchy_types, &resolved_base, ci) {
                        confidence = Confidence::Hierarchy;
                        format!("{resolved_base} via hierarchy ({how})")
                    } else {
                        filtered_out += 1;
                        continue;
                    }
                } else {
                    match &call.receiver {
                        Some(recv) => {
                            if let Some((ty, how)) =
                                self.resolve_receiver_type(path, &facts, call, recv, 0)
                            {
                                format!("{ty} ({how})")
                            } else {
                                "unresolved receiver".to_string()
                            }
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

                let enclosing = call
                    .enclosing_symbol
                    .and_then(|idx| facts.symbols.get(idx))
                    .map(|s| match &s.owner_type {
                        Some(o) => format!("{o}.{}", s.name),
                        None => s.name.clone(),
                    })
                    .unwrap_or_else(|| "<top-level>".to_string());

                calls.push(MatchedCall {
                    path: path.clone(),
                    line: call.line,
                    enclosing,
                    confidence,
                    reason,
                    snippet: self.call_snippet(path, call.byte_offset, call.line),
                    sort_rank: 0,
                });
            }
        }

        if owner_type.is_none() && selector_hint {
            self.collect_string_selector_matches(&candidates, symbol, &mut calls);
        }

        calls.sort_by(|a, b| {
            a.confidence
                .cmp(&b.confidence)
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.line.cmp(&b.line))
        });

        let callees = self.collect_outgoing_callees(&defs);
        let suggestions = if defs.is_empty() && calls.is_empty() && filtered_out == 0 {
            self.suggest_similar_names(symbol)
        } else {
            Vec::new()
        };

        Ok(self.build_result(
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
            false,
        ))
    }

    fn explore_single_ident(
        &mut self,
        raw_query: &str,
        ident: &str,
        selector_hint: bool,
        max_results: usize,
        include_source: bool,
    ) -> Result<ExploreResult, String> {
        let candidates = self.search_ident(ident, MAX_SCAN_FILES)?;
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

        if !type_defs.is_empty()
            && sym_defs.iter().all(|d| {
                d.def
                    .owner_type
                    .as_deref()
                    .is_some_and(|o| eq_name(o, ident, ci_any))
            })
        {
            // Type-centric query: return type def + methods + semantic usages.
            let usages = self.collect_type_usages(&candidates, ident);
            let callees = self.collect_outgoing_callees(&sym_defs);
            return Ok(self.build_result(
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
                true,
            ));
        }

        // Otherwise run full symbol search (finds defs + calls).
        self.explore_symbol(
            raw_query,
            None,
            ident,
            None,
            selector_hint,
            max_results,
            include_source,
        )
    }

    fn collect_string_selector_matches(
        &self,
        candidates: &[PathBuf],
        selector: &str,
        calls: &mut Vec<MatchedCall>,
    ) {
        let already: HashSet<(&PathBuf, usize)> = calls.iter().map(|c| (&c.path, c.line)).collect();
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
            for (idx, line_txt) in src.lines().enumerate() {
                let line_num = idx + 1;
                if already.contains(&(path, line_num)) {
                    continue;
                }
                if line_contains_selector_in_string(line_txt, selector) {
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
                    });
                }
            }
        }
        calls.extend(additions);
    }

    fn explore_natural(
        &mut self,
        raw_query: &str,
        tokens: &[String],
        max_results: usize,
        include_source: bool,
    ) -> Result<ExploreResult, String> {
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
                false,
            ));
        }
        let candidates = self.search_any_ident(tokens, MAX_SCAN_FILES)?;
        self.load_files_parallel(&candidates);

        // Score symbols & types by token overlap.
        let mut scored_syms: Vec<(usize, MatchedDef)> = Vec::new();
        let mut type_defs: Vec<(PathBuf, TypeDef)> = Vec::new();

        for path in &candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            for td in &facts.types {
                if tokens.iter().any(|t| td.name.eq_ignore_ascii_case(t)) {
                    type_defs.push((path.clone(), td.clone()));
                }
            }
            for (idx, sym) in facts.symbols.iter().enumerate() {
                let mut score = 0usize;
                for tok in tokens {
                    if sym.name.eq_ignore_ascii_case(tok) {
                        score += 3;
                    } else if sym
                        .owner_type
                        .as_deref()
                        .is_some_and(|o| o.eq_ignore_ascii_case(tok))
                    {
                        score += 2;
                    } else if sym
                        .signature
                        .to_ascii_lowercase()
                        .contains(&tok.to_ascii_lowercase())
                    {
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
                let enclosing = call
                    .enclosing_symbol
                    .and_then(|idx| facts.symbols.get(idx))
                    .map(|s| match &s.owner_type {
                        Some(o) => format!("{o}.{}", s.name),
                        None => s.name.clone(),
                    })
                    .unwrap_or_else(|| "<top-level>".to_string());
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
                });
            }
        }

        let callees = self.collect_outgoing_callees(&defs);
        Ok(self.build_result(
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
            false,
        ))
    }

    fn resolve_receiver_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        depth: u8,
    ) -> Option<(String, String)> {
        if depth > 4 {
            return None;
        }
        match recv {
            ReceiverExpr::This => call
                .enclosing_type
                .as_ref()
                .map(|t| (t.clone(), "this/self".to_string())),
            ReceiverExpr::Constructed(t) => {
                let resolved = resolve_import_alias(facts, t);
                Some((resolved, "new".to_string()))
            }
            ReceiverExpr::Ident(name) => self.resolve_ident_type(
                file_path,
                facts,
                call.enclosing_symbol,
                call.enclosing_type.as_deref(),
                call.byte_offset,
                name,
                depth,
            ),
            ReceiverExpr::FieldChain(parts) => {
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
                for field in &parts[1..] {
                    cur_type = self.resolve_field_type(&cur_type, field, file_path)?;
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
        if depth > 4 {
            return None;
        }
        let ci = facts.lang.is_case_insensitive();
        if name.eq_ignore_ascii_case("this") || name.eq_ignore_ascii_case("self") {
            return enclosing_type.map(|t| (t.to_string(), "this/self".to_string()));
        }

        if let Some(sym_idx) = enclosing_sym
            && let Some(sym) = facts.symbols.get(sym_idx)
        {
            // 1. Local bindings (prefer latest visible binding before `byte_offset`).
            if let Some(binding) = find_visible_local(&sym.locals, name, byte_offset, ci) {
                return self.resolve_type_source(
                    file_path,
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    binding.decl_byte,
                    &binding.source,
                    depth + 1,
                );
            }

            // 2. Method/function parameters.
            for param in &sym.params {
                if eq_name(&param.name, name, ci)
                    && let Some(tr) = &param.type_ref
                {
                    let resolved = resolve_import_alias(facts, tr.effective_type());
                    return Some((resolved, "param".to_string()));
                }
            }
        }

        // 3. Fields on enclosing type (and supertypes).
        if let Some(owner) = enclosing_type
            && let Some(field_ty) = self.resolve_field_type(owner, name, file_path)
        {
            return Some((field_ty, "field".to_string()));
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
            return Some((unaliased, "static".to_string()));
        }

        None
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
        if depth > 4 {
            return None;
        }
        match source {
            TypeSource::Explicit(tr) => Some((
                resolve_import_alias(facts, tr.effective_type()),
                "local".to_string(),
            )),
            TypeSource::Constructed(t) => {
                Some((resolve_import_alias(facts, t), "inferred new".to_string()))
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
                    receiver: Some(receiver.clone()),
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                let (base_ty, _) =
                    self.resolve_receiver_type(file_path, facts, &dummy_call, receiver, depth + 1)?;
                let field_ty = self.resolve_field_type(&base_ty, field, file_path)?;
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
        }
    }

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
        if depth > 4 {
            return None;
        }
        let target_owner = if let Some(recv) = receiver {
            let dummy = CallSite {
                callee_name: method.to_string(),
                receiver: Some(recv.clone()),
                args: Vec::new(),
                enclosing_symbol: enclosing_sym,
                enclosing_type: enclosing_type.map(str::to_string),
                line: 0,
                byte_offset,
            };
            self.resolve_receiver_type(file_path, facts, &dummy, recv, depth + 1)
                .map(|(ty, _)| normalize_type_name(&ty))
        } else {
            None
        };

        // Check current file first to avoid unnecessary ripgrep when helper is local.
        if let Some(ret) =
            find_return_type_in_facts(facts, target_owner.as_deref(), method, arg_count)
        {
            return Some(ret);
        }

        let cache_key = (target_owner.clone(), method.to_string(), arg_count);
        if let Some(cached) = self.return_type_cache.get(&cache_key) {
            return cached.clone();
        }

        // Check all already-loaded files in memory before touching the filesystem.
        for f in self.files.values() {
            if let Some(ret) =
                find_return_type_in_facts(f, target_owner.as_deref(), method, arg_count)
            {
                self.return_type_cache.insert(cache_key, Some(ret.clone()));
                return Some(ret);
            }
        }

        if self.extra_walks_remaining == 0 {
            self.return_type_cache.insert(cache_key, None);
            return None;
        }
        self.extra_walks_remaining -= 1;

        let candidates = self.search_ident(method, MAX_HELPER_FILES).ok()?;
        self.load_files_parallel(&candidates);
        for p in &candidates {
            if let Some(f) = self.files.get(p)
                && let Some(ret) =
                    find_return_type_in_facts(f, target_owner.as_deref(), method, arg_count)
            {
                self.return_type_cache.insert(cache_key, Some(ret.clone()));
                return Some(ret);
            }
        }
        self.return_type_cache.insert(cache_key, None);
        None
    }

    fn resolve_field_type(
        &mut self,
        owner_type: &str,
        field_name: &str,
        hint_file: &Path,
    ) -> Option<String> {
        self.resolve_field_type_rec(owner_type, field_name, hint_file, 0)
    }

    fn resolve_field_type_rec(
        &mut self,
        owner_type: &str,
        field_name: &str,
        hint_file: &Path,
        depth: u8,
    ) -> Option<String> {
        if depth > 3 {
            return None;
        }
        if let Some(facts) = self.files.get(hint_file)
            && let Some(found) = lookup_field_in_facts(facts, owner_type, field_name)
        {
            return Some(found);
        }

        let cache_key = (owner_type.to_string(), field_name.to_string());
        if let Some(cached) = self.field_type_cache.get(&cache_key) {
            return cached.clone();
        }

        // Search already-loaded files in memory first.
        let mut supertypes = Vec::new();
        for facts in self.files.values() {
            let ci = facts.lang.is_case_insensitive();
            if let Some(found) = lookup_field_in_facts(facts, owner_type, field_name) {
                self.field_type_cache.insert(cache_key, Some(found.clone()));
                return Some(found);
            }
            for td in &facts.types {
                if eq_name(&td.name, owner_type, ci) {
                    for sup in &td.supertypes {
                        if !supertypes.contains(sup) {
                            supertypes.push(sup.clone());
                        }
                    }
                }
            }
        }

        if supertypes.is_empty() && self.extra_walks_remaining > 0 {
            self.extra_walks_remaining -= 1;
            if let Ok(candidates) = self.search_ident(owner_type, MAX_HELPER_FILES) {
                self.load_files_parallel(&candidates);
                for p in &candidates {
                    let Some(facts) = self.files.get(p) else {
                        continue;
                    };
                    let ci = facts.lang.is_case_insensitive();
                    if let Some(found) = lookup_field_in_facts(facts, owner_type, field_name) {
                        self.field_type_cache.insert(cache_key, Some(found.clone()));
                        return Some(found);
                    }
                    for td in &facts.types {
                        if eq_name(&td.name, owner_type, ci) {
                            for sup in &td.supertypes {
                                if !supertypes.contains(sup) {
                                    supertypes.push(sup.clone());
                                }
                            }
                        }
                    }
                }
            }
        }

        for sup in supertypes {
            if let Some(found) = self.resolve_field_type_rec(&sup, field_name, hint_file, depth + 1)
            {
                self.field_type_cache.insert(cache_key, Some(found.clone()));
                return Some(found);
            }
        }
        self.field_type_cache.insert(cache_key, None);
        None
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
            let exp_idx = if variadic && idx >= expected.len() {
                expected.len() - 1
            } else {
                idx
            };
            let exp = &expected[exp_idx];
            match self.resolve_arg_type(file_path, facts, call, arg) {
                Some(actual) => {
                    if !types_compatible(&actual, exp) {
                        return None;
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

    fn resolve_arg_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        arg: &ArgExpr,
    ) -> Option<String> {
        match arg {
            ArgExpr::Literal(p) => Some(p.canonical_name().to_string()),
            ArgExpr::Constructed(t) => Some(resolve_import_alias(facts, t)),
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
        }
    }

    fn collect_outgoing_callees(&mut self, defs: &[MatchedDef]) -> Vec<String> {
        let mut out = Vec::new();
        if defs.is_empty() {
            return out;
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

        'outer: for path in ordered_paths {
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
                let label = match &call.receiver {
                    Some(recv) => {
                        if let Some((ty, _)) =
                            self.resolve_receiver_type(path, &facts, call, recv, 0)
                        {
                            format!("{ty}.{}()", call.callee_name)
                        } else {
                            format!("?.{}()", call.callee_name)
                        }
                    }
                    None => format!("{}()", call.callee_name),
                };
                if !out.contains(&label) {
                    out.push(label);
                    if out.len() >= 20 {
                        break 'outer;
                    }
                }
            }
        }

        self.extra_walks_remaining = saved_walks;
        out
    }

    fn collect_type_usages(&self, candidates: &[PathBuf], ident: &str) -> Vec<MatchedCall> {
        let mut usages: Vec<MatchedCall> = Vec::new();
        let mut seen: HashSet<(PathBuf, usize)> = HashSet::new();

        for path in candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            let src = self.sources.get(path).map(String::as_str).unwrap_or("");
            let ci = facts.lang.is_case_insensitive();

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
                        });
                    }
                }

                // 2. Fields / injected dependencies
                for f in &td.fields {
                    if let Some(tr) = &f.type_ref
                        && type_ref_mentions(tr, &local_names, ci)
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
                            .is_some_and(|tr| type_ref_mentions(tr, &local_names, ci))
                    });
                    let in_ret = sym
                        .return_type
                        .as_ref()
                        .is_some_and(|tr| type_ref_mentions(tr, &local_names, ci));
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
                            });
                        }
                    }
                }

                // 4a. Local bindings
                for loc in &sym.locals {
                    let match_kind = match &loc.source {
                        TypeSource::Explicit(tr) if type_ref_mentions(tr, &local_names, ci) => {
                            Some("local")
                        }
                        TypeSource::Constructed(t)
                            if local_names.iter().any(|n| eq_name(t, n, ci)) =>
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
                            });
                        }
                    }
                }
            }

            // 4b. Static calls & constructor invocations
            for call in &facts.calls {
                let reason = match &call.receiver {
                    Some(ReceiverExpr::Constructed(t))
                        if local_names.iter().any(|n| eq_name(t, n, ci)) =>
                    {
                        Some("new")
                    }
                    Some(ReceiverExpr::Ident(t))
                        if local_names.iter().any(|n| eq_name(t, n, ci)) =>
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
                        matches!(a, ArgExpr::Constructed(t) if local_names.iter().any(|n| eq_name(t, n, ci)))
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
                    let enclosing = call
                        .enclosing_symbol
                        .and_then(|idx| facts.symbols.get(idx))
                        .map(|s| match &s.owner_type {
                            Some(o) => format!("{o}.{}", s.name),
                            None => s.name.clone(),
                        })
                        .unwrap_or_else(|| "<top-level>".to_string());
                    usages.push(MatchedCall {
                        path: path.clone(),
                        line: call.line,
                        enclosing,
                        confidence: Confidence::Exact,
                        reason: kind.to_string(),
                        snippet: self.call_snippet(path, call.byte_offset, call.line),
                        sort_rank: 3,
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
        let Ok(paths) = find_candidate_files(&self.root, &pat, &exts, 30) else {
            return Vec::new();
        };
        self.load_files_parallel(&paths);

        let lower_q = ident.to_ascii_lowercase();
        let mut ranked: Vec<(u8, String)> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();

        for p in &paths {
            let Some(facts) = self.files.get(p) else {
                continue;
            };
            let names = facts
                .types
                .iter()
                .map(|t| t.name.as_str())
                .chain(facts.symbols.iter().map(|s| s.name.as_str()));
            for name in names {
                if name.len() < 2 {
                    continue;
                }
                let lower_n = name.to_ascii_lowercase();
                let rank = if lower_n == lower_q {
                    0
                } else if lower_n.starts_with(&lower_q) {
                    1
                } else if lower_n.contains(&lower_q) || lower_q.contains(&lower_n) {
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
        is_type_query: bool,
    ) -> ExploreResult {
        let mut total_lines = 0usize;

        let mut type_results = Vec::new();
        for (idx, (path, td)) in type_defs.iter().take(max_results).enumerate() {
            let mut source = None;
            let want_type_src = include_source && (is_type_query || defs.is_empty());
            if want_type_src
                && idx < 2
                && total_lines < MAX_TOTAL_SOURCE_LINES
                && let Some(src) = self.sources.get(path)
            {
                let start = td.span.start_line;
                let end = td.span.end_line.min(start + MAX_SOURCE_LINES_PER_DEF - 1);
                let lines: Vec<&str> = src
                    .lines()
                    .skip(start.saturating_sub(1))
                    .take(end - start + 1)
                    .collect();
                total_lines += lines.len();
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

        let to_call_result = |c: &MatchedCall| CallResult {
            path: self.rel_path(&c.path),
            line: c.line,
            enclosing: c.enclosing.clone(),
            confidence: c.confidence.label(),
            reason: c.reason.clone(),
            snippet: c.snippet.clone(),
        };

        let mut prod_calls: Vec<&MatchedCall> = Vec::new();
        let mut test_only_calls: Vec<&MatchedCall> = Vec::new();
        for c in calls {
            if is_non_prod_path(Path::new(&self.rel_path(&c.path))) {
                test_only_calls.push(c);
            } else {
                prod_calls.push(c);
            }
        }

        let (call_results, test_call_results, total_prod_calls, total_test_calls) =
            if !prod_calls.is_empty() && !test_only_calls.is_empty() {
                let prod_res = prod_calls
                    .iter()
                    .take(max_results)
                    .map(|c| to_call_result(c))
                    .collect();
                let test_cap = max_results.min(MAX_TEST_RESULTS);
                let test_res = test_only_calls
                    .iter()
                    .take(test_cap)
                    .map(|c| to_call_result(c))
                    .collect();
                (prod_res, test_res, prod_calls.len(), test_only_calls.len())
            } else {
                let main_res = calls.iter().take(max_results).map(to_call_result).collect();
                (main_res, Vec::new(), calls.len(), 0)
            };

        ExploreResult {
            query: raw_query.to_string(),
            symbol: symbol_label.to_string(),
            total_defs: defs.len() + type_defs.len(),
            total_calls: calls.len(),
            filtered_out,
            types: type_results,
            defs: def_results,
            calls: call_results,
            test_calls: test_call_results,
            callees: callees.to_vec(),
            suggestions: suggestions.to_vec(),
            max_results,
            include_source,
            is_type_query,
            total_prod_calls,
            total_test_calls,
        }
    }
}

fn looks_like_file_path(q: &str) -> bool {
    !q.contains(char::is_whitespace)
        && (q.contains('/') || q.contains('\\') || for_path(Path::new(q)).is_some())
}

fn ident_boundary_pattern(ident: &str) -> String {
    let bytes = ident.as_bytes();
    let left = if bytes
        .first()
        .is_some_and(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        r"\b"
    } else {
        r"(?:^|[^A-Za-z0-9_])"
    };
    let right = if bytes
        .last()
        .is_some_and(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        r"\b"
    } else {
        r"(?:$|[^A-Za-z0-9_])"
    };
    format!(r"(?-u){left}{}{right}", regex_escape(ident))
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
        offset = start + 1;
    }
    false
}

fn is_selector_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

fn eq_name(a: &str, b: &str, ci: bool) -> bool {
    if ci {
        a.eq_ignore_ascii_case(b)
    } else {
        a == b
    }
}

fn set_contains(set: &HashSet<String>, name: &str, ci: bool) -> bool {
    if ci {
        set.iter().any(|s| s.eq_ignore_ascii_case(name))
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
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '$')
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
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '$')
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

fn resolve_import_alias(facts: &FileFacts, name: &str) -> String {
    let norm = normalize_type_name(name);
    let ci = facts.lang.is_case_insensitive();
    for imp in &facts.imports {
        if eq_name(&imp.local_name, &norm, ci) {
            return imp.original_name.clone();
        }
    }
    norm
}

fn lookup_field_in_facts(facts: &FileFacts, owner_type: &str, field_name: &str) -> Option<String> {
    let ci = facts.lang.is_case_insensitive();
    for td in &facts.types {
        if !eq_name(&td.name, owner_type, ci) {
            continue;
        }
        for f in &td.fields {
            if eq_name(&f.name, field_name, ci)
                && let Some(tr) = &f.type_ref
            {
                return Some(resolve_import_alias(facts, tr.effective_type()));
            }
        }
    }
    None
}

fn find_return_type_in_facts(
    facts: &FileFacts,
    owner_type: Option<&str>,
    method: &str,
    arg_count: usize,
) -> Option<String> {
    let ci = facts.lang.is_case_insensitive();
    let mut fallback = None;
    for sym in &facts.symbols {
        if !eq_name(&sym.name, method, ci) {
            continue;
        }
        if let Some(owner) = owner_type
            && !sym
                .owner_type
                .as_deref()
                .is_some_and(|o| eq_name(o, owner, ci))
        {
            continue;
        }
        let Some(ret) = &sym.return_type else {
            continue;
        };
        let resolved = resolve_import_alias(facts, ret.effective_type());
        if resolved.is_empty() || resolved == "void" {
            continue;
        }
        if sym.params.len() == arg_count {
            return Some(resolved);
        }
        if fallback.is_none() {
            fallback = Some(resolved);
        }
    }
    fallback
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
        if let Some(tr) = &sym.params[p_idx].type_ref
            && !types_compatible(tr.effective_type(), exp)
        {
            return false;
        }
    }
    true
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

/// Extracts exact type, supertypes/subtypes, producer functions/methods, and holder types
/// from Phase 1 files mentioning `owner`. Returns `(exact_types, hierarchy_types, extra_tokens)`.
fn collect_owner_context(
    owner_files: &[PathBuf],
    loaded: &HashMap<PathBuf, FileFacts>,
    owner: &str,
    queried_symbol: &str,
) -> (HashSet<String>, HashSet<String>, Vec<String>) {
    let mut exact = HashSet::new();
    exact.insert(owner.to_string());
    let mut hierarchy = HashSet::new();

    for path in owner_files {
        let Some(facts) = loaded.get(path) else {
            continue;
        };
        let ci = facts.lang.is_case_insensitive();
        for td in &facts.types {
            if eq_name(&td.name, owner, ci) {
                for sup in &td.supertypes {
                    if !IGNORED_UNIVERSAL_TYPES.contains(&sup.as_str()) {
                        hierarchy.insert(sup.clone());
                    }
                }
            } else if td.supertypes.iter().any(|s| eq_name(s, owner, ci)) {
                hierarchy.insert(td.name.clone());
            }
        }
    }
    hierarchy.remove(owner);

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
            if let Some(ret) = &sym.return_type {
                let ret_name = resolve_import_alias(facts, ret.effective_type());
                if set_contains(&exact, &ret_name, ci) || set_contains(&hierarchy, &ret_name, ci) {
                    extra_set.insert(sym.name.clone());
                }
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
                        break;
                    }
                }
            }
        }
    }

    extra_set.remove(owner);
    let mut extra_tokens: Vec<String> = extra_set.into_iter().collect();
    extra_tokens.sort();
    (exact, hierarchy, extra_tokens)
}
