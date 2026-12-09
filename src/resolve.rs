use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use serde::Serialize;

use crate::ir::{
    ArgExpr, CallSite, FileFacts, LocalBinding, ReceiverExpr, SymbolDef, SymbolKind, TypeDef,
    TypeKind, TypeSource, canonical_primitive_name, normalize_type_name,
};
use crate::lang::{all_extensions, parse_files_parallel};
use crate::search::{
    filter_paths_matching, find_candidate_files, regex_escape, scan_owner_and_symbol,
};

const MAX_OWNER_FILES: usize = 250;
const MAX_OWNER_ONLY_PARSE: usize = 80;
const MAX_SYMBOL_ONLY_FILES: usize = 600;
const MAX_SCAN_FILES: usize = 250;
const MAX_HELPER_FILES: usize = 40;
const MAX_EXTRA_WALKS: usize = 3;
const MAX_SOURCE_LINES_PER_DEF: usize = 80;
const MAX_TOTAL_SOURCE_LINES: usize = 200;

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
    pub callees: Vec<String>,
    #[serde(skip)]
    max_results: usize,
    #[serde(skip)]
    include_source: bool,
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
        if self.filtered_out > 0 {
            let _ = writeln!(
                out,
                "# {} — {} def(s), {} call(s) (filtered {} other '{}' call(s))",
                self.query, self.total_defs, self.total_calls, self.filtered_out, self.symbol
            );
        } else {
            let _ = writeln!(
                out,
                "# {} — {} def(s), {} call(s)",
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
            out.push_str("\n## Calls\n");
            for c in &self.calls {
                let _ = writeln!(
                    out,
                    "- {}:{} in `{}` [{}: {}]\n  {}",
                    c.path, c.line, c.enclosing, c.confidence, c.reason, c.snippet
                );
            }
            if self.total_calls > self.calls.len() {
                let _ = writeln!(
                    out,
                    "- ... ({} more calls truncated by max_results={})",
                    self.total_calls - self.calls.len(),
                    self.max_results
                );
            }
        }

        if !self.callees.is_empty() {
            out.push_str("\n## Callees\n");
            let shown: Vec<&str> = self.callees.iter().take(20).map(String::as_str).collect();
            let _ = writeln!(out, "- {}", shown.join(", "));
        }

        if self.include_source && (!self.defs.is_empty() || !self.types.is_empty()) {
            let has_any_src = self.defs.iter().any(|d| d.source.is_some())
                || self.types.iter().any(|t| t.source.is_some());
            if has_any_src {
                out.push_str("\n## Source\n");
                let mut total_lines = 0usize;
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
                if self.defs.is_empty() {
                    for t in &self.types {
                        let Some(src) = &t.source else { continue };
                        let _ = writeln!(out, "### {}", t.path);
                        for (offset, line_txt) in src.lines().enumerate() {
                            let _ = writeln!(out, "{:>4}: {line_txt}", t.start_line + offset);
                        }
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
    SingleIdent(String),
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
            req.max_results,
            req.include_source,
        ),
        ParsedQuery::SingleIdent(ident) => {
            session.explore_single_ident(&req.query, &ident, req.max_results, req.include_source)
        }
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
        if let Some((owner, sym)) = split_qualified_name(trimmed) {
            return ParsedQuery::Qualified {
                owner_type: Some(owner),
                symbol: sym,
                arg_types: None,
            };
        }
        if is_identifier(trimmed) {
            return ParsedQuery::SingleIdent(trimmed.to_string());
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
        return ParsedQuery::SingleIdent(tok.clone());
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
        raw.split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.' && c != ':')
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
            extra_walks_remaining: MAX_EXTRA_WALKS,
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
        let pat = format!(r"(?-u)\b{}\b", regex_escape(ident));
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
        let alts: Vec<String> = idents.iter().map(|s| regex_escape(s)).collect();
        let pat = format!(r"(?-u)\b({})\b", alts.join("|"));
        find_candidate_files(&self.root, &pat, &exts, max_files)
    }

    fn rel_path(&self, path: &Path) -> String {
        path.strip_prefix(&self.root)
            .unwrap_or(path)
            .to_string_lossy()
            .into_owned()
    }

    fn explore_symbol(
        &mut self,
        raw_query: &str,
        owner_type: Option<&str>,
        symbol: &str,
        arg_types: Option<&[String]>,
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
            for p in scan.owner_only.iter().take(MAX_OWNER_ONLY_PARSE) {
                owner_parse_list.push(p.clone());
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
            symbol_candidates.sort();
            symbol_candidates.dedup();
            (symbol_candidates, exact, hierarchy)
        } else {
            let candidates = self.search_ident(symbol, MAX_SCAN_FILES)?;
            self.load_files_parallel(&candidates);
            (candidates, HashSet::new(), HashSet::new())
        };

        let mut defs: Vec<MatchedDef> = Vec::new();
        for path in &candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            for (idx, sym) in facts.symbols.iter().enumerate() {
                if sym.name != symbol {
                    continue;
                }
                if let Some(owner) = owner_type {
                    let sym_owner = sym.owner_type.as_deref().unwrap_or("");
                    let matches_owner = sym_owner == owner
                        || sym.trait_name.as_deref() == Some(owner)
                        || exact_types.contains(sym_owner)
                        || hierarchy_types.contains(sym_owner);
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

        // If `UserService.UserService(...)` wasn't matched as owner+method, also allow constructors
        // where `owner_type == symbol` already works above, or `Type.new`.
        let mut calls: Vec<MatchedCall> = Vec::new();
        let mut filtered_out = 0usize;

        for path in &candidates {
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            for call in &facts.calls {
                if call.callee_name != symbol {
                    continue;
                }
                // Check receiver / owner type match.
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
                    if exact_types.contains(&resolved_base) {
                        format!("{resolved_base} ({how})")
                    } else if hierarchy_types.contains(&resolved_base) {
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

                // Check overload arg types if specified.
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
                    snippet: call.snippet.clone(),
                });
            }
        }

        calls.sort_by(|a, b| {
            a.confidence
                .cmp(&b.confidence)
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.line.cmp(&b.line))
        });

        let callees = self.collect_outgoing_callees(&defs);

        Ok(self.build_result(
            raw_query,
            symbol,
            &defs,
            &[],
            &calls,
            filtered_out,
            &callees,
            max_results,
            include_source,
        ))
    }

    fn explore_single_ident(
        &mut self,
        raw_query: &str,
        ident: &str,
        max_results: usize,
        include_source: bool,
    ) -> Result<ExploreResult, String> {
        let candidates = self.search_ident(ident, MAX_SCAN_FILES)?;
        self.load_files_parallel(&candidates);

        let mut type_defs: Vec<(PathBuf, TypeDef)> = Vec::new();
        let mut sym_defs: Vec<MatchedDef> = Vec::new();
        for path in &candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            for td in &facts.types {
                if td.name == ident {
                    type_defs.push((path.clone(), td.clone()));
                }
            }
            for (idx, sym) in facts.symbols.iter().enumerate() {
                if sym.name == ident || sym.owner_type.as_deref() == Some(ident) {
                    sym_defs.push(MatchedDef {
                        path: path.clone(),
                        sym_idx: idx,
                        def: sym.clone(),
                    });
                }
            }
        }

        if !type_defs.is_empty()
            && sym_defs
                .iter()
                .all(|d| d.def.owner_type.as_deref() == Some(ident))
        {
            // Type-centric query: return type def + methods + occurrences.
            let callees = self.collect_outgoing_callees(&sym_defs);
            return Ok(self.build_result(
                raw_query,
                ident,
                &sym_defs,
                &type_defs,
                &[],
                0,
                &callees,
                max_results,
                include_source,
            ));
        }

        // Otherwise run full symbol search (finds defs + calls).
        self.explore_symbol(raw_query, None, ident, None, max_results, include_source)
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
                max_results,
                include_source,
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
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            for call in &facts.calls {
                if !tokens.contains(&call.callee_name) {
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
                    snippet: call.snippet.clone(),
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
            max_results,
            include_source,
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
        if name == "this" || name == "self" {
            return enclosing_type.map(|t| (t.to_string(), "this/self".to_string()));
        }

        if let Some(sym_idx) = enclosing_sym
            && let Some(sym) = facts.symbols.get(sym_idx)
        {
            // 1. Local bindings (prefer latest visible binding before `byte_offset`).
            if let Some(binding) = find_visible_local(&sym.locals, name, byte_offset) {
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
                if param.name == name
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

        // 4. Static/associated call on a type name (`UserService.save()` or `US.save()`).
        let unaliased = resolve_import_alias(facts, name);
        if facts.types.iter().any(|t| t.name == unaliased)
            || facts.imports.iter().any(|i| i.local_name == name)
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
                    snippet: String::new(),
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
                snippet: String::new(),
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
            if let Some(found) = lookup_field_in_facts(facts, owner_type, field_name) {
                self.field_type_cache.insert(cache_key, Some(found.clone()));
                return Some(found);
            }
            for td in &facts.types {
                if td.name == owner_type {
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
                    if let Some(found) = lookup_field_in_facts(facts, owner_type, field_name) {
                        self.field_type_cache.insert(cache_key, Some(found.clone()));
                        return Some(found);
                    }
                    for td in &facts.types {
                        if td.name == owner_type {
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
        for d in defs {
            let Some(facts) = self.files.get(&d.path).cloned() else {
                continue;
            };
            for call in &facts.calls {
                if call.enclosing_symbol != Some(d.sym_idx) {
                    continue;
                }
                let label = match &call.receiver {
                    Some(recv) => {
                        if let Some((ty, _)) =
                            self.resolve_receiver_type(&d.path, &facts, call, recv, 0)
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
                }
            }
        }
        out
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
        max_results: usize,
        include_source: bool,
    ) -> ExploreResult {
        let mut total_lines = 0usize;

        let mut type_results = Vec::new();
        for (idx, (path, td)) in type_defs.iter().take(max_results).enumerate() {
            let mut source = None;
            if include_source
                && defs.is_empty()
                && idx < 3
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

        let mut def_results = Vec::new();
        for (idx, d) in defs.iter().take(max_results).enumerate() {
            let mut source = None;
            let mut truncated = 0usize;
            if include_source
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

        let call_results = calls
            .iter()
            .take(max_results)
            .map(|c| CallResult {
                path: self.rel_path(&c.path),
                line: c.line,
                enclosing: c.enclosing.clone(),
                confidence: c.confidence.label(),
                reason: c.reason.clone(),
                snippet: c.snippet.clone(),
            })
            .collect();

        ExploreResult {
            query: raw_query.to_string(),
            symbol: symbol_label.to_string(),
            total_defs: defs.len() + type_defs.len(),
            total_calls: calls.len(),
            filtered_out,
            types: type_results,
            defs: def_results,
            calls: call_results,
            callees: callees.to_vec(),
            max_results,
            include_source,
        }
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
) -> Option<&'a LocalBinding> {
    locals
        .iter()
        .filter(|b| {
            b.name == name && b.decl_byte < byte_offset && byte_offset <= b.scope_span.end_byte
        })
        .max_by_key(|b| b.decl_byte)
}

fn resolve_import_alias(facts: &FileFacts, name: &str) -> String {
    let norm = normalize_type_name(name);
    for imp in &facts.imports {
        if imp.local_name == norm {
            return imp.original_name.clone();
        }
    }
    norm
}

fn lookup_field_in_facts(facts: &FileFacts, owner_type: &str, field_name: &str) -> Option<String> {
    for td in &facts.types {
        if td.name != owner_type {
            continue;
        }
        for f in &td.fields {
            if f.name == field_name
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
    let mut fallback = None;
    for sym in &facts.symbols {
        if sym.name != method {
            continue;
        }
        if let Some(owner) = owner_type
            && sym.owner_type.as_deref() != Some(owner)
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
        for td in &facts.types {
            if td.name == owner {
                for sup in &td.supertypes {
                    if !IGNORED_UNIVERSAL_TYPES.contains(&sup.as_str()) {
                        hierarchy.insert(sup.clone());
                    }
                }
            } else if td.supertypes.iter().any(|s| s == owner) {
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
        for sym in &facts.symbols {
            if sym.owner_type.as_deref() == Some(owner) || sym.name == queried_symbol {
                continue;
            }
            if GENERIC_PRODUCER_NAMES.contains(&sym.name.as_str()) || sym.name.len() < 3 {
                continue;
            }
            if let Some(ret) = &sym.return_type {
                let ret_name = resolve_import_alias(facts, ret.effective_type());
                if exact.contains(&ret_name) || hierarchy.contains(&ret_name) {
                    extra_set.insert(sym.name.clone());
                }
            }
        }
        for td in &facts.types {
            if td.name == owner || IGNORED_UNIVERSAL_TYPES.contains(&td.name.as_str()) {
                continue;
            }
            for f in &td.fields {
                if let Some(tr) = &f.type_ref {
                    let f_ty = resolve_import_alias(facts, tr.effective_type());
                    if exact.contains(&f_ty) || hierarchy.contains(&f_ty) {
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
