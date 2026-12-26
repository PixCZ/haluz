//! Query modes besides a symbol: identifiers, selectors, phrases, Lombok builders, MyBatis
//! mappers, config keys, several terms and natural language.

use super::sql::{sql_change, sql_statements};
use super::*;
use crate::lang::web::is_component;
use crate::search::cancelled;
use crate::vfs::walk_builder;

/// Android's resource kinds whose resource is a whole file, by its directory under `res/`.
const RES_DIRS: &[&str] = &[
    "layout",
    "drawable",
    "mipmap",
    "menu",
    "navigation",
    "xml",
    "raw",
    "anim",
    "animator",
    "font",
    "transition",
    "color",
];

/// Matches the resource name `name`, whose dots the code writes as `_`.
fn res_pattern(name: &str) -> String {
    regex_escape(&name.replace('.', "_")).replace('_', "[._]")
}

/// The last part of a key with spaces, `New API key` of `common.New API key`: the text after the
/// first word's dots, so a key's own `.` (`common.Sure? Yes.`) stays in it.
pub(super) fn spaced_key(query: &str) -> Option<&str> {
    let (first, _) = query.trim().split_once(' ')?;
    let (path, _) = first.rsplit_once('.')?;
    let parts = |c: char| c.is_alphanumeric() || matches!(c, '_' | '-' | '.');
    (!path.is_empty() && path.chars().all(parts)).then(|| &query.trim()[path.len() + 1..])
}

/// Whether a configuration file under `root` has the key with spaces `query`.
pub(crate) fn has_spaced_key(root: &Path, query: &str) -> bool {
    spaced_key(query).is_some()
        && QuerySession::new(root.to_path_buf())
            .config_key_lookup(query, query, 1, false)
            .is_ok_and(|found| found.is_some_and(|f| f.total_defs > 0))
}

/// Android's `R.string.title`, in XML `@string/title`, as `string.title`.
pub(super) fn android_resource(query: &str) -> Option<String> {
    const IN_FILES: &[&str] = &[
        "id", "string", "dimen", "style", "plurals", "array", "bool", "integer", "attr",
    ];
    let q = query.trim();
    let (kind, name) = match q.strip_prefix('@') {
        Some(x) => x.trim_start_matches('+').split_once('/')?,
        None => q.strip_prefix("R.")?.split_once('.')?,
    };
    (IN_FILES.contains(&kind) || RES_DIRS.contains(&kind)).then(|| format!("{kind}.{name}"))
}

/// `typedef int id_t;`, `using Id = int;`, Swift's and Scala's nested `typealias Id = Int`.
fn is_alias(sym: &SymbolDef) -> bool {
    let mut words = sym.signature.split_whitespace();
    let keyword = |w: &str| {
        [
            "typedef",
            "using",
            "typealias",
            "type",
            "opaque",
            "associatedtype",
        ]
        .contains(&w)
    };
    sym.kind == SymbolKind::Variable && words.by_ref().take(3).any(keyword)
}

impl QuerySession {
    pub(super) fn explore_single_ident(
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
        let capped = scan.total_matched > scan.files.len();
        let mut candidates = scan.files;
        self.load_files_parallel(&candidates);
        if let Some(pkg) = &self.go_pkg {
            candidates.retain(|p| pkg.quals.contains_key(p));
        }
        let outside = |p: &Path| (self.go_pkg.as_ref()).is_some_and(|g| !g.declares_in(p));

        let mut type_defs: Vec<(PathBuf, TypeDef)> = Vec::new();
        let mut sym_defs: Vec<MatchedDef> = Vec::new();
        let mut ci_any = false;
        for path in &candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            if self.only_home && self.prefer_path.as_ref() != Some(path) {
                continue;
            }
            let ci = facts.lang.is_case_insensitive();
            if ci {
                ci_any = true;
            }
            if outside(path) {
                continue;
            }
            // A Vue component's options object, not a class in its file: the component's own row
            // stands for it.
            let options = |td: &TypeDef| {
                is_component(path)
                    && (self
                        .sources
                        .get(path)
                        .and_then(|s| s.get(td.span.start_byte..)))
                    .is_some_and(|s| s.starts_with('{'))
            };
            for td in &facts.types {
                if eq_name(&td.name, ident, ci) && !options(td) {
                    type_defs.push((path.clone(), td.clone()));
                }
            }
            for (idx, sym) in facts.symbols.iter().enumerate() {
                if eq_name(&sym.name, ident, ci)
                    && (self.go_pkg.is_none() || sym.owner_type.is_none())
                    || sym
                        .owner_type
                        .as_deref()
                        .is_some_and(|o| eq_name(o, ident, ci))
                {
                    sym_defs.push(MatchedDef::new(path, idx, sym));
                }
            }
        }

        // `Option.None` is no enum's entry `None`.
        if self.kotlin_outer(raw_query, ident).is_some() {
            sym_defs.retain(|d| d.def.owner_type.as_deref() == Some(ident));
        }

        // `Store` where `Store` is `import { Storage as Store }`: answer for `Storage`.
        if type_defs.is_empty()
            && sym_defs.is_empty()
            && let Some(orig) = self.import_alias_target(ident)?
        {
            // Rust: the one function the alias names, of several called `orig`.
            let given = self.prefer_path.clone();
            if given.is_none() {
                let found = self.search_ident(&orig, MAX_SCAN_FILES)?;
                self.load_files_parallel(&found.files);
                self.prefer_path = rules::alias_home(self.files.values(), ident, &orig);
                self.only_home = self.prefer_path.is_some();
            }
            let res = self.explore_single_ident(
                raw_query,
                &orig,
                selector_hint,
                max_results,
                include_source,
            );
            self.prefer_path = given;
            self.only_home = false;
            let mut res = res?;
            res.query = format!("{raw_query} (`{ident}` is an import alias of `{orig}`)");
            return Ok(res);
        }

        if !type_defs.is_empty()
            && sym_defs.iter().all(|d| {
                // A `describe('UserService')` test block is titled by the type but owns nothing;
                // `ALTER TABLE orders ..` is the table's.
                d.def.kind == SymbolKind::Test
                    || is_alias(&d.def)
                    || self.is_sql_alter(d)
                    || d.def
                        .owner_type
                        .as_deref()
                        .is_some_and(|o| eq_name(o, ident, ci_any))
            })
        {
            // Type-centric query: return type def + methods + semantic usages.
            sym_defs.retain(|d| d.def.kind != SymbolKind::Test);
            let selectors = self.selectors(ident);
            if !selectors.is_empty() {
                // `loadComponent: () => import('./shop.component')` names the file only.
                for (path, _) in &type_defs {
                    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or(ident);
                    for p in self.search_ident(stem, MAX_SCAN_FILES)?.files {
                        if !candidates.contains(&p) {
                            candidates.push(p);
                        }
                    }
                }
                self.load_files_parallel(&candidates);
            }
            candidates.extend(self.mapper_xml_files(&candidates, ident));
            let mut usages = self.collect_type_usages(&candidates, ident);
            self.keep_kotlin_nested(raw_query, ident, &mut usages);
            self.ts_class_uses(&candidates, ident, &type_defs, &mut usages);
            let classes: Vec<(PathBuf, usize)> = (type_defs.iter())
                .filter(|(p, _)| self.files.get(p).is_some_and(|f| f.lang == LangId::Python))
                .map(|(p, t)| (p.clone(), t.span.start_byte))
                .collect();
            if !classes.is_empty() {
                self.python_name_uses(&candidates, ident, &classes, &mut usages);
                self.sort_usages(&mut usages);
            }
            let (callees, callee_defs, domain_callees) =
                self.collect_outgoing_callees(&sym_defs, max_results);
            self.add_indirect_subtypes(&mut usages)?;
            self.add_go_implementers(&type_defs, &mut usages)?;
            for (path, td) in &type_defs {
                if let Some(facts) = self.files.get(path) {
                    sym_defs.extend(self.symbolless_members(facts, td));
                }
            }
            // An import alias above has asked for another name.
            self.naming = (candidates, capped);
            let left = self.unclassified(ident, &sym_defs, &type_defs, &usages);
            let mut res = self
                .build_result(
                    raw_query,
                    ident,
                    max_results,
                    include_source,
                    Answer {
                        defs: &sym_defs,
                        type_defs: &type_defs,
                        calls: &usages,
                        callees: &callees,
                        kind: ResultKind::TypeUsages,
                        ..Answer::default()
                    },
                )
                .with_callee_defs(callee_defs, domain_callees);
            res.unclassified = vec![left];
            // A template uses an Angular class by its selector or pipe name.
            // Another function of that name is not the class.
            let focus = self.prefer_path.take();
            for sel in selectors {
                self.prefer_path = type_defs.first().map(|(p, _)| p.clone());
                let uses =
                    self.explore_symbol(&sel, None, &sel, None, false, max_results, include_source);
                self.prefer_path.clone_from(&focus);
                let uses = uses?;
                res.total_calls += uses.total_calls;
                for (all, extra) in [
                    (&mut res.calls, uses.calls),
                    (&mut res.test_calls, uses.test_calls),
                ] {
                    for mut u in extra {
                        if u.confidence == "unresolved"
                            || self.plain_call(&u.path, u.line, &sel)
                            || all.iter().any(|c| c.path == u.path && c.line == u.line)
                        {
                            res.total_calls = res.total_calls.saturating_sub(1);
                        } else {
                            u.reason = match u.reason.as_str() {
                                "direct call" => format!("template `{sel}`"),
                                r => format!("`{sel}`: {r}"),
                            };
                            all.push(u);
                        }
                    }
                }
            }
            return Ok(res);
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
        // The type's own uses, whatever else shares its name (`Order Order { get; }`, a method
        // `Handler()`, a UI component), and those of a type no file defines any more (deleted with
        // its file). Its calls (`new X()`, `X()`) the search above judged.
        // So with an alias, a type kept as a symbol (`typedef unsigned id_t;`).
        if !type_defs.is_empty() || sym_defs.iter().all(|d| is_alias(&d.def)) {
            if !type_defs.is_empty() {
                candidates.extend(self.mapper_xml_files(&candidates, ident));
            }
            // Of a list already cut, the rest is not to come back as a weaker row.
            let cut = res.total_calls > res.calls.len() + res.test_calls.len();
            let mut usages = self.collect_type_usages(&candidates, ident);
            self.keep_kotlin_nested(raw_query, ident, &mut usages);
            if !type_defs.is_empty() {
                self.ts_class_uses(&candidates, ident, &type_defs, &mut usages);
            }
            usages.retain(|u| {
                let weak = matches!(u.reason.as_str(), "variable" | "class ref");
                u.reason != "new" && !(cut && weak)
            });
            for left in &mut res.unclassified {
                usages.iter().for_each(|u| left.account(&u.path, u.line));
                (type_defs.iter()).for_each(|(path, t)| left.account_def(path, &t.name, &t.span));
            }
            let uses = self.build_result(
                raw_query,
                ident,
                max_results,
                include_source,
                Answer {
                    type_defs: &type_defs,
                    calls: &usages,
                    kind: ResultKind::TypeUsages,
                    ..Answer::default()
                },
            );
            if !uses.is_empty() {
                res.absorb(uses);
            }
        }
        Ok(res)
    }

    /// Whether the line uses `name` in code only, not as a template's tag, attribute or pipe.
    fn plain_call(&self, path: &str, line: usize, name: &str) -> bool {
        let path = self.root.join(path);
        let (Some(f), Some(src)) = (self.files.get(&path), self.sources.get(&path)) else {
            return false;
        };
        let mut sites = (f.calls.iter().chain(&f.method_refs))
            .filter(|c| c.line == line && c.callee_name == name)
            .peekable();
        sites.peek().is_some() && sites.all(|c| {
            let (before, at) = src.split_at_checked(c.byte_offset).unwrap_or_default();
            let pipe = before.trim_end();
            !(before.ends_with('<')
                || pipe.ends_with('|') && !pipe.ends_with("||")
                || at.starts_with(['<', '[', '*'])
                || matches!(&c.receiver, Some(ReceiverExpr::Constructed(t)) if t.starts_with('<')))
        })
    }

    pub(super) fn collect_string_selector_matches(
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
            let page = facts.lang == LangId::Html;
            if !facts.lang.is_ts_js() && !page {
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
                let has = |words: &[&str]| words.iter().any(|h| line_txt.contains(h));
                if hook_only && !has(&["Id(", "data-", "'#", "\"#"]) {
                    continue;
                }
                // A page's inline script; its markup gives calls.
                if page && !has(&["Id(", "('#", "(\"#", "('.", "(\"."]) {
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
                        .map(|s| s.qualified_name())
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

    pub(super) fn try_literal_phrase_search(
        &mut self,
        raw_query: &str,
        only: Option<&Path>,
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

        let files = if let Some(file) = only {
            vec![file.to_path_buf()]
        } else {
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
            scan.files
        };
        let mut code_files: Vec<PathBuf> = Vec::new();
        for p in &files {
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
        for path in &files {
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
                                .map(|s| s.qualified_name())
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
            max_results,
            include_source,
            Answer {
                calls: &phrase_matches,
                kind: ResultKind::TextMatches,
                ..Answer::default()
            },
        )))
    }

    /// `Domain.DomainBuilder` / `DomainBuilder`: the builder methods and `Domain.builder()` that
    /// the Lombok extractor synthesises (the builder type itself is not declared anywhere).
    pub(super) fn lombok_builder_lookup(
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
                    defs.push(MatchedDef::new(path, idx, sym));
                }
            }
        }
        if defs.is_empty() {
            return Ok(None);
        }
        Ok(Some(self.build_result(
            &req.query,
            name,
            req.max_results,
            req.include_source,
            Answer {
                defs: &defs,
                ..Answer::default()
            },
        )))
    }

    /// The `<select id="member">` of the mapper whose `namespace` ends in `owner`.
    pub(super) fn mapper_xml_defs(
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
                    defs.push(MatchedDef::new(path, idx, sym));
                }
            }
        }
        if defs.is_empty() {
            return Ok(None);
        }
        Ok(Some(self.build_result(
            &req.query,
            member,
            req.max_results,
            req.include_source,
            Answer {
                defs: &defs,
                ..Answer::default()
            },
        )))
    }

    /// The MyBatis mapper files that name `word`, a Java class or field, or a table; loaded.
    pub(super) fn mapper_xml_files(&mut self, named_in: &[PathBuf], word: &str) -> Vec<PathBuf> {
        let mapped = (named_in.iter().filter_map(|p| self.files.get(p)))
            .any(|f| matches!(f.lang, LangId::Java | LangId::Kotlin | LangId::Sql));
        if !mapped {
            return Vec::new();
        }
        let files = find_candidate_files(&self.root, &word_pattern(word), &["xml"], MAX_SCAN_FILES)
            .and_then(|scan| filter_paths_matching(&scan.files, r"<mapper\s", MAX_SCAN_FILES))
            .unwrap_or_default();
        self.load_files_parallel(&files);
        files
    }

    /// Where the mapper files `xml` name the property `name` of one of `classes` or, where SQL
    /// defines it in `fields`, the column `name` of those tables.
    pub(super) fn mapper_xml_members(
        &self,
        xml: &[PathBuf],
        name: &str,
        fields: &[MatchedDef],
        classes: &HashSet<String>,
    ) -> Vec<MatchedCall> {
        let mut rows: Vec<MatchedCall> = Vec::new();
        let owners: HashSet<&str> = (fields.iter())
            .filter_map(|d| d.def.owner_type.as_deref())
            .chain(classes.iter().map(String::as_str))
            .collect();
        let column =
            (fields.iter().filter_map(|d| self.files.get(&d.path))).any(|f| f.lang == LangId::Sql);
        for path in xml {
            let (Some(facts), Some(src)) = (self.files.get(path), self.sources.get(path)) else {
                continue;
            };
            // `#{id}` of a class not written is another's where the file never names an owner.
            if !owners.iter().any(|o| has_word(src, o)) {
                continue;
            }
            let mut row = |line: usize, enclosing, sure: bool, reason: &str| {
                if rows.iter().any(|x| x.path == *path && x.line == line) {
                    return;
                }
                rows.push(MatchedCall {
                    path: path.clone(),
                    line,
                    enclosing,
                    confidence: match sure {
                        true => Confidence::Probable,
                        false => Confidence::Unresolved,
                    },
                    reason: reason.to_string(),
                    snippet: line_snippet_1based(src, line),
                    sort_rank: 3,
                    arity: None,
                });
            };
            for r in facts.method_refs.iter().filter(|r| r.callee_name == name) {
                let sure = match &r.receiver {
                    Some(ReceiverExpr::Cast(c)) if owners.contains(c.as_str()) => true,
                    Some(_) => continue,
                    None => false,
                };
                row(r.line, enclosing_label(facts, r), sure, "mapper property");
            }
            if column {
                for (i, _) in src.lines().enumerate().filter(|(_, l)| has_word(l, name)) {
                    row(i + 1, "<mapper>".to_string(), false, "mapper column");
                }
            }
        }
        rows
    }

    /// `server.port`, `build-app`, `UserMapper`: definitions in configuration files (the key, a
    /// job, a mapper id) and uses of the name in them, plus its textual uses in the code
    /// (`@Value("${server.port}")`). None when no configuration file has it.
    pub(super) fn config_key_lookup(
        &mut self,
        raw_query: &str,
        key: &str,
        max_results: usize,
        include_source: bool,
    ) -> Result<Option<ExploreResult>, String> {
        let q = key.trim();
        let android = android_resource(q);
        let q = android.as_deref().unwrap_or(q);
        let key_like = q.len() >= 2
            && q.chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '-' | '@' | '/' | '*'));
        let spaced = spaced_key(q);
        if !key_like && spaced.is_none() {
            return Ok(None);
        }
        let last = spaced.unwrap_or_else(|| q.rsplit('.').next().unwrap_or(q));
        // `R.style.Theme_App` is `<style name="Theme.App">`.
        let (pat, flat) = match android.is_some() {
            true => {
                let name = q.split_once('.').map_or(q, |(_, n)| n);
                (res_pattern(name), q.replace('.', "_"))
            }
            false => (regex_escape(last), String::new()),
        };
        let exts: Vec<&str> = crate::lang::all_languages()
            .iter()
            .filter(|l| l.id.is_config())
            .flat_map(|l| l.extensions.iter().copied())
            .collect();
        let scan = find_candidate_files_in(&self.root, &pat, &exts, MAX_SCAN_FILES, true)?;
        self.load_files_parallel(&scan.files);
        let mut defs: Vec<MatchedDef> = Vec::new();
        let mut calls: Vec<MatchedCall> = Vec::new();
        for path in &scan.files {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            for (idx, sym) in facts.symbols.iter().enumerate() {
                let full = sym.qualified_name();
                if android.is_some() {
                    let res = path.extension().is_some_and(|x| x == "xml")
                        && path.components().any(|c| c.as_os_str() == "res");
                    let full = full.replace('.', "_");
                    if res && (full == flat || full.ends_with(&format!("_{flat}"))) {
                        defs.push(MatchedDef::new(path, idx, sym));
                    }
                } else if full == q
                    || full.ends_with(&format!(".{q}"))
                    || (!q.contains('.') && sym.name == q)
                {
                    defs.push(MatchedDef::new(path, idx, sym));
                }
            }
            for call in facts.calls.iter().filter(|c| c.callee_name == q) {
                calls.push(self.match_at(
                    path,
                    call,
                    "<config>".to_string(),
                    Confidence::Exact,
                    "config reference",
                ));
            }
        }
        if android.is_some() {
            defs.extend(self.android_defs(q)?);
            // A nested class `R` of the code.
            calls.clear();
        }
        if defs.is_empty() && calls.is_empty() {
            return Ok(None);
        }
        if android.is_some() {
            let of = q.split_once('.').map_or(q, |(kind, _)| kind);
            let named = defs.first().map(|d| format!("{of}.{}", d.def.name));
            calls = self.android_uses(named.as_deref().unwrap_or(q))?;
        } else if let Some(own) = spaced {
            // `tr.common["New API key"]`, `t("New API key", { ns: "common" })`.
            let uses = [format!("\"{own}\""), format!("'{own}'")];
            calls.extend(self.literal_uses(own, &uses, &all_extensions())?);
        }
        // `.base: &base` is a key and an anchor on one line: list it once, as the name asked for.
        defs.sort_by_key(|d| d.def.name != q);
        let mut seen: HashSet<(PathBuf, usize)> = HashSet::new();
        defs.retain(|d| seen.insert((d.path.clone(), d.def.span.start_line)));
        let mut res = self.build_result(
            raw_query,
            q,
            max_results,
            include_source,
            Answer {
                defs: &defs,
                calls: &calls,
                ..Answer::default()
            },
        );
        if android.is_some() {
            return Ok(Some(res));
        }
        // `@Value("${server.port}")`: the key as text in the code; a plain word (`version`) only
        // as a placeholder or a whole string.
        let text = if q.contains('.') {
            format!("\"{q}\"")
        } else {
            format!("'${{{q}}}' '${{{q}:' '\"{q}\"'")
        };
        if let Some(lit) =
            self.try_literal_phrase_search(&text, None, max_results, include_source)?
        {
            res.absorb(lit);
        }
        Ok(Some(res))
    }

    /// Where an Android resource no value file names is defined: `id.title` by the view that
    /// writes `@+id/title`, `layout.main` by the file `res/layout*/main.xml`.
    fn android_defs(&mut self, resource: &str) -> Result<Vec<MatchedDef>, String> {
        let Some((kind, name)) = resource.split_once('.') else {
            return Ok(Vec::new());
        };
        let def = |path: &Path, line: usize, signature: String| {
            let sym = SymbolDef {
                name: name.to_string(),
                owner_type: Some(kind.to_string()),
                kind: SymbolKind::Variable,
                signature,
                span: Span {
                    start_line: line,
                    end_line: line,
                    ..Default::default()
                },
                ..Default::default()
            };
            MatchedDef::new(path, usize::MAX, &sym)
        };
        if kind == "id" {
            let written = format!("@+id/{name}");
            let pat = regex_escape(&written);
            let scan = find_candidate_files(&self.root, &pat, &["xml"], MAX_SCAN_FILES)?;
            self.load_files_parallel(&scan.files);
            let mut out = Vec::new();
            for path in &scan.files {
                let src = self.sources.get(path).map_or("", String::as_str);
                // `app:layout_below="@+id/title"` names the view, `android:id=` is on it.
                let own = |l: &str| {
                    word_hits(l, &written, false, false)
                        .any(|at| l[..at].ends_with("android:id=\""))
                };
                let lines = src.lines().enumerate().filter(|(_, l)| own(l));
                out.extend(lines.map(|(i, l)| def(path, i + 1, l.trim().to_string())));
            }
            return Ok(out);
        }
        if !RES_DIRS.contains(&kind) {
            return Ok(Vec::new());
        }
        // An image or a font too, which no search of contents reaches.
        let mut files: Vec<PathBuf> = walk_builder(&self.root, false)
            .build()
            .take_while(|_| !cancelled())
            .filter_map(|e| Some(e.ok()?.into_path()))
            .collect();
        files.sort();
        let named = |p: &&PathBuf| {
            let dir = |p: Option<&Path>| p?.file_name()?.to_str().map(str::to_string);
            let of = dir(p.parent()).is_some_and(|d| d.split('-').next() == Some(kind));
            of && dir(p.parent().and_then(Path::parent)).as_deref() == Some("res")
                && dir(Some(p)).is_some_and(|f| f.split('.').next() == Some(name))
        };
        Ok(files
            .iter()
            .filter(named)
            .map(|p| def(p, 1, format!("@{kind}/{name}")))
            .collect())
    }

    /// The lines with `R.string.title` or `@string/title` for the resource `string.title`: not
    /// `R.string.title_long`, nor the SDK's `android.R.string.title`.
    fn android_uses(&mut self, resource: &str) -> Result<Vec<MatchedCall>, String> {
        let (kind, name) = resource.split_once('.').unwrap_or((resource, ""));
        let uses = [
            format!("R.{kind}.{}", name.replace('.', "_")),
            format!("@{kind}/{name}"),
        ];
        let mut exts = all_extensions();
        exts.push("xml");
        self.literal_uses(resource, &uses, &exts)
    }

    /// The lines of files of `exts` with one of the texts `uses` standing for `name`.
    fn literal_uses(
        &mut self,
        name: &str,
        uses: &[String; 2],
        exts: &[&str],
    ) -> Result<Vec<MatchedCall>, String> {
        let whole = |line: &str| {
            let own = |of: &String| {
                word_hits(line, of, false, false).any(|at| !line[..at].ends_with("android."))
            };
            uses.iter().any(own)
        };
        let pat = uses.each_ref().map(|u| regex_escape(u)).join("|");
        let scan = find_candidate_files(&self.root, &pat, exts, MAX_SCAN_FILES)?;
        self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
        self.load_files_parallel(&scan.files);
        let mut calls = Vec::new();
        for path in &scan.files {
            let (Some(facts), Some(src)) = (self.files.get(path), self.sources.get(path)) else {
                continue;
            };
            let mut end = 0;
            for (i, text) in src.split_inclusive('\n').enumerate() {
                let start = end;
                end += text.len();
                if !whole(text) {
                    continue;
                }
                let around = (facts.symbols.iter().enumerate())
                    .filter(|(_, s)| (s.span.start_line..=s.span.end_line).contains(&(i + 1)))
                    .min_by_key(|(_, s)| s.span.end_line - s.span.start_line);
                let site = CallSite::new(name, None, around.map(|(at, _)| at), i + 1, start);
                let label = enclosing_label(facts, &site);
                calls.push(self.match_at(path, &site, label, Confidence::Exact, "literal match"));
            }
        }
        Ok(calls)
    }

    /// `load_json save_json`, `Limiter.process soft_limit`: each name gets the lookup it would get
    /// alone, in a session of its own, and the results are joined; `missing` has the names that
    /// match nothing. None for a question, a quoted text or a sentence that names fewer than two
    /// things, which the scored search reads.
    pub(super) fn explore_terms(
        &mut self,
        req: &ExploreRequest,
    ) -> Result<Option<ExploreResult>, String> {
        let mut names = query_names(&req.query);
        // `A.f(int, String)` without such an overload: its words. Beside a filler (`A.f(int)
        // find`) it was not looked up yet.
        let signature = names.len() == 1 && names[0].ends_with(')');
        let overload = signature && names[0] == req.query.trim();
        if names.len() == 1 && signature == overload {
            names = extract_query_tokens(&req.query);
        }
        // Many names would mean one repo walk each.
        let sentence = looks_like_sentence(&req.query);
        if sentence && is_prose(&req.query) || names.len() > MAX_EXACT_TERMS {
            return Ok(None);
        }
        // `load run stop` or `page not found`: a message stands in the code as written.
        if sentence
            && let Some(text) = self.try_literal_phrase_search(
                &req.query,
                None,
                req.max_results,
                req.include_source,
            )?
        {
            return Ok(Some(text));
        }
        self.phrase_missed = sentence;
        // Two capitalized words (`UserService Save` in C#/Go) first read as owner + member;
        // otherwise they are two independent names (`Scan Finding`).
        if let [owner, member] = names.as_slice()
            && [owner, member]
                .iter()
                .all(|t| is_identifier(t) && starts_uppercase(t))
        {
            let res = self.explore_symbol(
                &req.query,
                Some(owner),
                member,
                None,
                false,
                req.max_results,
                req.include_source,
            )?;
            if res.total_defs > 0 {
                return Ok(Some(res));
            }
        }
        let mut joined: Option<ExploreResult> = None;
        let mut query = req.query.clone();
        let (mut scope, mut notes, mut missing) = (Vec::new(), Vec::new(), Vec::new());
        let mut found = 0;
        for name in &names {
            let alone = req.with_query(name.clone());
            let outer = NO_SUGGESTIONS.replace(true);
            let res = explore_at_root(&alone, &self.root, self.prefer_path.as_deref());
            NO_SUGGESTIONS.set(outer);
            let Ok(mut res) = res else {
                missing.push(name.clone());
                continue;
            };
            let scope_note = res.scope_note.take();
            if res.outline {
                notes.push(file_among_names(name));
                continue;
            }
            if res.is_empty() {
                // `a.py` that is several files, `pom.xml`: the note says so.
                match scope_note {
                    Some(note) => notes.push(note),
                    None => missing.push(name.clone()),
                }
                continue;
            }
            found += 1;
            let res = res.of_one_name();
            scope.extend(scope_note);
            // "(`Store` is an import alias of `Storage`)"
            query.push_str(res.query.strip_prefix(name.as_str()).unwrap_or(""));
            match &mut joined {
                Some(j) => j.absorb(res),
                None => joined = Some(res),
            }
        }
        if sentence && found < 2 {
            return Ok(None);
        }
        if overload {
            missing.clear();
            if joined.is_some() {
                notes.push(not_found(&[req.query.trim().to_string()]));
            }
        }
        let mut joined = joined.unwrap_or_else(|| {
            self.build_result(
                &req.query,
                &names.join(" "),
                req.max_results,
                req.include_source,
                Answer::default(),
            )
        });
        joined.query = query;
        if !scope.is_empty() {
            joined.scope_note = Some(scope.join("; "));
        }
        joined.notes.extend(notes);
        joined.missing = missing;
        Ok(Some(joined))
    }

    /// Sentence-like or quoted queries search the literal phrase first; identifier-like ones
    /// (`request context`, `UserController save`) score definitions first and fall back to
    /// the phrase only when that finds nothing.
    pub(super) fn explore_natural(
        &mut self,
        raw_query: &str,
        tokens: &[String],
        max_results: usize,
        include_source: bool,
    ) -> Result<ExploreResult, String> {
        let literal_first = looks_like_sentence(raw_query);
        if literal_first
            && !self.phrase_missed
            && let Some(res) =
                self.try_literal_phrase_search(raw_query, None, max_results, include_source)?
        {
            return Ok(res);
        }
        let res = self.explore_natural_scored(raw_query, tokens, max_results, include_source)?;
        if !literal_first
            && res.total_defs == 0
            && res.total_calls == 0
            && let Some(lit) =
                self.try_literal_phrase_search(raw_query, None, max_results, include_source)?
        {
            return Ok(lit);
        }
        Ok(res)
    }

    pub(super) fn explore_natural_scored(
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
                max_results,
                include_source,
                Answer::default(),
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
                    scored_syms.push((score, MatchedDef::new(path, idx, sym)));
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
        let asks = (candidates.iter())
            .filter_map(|p| Some((p, self.files.get(p).filter(|f| f.lang.typed_by_rules())?)))
            .flat_map(|(p, f)| {
                (f.calls.iter())
                    .filter(|c| tokens.contains(&c.callee_name))
                    .map(|c| (p.clone(), c.clone()))
            })
            .collect();
        self.type_by_rules(asks);
        for path in &candidates {
            let has_match = self.files.get(path).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                (f.calls.iter())
                    .chain(sql_statements(f))
                    .any(|c| tokens.iter().any(|t| eq_name(&c.callee_name, t, ci)))
            });
            if !has_match {
                continue;
            }
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            for call in facts.calls.iter().chain(sql_statements(&facts)) {
                if !tokens.iter().any(|t| eq_name(&call.callee_name, t, ci)) {
                    continue;
                }
                let enclosing = enclosing_label(&facts, call);
                let change = (self.sources.get(path))
                    .filter(|_| facts.lang == LangId::Sql)
                    .and_then(|src| sql_change(src, call.byte_offset));
                let reason = call
                    .receiver
                    .as_ref()
                    .and_then(|r| self.resolve_receiver_type(&facts, call, r, 0))
                    .map_or_else(
                        || "call".to_string(),
                        |(ty, how)| match pin_of(&ty) {
                            Some(p) if is_marker(p) => {
                                format!("{} ({how})", normalize_type_name(&ty))
                            }
                            _ => format!("{ty} ({how})"),
                        },
                    );
                calls.push(self.match_at(
                    path,
                    call,
                    enclosing,
                    Confidence::Probable,
                    change.map_or(reason, str::to_string),
                ));
            }
        }

        let (callees, callee_defs, domain_callees) =
            self.collect_outgoing_callees(&defs, max_results);
        Ok(self
            .build_result(
                raw_query,
                &tokens.join(" "),
                max_results,
                include_source,
                Answer {
                    defs: &defs,
                    type_defs: &type_defs,
                    calls: &calls,
                    callees: &callees,
                    ..Answer::default()
                },
            )
            .with_callee_defs(callee_defs, domain_callees))
    }
}
