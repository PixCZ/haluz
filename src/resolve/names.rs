//! Reads and writes of module-level constants and variables (`RATE`, `conf.MAX_RETRY`,
//! `limits::CAP`, `limits.MaxN`), scoped the way the language scopes them: the defining file,
//! its Go or Kotlin package, and files that import the name or its module. One pass over the
//! syntax tree's identifier leaves serves every covered language.

use tree_sitter::Node;

use super::session::Places;
use super::*;
use crate::ir::{MOD_FIXTURE, MODULE_VALUE};

/// Languages whose module-level names are matched here.
fn covered(lang: LangId) -> bool {
    matches!(
        lang,
        LangId::TypeScript
            | LangId::JavaScript
            | LangId::Python
            | LangId::Go
            | LangId::Rust
            | LangId::C
            | LangId::Cpp
            | LangId::Php
            | LangId::Kotlin
            | LangId::Bash
            | LangId::Dart
    )
}

/// The language of a file's code: a component's scripts and templates are TypeScript.
pub(super) fn code_lang(lang: LangId) -> LangId {
    if lang == LangId::Html {
        LangId::TypeScript
    } else {
        lang
    }
}

/// Whether the receiver rules type every expression of a file.
pub(super) fn typed(f: &FileFacts) -> bool {
    code_lang(f.lang).typed_by_rules()
}

/// Leaves that name a value (`variable_name` is Bash's `$MAX`, `name` PHP's).
const VALUE_KINDS: &[&str] = &[
    "identifier",
    "shorthand_property_identifier",
    "shorthand_field_identifier",
    "simple_identifier",
    // Dart `"$x"`.
    "identifier_dollar_escaped",
    "name",
    "variable_name",
];
/// Leaves that name a member: a use only after a module (`calc.RATE`, `limits.MaxN`); else an
/// object key, struct field or class property of that name.
const MEMBER_KINDS: &[&str] = &["property_identifier", "field_identifier"];

/// A module-level constant or variable, not a `mod`, namespace, type alias or macro function.
fn is_value_def(d: &SymbolDef) -> bool {
    let Some((head, tail)) = d.signature.split_once(d.name.as_str()) else {
        return false;
    };
    d.kind == SymbolKind::Variable
        && d.owner_type.is_none()
        // Dart: a setter is written to.
        && (!tail.starts_with('(') || head.split_whitespace().last() == Some("set"))
        && !head.split(|c: char| !(is_ident(c) || c == '!')).any(|w| {
            matches!(
                w,
                "mod"
                    | "namespace"
                    | "module"
                    | "typedef"
                    | "using"
                    | "concept"
                    | "template"
                    | "type"
                    | "macro_rules!"
            )
        })
}

/// How a use relates to the name.
#[derive(Clone, Copy, PartialEq)]
enum Role {
    Read,
    Write,
    /// Declares a local or parameter of that name.
    Decl,
    /// Python `X = ..`: a local inside a function (without `global X`), a write outside.
    Assign,
}

struct Use<'a> {
    at: usize,
    line: usize,
    name: &'a str,
    role: Role,
    called: bool,
    /// How the name reaches a definition; `None`: nothing in this file ties it to one.
    how: Option<(Confidence, String)>,
}

impl QuerySession {
    /// Uses of the module-level constants and variables among `defs`. Returns how many uses of
    /// the name nothing ties to them (left out), and a language whose uses are not searched.
    pub(super) fn match_module_name_uses(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
        defs: &[MatchedDef],
        calls: &mut Vec<MatchedCall>,
    ) -> (Places, Option<LangId>) {
        let lang_of = |p: &PathBuf| self.files.get(p).map(|f| code_lang(f.lang));
        let mut targets: Vec<&MatchedDef> = defs.iter().filter(|d| is_value_def(&d.def)).collect();
        // `src/calc.ts RATE` and impact's lookups mean that file's definition, not its namesakes.
        if let Some(home) = &self.prefer_path
            && targets.iter().any(|d| d.path == *home)
        {
            targets.retain(|d| d.path == *home);
        }
        let unsearched = targets.iter().filter_map(|d| lang_of(&d.path)).find(|l| {
            !covered(*l)
                && !l.is_config()
                && !matches!(
                    l,
                    // Ruby: its uses are listed with the calls.
                    LangId::Markdown | LangId::Html | LangId::Css | LangId::Sql | LangId::Ruby
                )
        });
        targets.retain(|d| lang_of(&d.path).is_some_and(covered));
        if targets.is_empty() {
            return (Vec::new(), unsearched);
        }
        let in_dart = (targets.iter()).any(|d| lang_of(&d.path) == Some(LangId::Dart));
        let def_files: HashSet<PathBuf> = targets.iter().map(|d| d.path.clone()).collect();
        let spans: Vec<(PathBuf, Span)> = targets
            .iter()
            .map(|d| (d.path.clone(), d.def.span))
            .collect();
        // Imports map to files through the index, filled from the candidates when empty.
        let temp_index = self.files_by_name.is_empty();
        if temp_index {
            self.index_source_files(candidates.to_vec());
        }
        let via = self.name_sources(candidates, symbol, &def_files);
        let mut unexplained = Vec::new();
        let dart = match in_dart {
            true => self.dart_reach(candidates, symbol, &def_files),
            false => HashMap::new(),
        };
        for path in candidates {
            let sees = dart.get(path).map_or(&[][..], Vec::as_slice);
            let lines =
                self.module_name_uses_in(path, symbol, &def_files, &via, sees, &spans, true, calls);
            unexplained.extend(lines.into_iter().map(|line| (path.clone(), line)));
        }
        if temp_index {
            self.files_by_name.clear();
            self.files_by_dir.clear();
        }
        (unexplained, unsearched)
    }

    /// Python: uses of the module-level functions and classes `defs` (file, name, first byte)
    /// that are no plain call: as a value (`submit(job)`, `except E:`, `X.LIMIT`), or called by
    /// the other name an import gives them. One row per line that has none in `calls`.
    pub(super) fn python_name_uses(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
        defs: &[(PathBuf, usize)],
        calls: &mut Vec<MatchedCall>,
    ) {
        let mut defs = defs.to_vec();
        if let Some(home) = self.prefer_path.clone()
            && defs.iter().any(|d| d.0 == home)
        {
            defs.retain(|d| d.0 == home);
        }
        if defs.is_empty() {
            return;
        }
        let def_files: HashSet<PathBuf> = defs.iter().map(|d| d.0.clone()).collect();
        // Up to the name alone: a body may use its own function or class.
        let spans: Vec<(PathBuf, Span)> = (defs.iter())
            .filter_map(|(p, at)| {
                let head = self.sources.get(p)?.get(*at..)?;
                let span = Span {
                    start_line: 0,
                    end_line: 0,
                    start_byte: *at,
                    end_byte: at + head.find(symbol)? + symbol.len(),
                };
                Some((p.clone(), span))
            })
            .collect();
        let temp_index = self.files_by_name.is_empty();
        if temp_index {
            self.index_source_files(candidates.to_vec());
        }
        let via = self.name_sources(candidates, symbol, &def_files);
        for path in candidates {
            self.module_name_uses_in(path, symbol, &def_files, &via, &[], &spans, false, calls);
        }
        // `from .loader import load as load_config` in a package's `__init__.py`: the package
        // offers the function by that name.
        // shortcut: only `__init__.py` renames are followed; any module may re-export if it matters.
        let mut offered: BTreeMap<String, HashSet<PathBuf>> = BTreeMap::new();
        for path in candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            if path.file_name().is_none_or(|n| n != "__init__.py") {
                continue;
            }
            for i in &facts.imports {
                if i.original_name == symbol
                    && i.local_name != symbol
                    && self.import_reaches(facts, path, LangId::Python, i, symbol, &via)
                {
                    let files = offered.entry(i.local_name.clone()).or_default();
                    files.insert(path.clone());
                }
            }
        }
        for (alias, files) in offered {
            let Ok(scan) = self.search_ident(&alias, MAX_SCAN_FILES) else {
                continue;
            };
            self.load_files_parallel(&scan.files);
            self.index_source_files(scan.files.iter().chain(candidates).cloned().collect());
            let via = self.name_sources(&scan.files, &alias, &files);
            for path in scan.files.iter().filter(|p| !files.contains(*p)) {
                self.module_name_uses_in(path, &alias, &files, &via, &[], &[], false, calls);
            }
        }
        if temp_index {
            self.files_by_name.clear();
            self.files_by_dir.clear();
        }
    }

    /// pytest: the tests and fixtures that take one of the fixtures among `defs` by its name. Each
    /// gets the nearest one: its class's, its file's, then the closest `conftest.py` above.
    pub(super) fn fixture_uses(
        &self,
        candidates: &[PathBuf],
        symbol: &str,
        defs: &[MatchedDef],
        calls: &mut Vec<MatchedCall>,
    ) {
        let mut defs: Vec<&MatchedDef> = (defs.iter())
            .filter(|d| d.def.decl.has(MOD_FIXTURE))
            .collect();
        if let Some(home) = &self.prefer_path
            && defs.iter().any(|d| d.path == *home)
        {
            defs.retain(|d| d.path == *home);
        }
        if defs.is_empty() {
            return;
        }
        let all: Vec<(&PathBuf, &SymbolDef)> = (self.files.iter())
            .flat_map(|(p, f)| f.symbols.iter().map(move |s| (p, s)))
            .filter(|(_, s)| s.name == symbol && s.decl.has(MOD_FIXTURE))
            .collect();
        for path in candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            let imported = (facts.imports.iter()).any(|i| i.local_name == symbol);
            let tests = is_non_prod_path(Path::new(&self.rel_path(path)));
            for site in &facts.method_refs {
                if site.callee_name != symbol || site.receiver != Some(ReceiverExpr::Implicit) {
                    continue;
                }
                // pytest collects no `def test_connection(db)` of the program itself.
                let taker = (site.enclosing_symbol).and_then(|i| facts.symbols.get(i));
                if !tests && taker.is_some_and(|s| !s.decl.has(MOD_FIXTURE)) {
                    continue;
                }
                let nearness = |p: &PathBuf, s: &SymbolDef| {
                    let conftest = p.file_name().is_some_and(|n| n == "conftest.py");
                    if let Some(o) = &s.owner_type {
                        (site.enclosing_type.as_ref())
                            .is_some_and(|t| t == o || self.is_subtype_of(t, o))
                            .then_some(usize::MAX)
                    } else if p == path || (imported && !conftest) {
                        Some(usize::MAX - 1)
                    } else {
                        (p.parent())
                            .filter(|dir| conftest && path.starts_with(dir))
                            .map(|dir| dir.components().count())
                    }
                };
                // `def store(store)` extends the one it hides.
                let holds = |p: &PathBuf, s: &SymbolDef| {
                    p == path
                        && s.span.start_byte <= site.byte_offset
                        && site.byte_offset < s.span.end_byte
                };
                let nearest = (all.iter())
                    .filter(|(p, s)| !holds(p, s))
                    .filter_map(|(p, s)| Some((nearness(p, s)?, *p, s.span)))
                    .max_by_key(|n| n.0);
                let (confidence, reason) = match nearest {
                    Some((_, p, span)) => {
                        if !defs.iter().any(|d| d.path == *p && d.def.span == span) {
                            continue;
                        }
                        (Confidence::Probable, "pytest fixture")
                    }
                    // A plugin module's fixture reaches every test.
                    None => (Confidence::Unresolved, "pytest fixture of that name"),
                };
                if calls.iter().any(|c| c.path == *path && c.line == site.line) {
                    continue;
                }
                calls.push(self.match_at(
                    path,
                    site,
                    enclosing_label(facts, site),
                    confidence,
                    reason,
                ));
            }
        }
    }

    /// Dart: the prefixes (`""`: none) under which each of `files` sees the top-level `symbol` of
    /// `def_files`, by its library's imports, their exports and combinators.
    fn dart_reach(
        &mut self,
        files: &[PathBuf],
        symbol: &str,
        def_files: &HashSet<PathBuf>,
    ) -> HashMap<PathBuf, Vec<String>> {
        self.dart_closure(&mut HashSet::new(), None, 0);
        let homes: HashSet<String> = (def_files.iter().map(|f| self.dart_libraries(f).0)).collect();
        let is_home = |p: &Path| homes.contains(p.to_string_lossy().as_ref());
        let mut reach = HashMap::new();
        for path in files {
            let (lib, seen) = self.dart_libraries(path);
            let seen = (seen.into_iter())
                .filter(|l| l.file.as_deref().is_some_and(is_home) && l.admits(symbol))
                // `_name` is its own library's.
                .filter(|_| !symbol.starts_with('_') || homes.contains(&lib))
                .map(|l| l.prefix)
                .collect();
            reach.insert(path.clone(), seen);
        }
        reach
    }

    // `values`: the name is a constant or variable, else a Python function or class. `dart`: see
    // `dart_reach`.
    #[expect(clippy::too_many_arguments, reason = "one scan, two kinds of name")]
    fn module_name_uses_in(
        &self,
        path: &PathBuf,
        symbol: &str,
        def_files: &HashSet<PathBuf>,
        via: &HashSet<PathBuf>,
        dart: &[String],
        def_spans: &[(PathBuf, Span)],
        values: bool,
        calls: &mut Vec<MatchedCall>,
    ) -> Vec<usize> {
        let (Some(facts), Some(src)) = (self.files.get(path), self.sources.get(path)) else {
            return Vec::new();
        };
        let lang = code_lang(facts.lang);
        if !covered(lang) || (!values && lang != LangId::Python) {
            return Vec::new();
        }
        // How the bare name and import aliases reach a definition in this file.
        let mut names: Vec<(&str, Confidence, String)> = Vec::new();
        // The bare name means another thing here: an own definition or another module's import.
        let mut other = false;
        if def_files.contains(path) {
            names.push((symbol, Confidence::Exact, "same file".to_string()));
        } else if facts
            .symbols
            .iter()
            .any(|s| s.name == symbol && s.owner_type.is_none())
            || (!values && facts.types.iter().any(|t| t.name == symbol))
        {
            other = true;
        } else if matches!(lang, LangId::Go | LangId::Kotlin)
            && def_files.iter().any(|d| d.parent() == path.parent())
        {
            names.push((symbol, Confidence::Exact, "same package".to_string()));
        } else if dart.iter().any(String::is_empty) {
            names.push((symbol, Confidence::Exact, "import".to_string()));
        }
        let mut rebound = false;
        let mut glob = None;
        for imp in facts
            .imports
            .iter()
            .filter(|i| i.original_name == symbol || i.local_name == "*")
        {
            let reaches = self.import_reaches(facts, path, lang, imp, symbol, via);
            if imp.local_name == "*" {
                // `use super::*` and `from conf import *` bind the name; `export *` passes it on.
                if reaches && matches!(lang, LangId::Rust | LangId::Python) {
                    glob.get_or_insert_with(|| format!("import {} *", imp.module_path));
                }
            } else if reaches {
                let how = format!("import {}", imp.module_path);
                names.push((imp.local_name.as_str(), Confidence::Exact, how));
            } else if self.import_files(path, lang, imp).is_empty()
                && module_tail_matches(&imp.module_path, def_files)
            {
                // `@/config/calc`: an alias path the resolver does not follow.
                let how = format!("import {}, path not resolved", imp.module_path);
                names.push((imp.local_name.as_str(), Confidence::Probable, how));
            } else {
                rebound |= imp.local_name == symbol;
            }
        }
        other |= rebound;
        // Python: an import in one function, or a fallback, may bind the name to another module's.
        if lang == LangId::Python && rebound {
            for n in names.iter_mut().filter(|n| n.0 == symbol) {
                n.1 = Confidence::Probable;
            }
        }
        // An explicit import or definition hides a glob's name.
        if let Some(how) = glob
            && !other
            && !names.iter().any(|n| n.0 == symbol)
        {
            names.push((symbol, Confidence::Exact, how));
        }
        let qualified = [".", "::", "->"]
            .iter()
            .any(|sep| src.contains(&format!("{sep}{symbol}")));
        if names.is_empty() && (other || !values) && !qualified {
            return Vec::new();
        }
        let Some(tree) = crate::lang::parse_tree(path, src) else {
            return Vec::new();
        };
        let root = tree.root_node();
        // `$x` is another name than `x` in PHP and JS, while Bash's `$MAX` and Dart's `"$max"`
        // read `MAX` and `max`.
        let word =
            |c: char| is_ident(c) || (c == '$' && !matches!(lang, LangId::Bash | LangId::Dart));
        let mut scan: Vec<&str> = vec![symbol];
        scan.extend(names.iter().map(|n| n.0).filter(|n| *n != symbol));
        let mut heads: HashMap<String, Option<(Confidence, String)>> = (dart.iter())
            .filter(|p| !p.is_empty())
            .map(|p| {
                (
                    p.clone(),
                    Some((Confidence::Exact, format!("import as {p}"))),
                )
            })
            .collect();
        let mut uses: Vec<Use> = Vec::new();
        for name in scan {
            for (at, _) in src.match_indices(name) {
                let end = at + name.len();
                if src[..at].ends_with(word) || src[end..].starts_with(word) {
                    continue;
                }
                let Some(node) = root.descendant_for_byte_range(at, end) else {
                    continue;
                };
                let kind = node.kind();
                let member = MEMBER_KINDS.contains(&kind);
                let pattern = kind.ends_with("_pattern");
                if node.start_byte() != at
                    || node.end_byte() != end
                    || !(member || pattern || VALUE_KINDS.contains(&kind))
                    || skipped_context(root, node, src, end)
                    || def_spans.iter().any(|(p, sp)| {
                        p == path && sp.start_byte <= at && at < sp.end_byte.max(sp.start_byte + 1)
                    })
                {
                    continue;
                }
                let role = match lang {
                    LangId::Dart => match dart_role(node) {
                        Some(r) => r,
                        None => continue,
                    },
                    _ if pattern => Role::Decl,
                    _ => role(node),
                };
                let how = match head_before(&src[..at]) {
                    _ if role == Role::Decl => None,
                    Some(head) => {
                        if name != symbol {
                            continue;
                        }
                        let bound = heads
                            .entry(head.to_string())
                            .or_insert_with(|| self.head_binding(facts, path, head, symbol, via));
                        match bound {
                            Some(b) => Some(b.clone()),
                            None => continue,
                        }
                    }
                    None if member => continue,
                    None => names
                        .iter()
                        .find(|n| n.0 == name)
                        .map(|n| (n.1, n.2.clone())),
                };
                uses.push(Use {
                    at,
                    line: node.start_position().row + 1,
                    name,
                    role,
                    called: is_callee(node),
                    how,
                });
            }
        }

        let contains = |s: &SymbolDef, at: usize| s.span.start_byte <= at && at < s.span.end_byte;
        // Per use, the symbols holding it, found symbol by symbol over the sorted uses: a file of
        // thousands of uses and definitions costs the uses times their nesting depth. The
        // functions in symbol order (outer first) and the innermost symbol of any kind.
        let mut ats: Vec<usize> = uses.iter().map(|u| u.at).collect();
        ats.sort_unstable();
        ats.dedup();
        let mut held: Vec<(Vec<usize>, Option<usize>)> = vec![(Vec::new(), None); ats.len()];
        for (i, s) in facts.symbols.iter().enumerate() {
            let from = ats.partition_point(|&at| at < s.span.start_byte);
            for (at, (chain, inner)) in ats[from..].iter().zip(&mut held[from..]) {
                if !contains(s, *at) {
                    break;
                }
                // A Python property is a function with locals.
                if s.kind != SymbolKind::Variable
                    || lang == LangId::Python && s.owner_type.is_some()
                {
                    chain.push(i);
                }
                let len = |j: usize| {
                    facts
                        .symbols
                        .get(j)
                        .map(|d| d.span.end_byte - d.span.start_byte)
                };
                if inner
                    .is_none_or(|j| len(j).is_some_and(|l| s.span.end_byte - s.span.start_byte < l))
                {
                    *inner = Some(i);
                }
            }
        }
        let held_at = |at: usize| ats.binary_search(&at).ok().and_then(|k| held.get(k));
        let functions = |at: usize| {
            held_at(at)
                .map_or(&[][..], |(chain, _)| chain.as_slice())
                .iter()
                .filter_map(|&i| Some((i, facts.symbols.get(i)?)))
        };
        // Python binds a name assigned in a function for its whole body, unless `global`; one
        // assigned in a class body is a class attribute.
        let python_local = |u: &Use| match functions(u.at).next_back() {
            Some((_, s)) => {
                let body = src.get(s.span.start_byte..s.span.end_byte).unwrap_or("");
                !body.lines().any(|l| {
                    l.trim_start()
                        .strip_prefix("global ")
                        .is_some_and(|g| g.split([',', ' ']).any(|n| n == u.name))
                })
            }
            None => facts
                .types
                .iter()
                .any(|t| t.span.start_byte <= u.at && u.at < t.span.end_byte),
        };
        let decls: Vec<(usize, Option<usize>)> = uses
            .iter()
            .filter(|u| u.role == Role::Decl || (u.role == Role::Assign && python_local(u)))
            .map(|u| (u.at, functions(u.at).next_back().map(|(i, _)| i)))
            .collect();
        // Another same-named definition nested here (`mod other { const CAP }`) hides the name
        // inside its module.
        let mut hidden: Vec<(usize, usize)> = facts
            .symbols
            .iter()
            .filter(|s| s.name == symbol && s.owner_type.is_none())
            .filter(|s| {
                !def_spans
                    .iter()
                    .any(|(p, sp)| p == path && sp.start_byte == s.span.start_byte)
            })
            .filter_map(|s| {
                facts
                    .symbols
                    .iter()
                    .filter(|c| c.span != s.span && contains(c, s.span.start_byte))
                    .min_by_key(|c| c.span.end_byte - c.span.start_byte)
                    .map(|c| (c.span.start_byte, c.span.end_byte))
            })
            .collect();
        // Dart: a class's own member hides it too; an inherited one does not.
        let own_member = |t: &&TypeDef| {
            t.fields.iter().any(|f| f.name == symbol)
                || (facts.symbols.iter())
                    .any(|s| s.name == symbol && s.owner_type.as_ref() == Some(&t.name))
        };
        let classes = facts.types.iter().filter(|_| lang == LangId::Dart);
        hidden.extend((classes.filter(own_member)).map(|t| (t.span.start_byte, t.span.end_byte)));
        let decl_ats: HashSet<usize> = decls.iter().map(|(at, _)| *at).collect();
        // Lines with a call of the name already: a second use there is the same site.
        let mut call_lines: HashSet<usize> = calls
            .iter()
            .filter(|c| c.path == *path)
            .map(|c| c.line)
            .collect();
        let mut unexplained = Vec::new();
        for u in &uses {
            if decl_ats.contains(&u.at) {
                continue;
            }
            let qualified = u
                .how
                .as_ref()
                .is_some_and(|_| head_before(&src[..u.at]).is_some());
            let shadowed = !qualified
                && (hidden.iter().any(|(a, b)| *a <= u.at && u.at < *b)
                    || functions(u.at).any(|(i, s)| {
                        let local = find_visible_local(&s.locals, u.name, u.at, false);
                        // The queried definition may be that local itself.
                        let own = local.is_some_and(|b| {
                            def_spans.iter().any(|(p, sp)| {
                                p == path && (sp.start_byte..sp.end_byte).contains(&b.decl_byte)
                            })
                        });
                        !own && (decls.iter().any(|(at, scope)| {
                            *scope == Some(i) && (lang == LangId::Python || *at < u.at)
                        }) || s.params.iter().any(|p| {
                            p.name
                                .split(|c: char| !is_ident_dollar(c))
                                .any(|t| t == u.name)
                        }) || local.is_some())
                    }));
            if shadowed {
                continue;
            }
            let Some((confidence, how)) = &u.how else {
                unexplained.extend((u.name == symbol && !other).then_some(u.line));
                continue;
            };
            if !call_lines.insert(u.line) {
                continue;
            }
            let innermost = held_at(u.at).and_then(|(_, inner)| *inner);
            let site = CallSite {
                callee_name: symbol.to_string(),
                enclosing_symbol: innermost,
                line: u.line,
                byte_offset: u.at,
                ..Default::default()
            };
            let verb = if matches!(u.role, Role::Write | Role::Assign) {
                "write"
            } else if !values && u.called {
                "call"
            } else if !values {
                "reference"
            } else {
                "read"
            };
            calls.push(MatchedCall {
                path: path.clone(),
                line: u.line,
                enclosing: enclosing_label(facts, &site),
                confidence: *confidence,
                reason: format!("{verb} ({how})"),
                snippet: self.call_snippet(path, u.at, u.line),
                // A cut list keeps the calls of a function of the name.
                sort_rank: u8::from(verb != "call"),
                arity: None,
            });
        }
        unexplained
    }

    /// `def_files` plus the files that pass the name on (`export * from './calc'`, `pub use
    /// limits::CAP`, a package `__init__.py` import). A module that builds only re-imports what
    /// its source exports, so any import of the name there counts. Barrels that never spell the
    /// name (`export *`) are loaded on the way; four hops at most, so a cycle of barrels ends.
    fn name_sources(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
        def_files: &HashSet<PathBuf>,
    ) -> HashSet<PathBuf> {
        self.load_reexports(candidates, symbol);
        let mut via = def_files.clone();
        for _ in 0..4 {
            let found: Vec<PathBuf> = self
                .files
                .iter()
                .filter(|(p, facts)| {
                    let lang = code_lang(facts.lang);
                    !via.contains(*p)
                        && covered(lang)
                        && !facts
                            .symbols
                            .iter()
                            .any(|s| s.name == symbol && s.owner_type.is_none())
                        && facts.imports.iter().any(|i| {
                            (i.local_name == "*"
                                || (i.local_name == symbol && i.original_name == symbol))
                                && self.import_reaches(facts, p, lang, i, symbol, &via)
                        })
                })
                .map(|(p, _)| p.clone())
                .collect();
            if found.is_empty() {
                break;
            }
            via.extend(found);
        }
        via
    }

    /// The files `imp` names, looked up on disk when the file index lacks them (it may hold only
    /// one query's candidates).
    pub(super) fn imported_files(
        &mut self,
        from: &Path,
        lang: LangId,
        imp: &Import,
    ) -> Vec<PathBuf> {
        let files = self.import_files(from, lang, imp);
        if !files.is_empty() {
            return files;
        }
        let files = probe_module(from, lang, &imp.module_path, &self.root);
        self.index_source_files(files.clone());
        files
    }

    /// The files `name` comes from by `export .. from '..'`: a package of the workspace too.
    fn reexported_files(
        &mut self,
        file: &Path,
        lang: LangId,
        imp: &Import,
        name: &str,
    ) -> Vec<PathBuf> {
        match imp.module_path.starts_with(['.', '/']) {
            true => self.imported_files(file, lang, imp),
            false => self.ts_package(file, &imp.module_path, name).0,
        }
    }

    /// TS: where module `file` declares what it exports as `name` (`export * from`, `export { a
    /// as b } from`, `export { default as X } from`, a local `export { a as b }`): file and name.
    pub(super) fn ts_export_origin(
        &mut self,
        file: &Path,
        name: &str,
        depth: u8,
    ) -> Option<(PathBuf, String)> {
        if depth > 4 {
            return None;
        }
        self.load_files_parallel(&[file.to_path_buf()]);
        let facts = self.files.get(file)?;
        let declares = facts
            .symbols
            .iter()
            .any(|s| s.name == name && s.owner_type.is_none())
            || facts.types.iter().any(|t| t.name == name);
        let exported = facts
            .generics
            .ts_exports
            .iter()
            .any(|(e, l)| e == name && l == name);
        // A local export wins over `export *` (ECMA-262 16.2.1.6.3).
        if declares && exported {
            return Some((file.to_path_buf(), name.to_string()));
        }
        let lang = facts.lang;
        // What a module imports for itself it does not export. CommonJS exports in forms that
        // are not recorded (`Object.assign(module.exports, { Tool })`).
        let es_module = || {
            (self.sources.get(file).map_or("", String::as_str).lines())
                .any(|l| (l.strip_prefix("export")).is_some_and(|r| r.starts_with([' ', '{', '*'])))
        };
        let passes = facts.generics.ts_exports.iter().any(|(_, l)| l == name)
            || lang == LangId::JavaScript && !es_module();
        let mut imports = facts.imports.clone();
        imports.retain(|i| i.local_name != name || passes);
        let local = facts
            .generics
            .ts_exports
            .iter()
            .find(|(e, l)| e == name && l != name)
            .map(|(_, l)| l.clone());
        if let Some(local) = local {
            return self.ts_export_origin(file, &local, depth + 1);
        }
        // `export * from './b'` passes on what the text of `./b` names, or another `export *` there
        // does: a barrel's other modules need no parsing.
        let stars: Vec<PathBuf> = (imports.iter())
            .filter(|i| i.local_name == "*")
            .flat_map(|i| self.reexported_files(file, lang, i, name))
            .collect();
        let may = format!(r"(?-u){}|\bexport\s*\*", regex_escape(name));
        let named: HashSet<PathBuf> = (filter_paths_matching(&stars, &may, stars.len()))
            .map_or_else(
                |_| stars.iter().cloned().collect(),
                |v| v.into_iter().collect(),
            );
        for imp in imports {
            // `export * as ns from './b'`: the module itself, under this name.
            if imp.local_name == name && imp.original_name == "*" {
                return Some((file.to_path_buf(), name.to_string()));
            }
            let next = if imp.local_name == name {
                imp.original_name.as_str()
            } else if imp.local_name == "*" {
                name
            } else {
                continue;
            };
            for f in self.reexported_files(file, lang, &imp, next) {
                if imp.local_name == "*" && !named.contains(&f) {
                    continue;
                }
                if let Some(hit) = self.ts_export_origin(&f, next, depth + 1) {
                    return Some(hit);
                }
            }
        }
        // `export default new Api()`, and `import x from './m'` of a CommonJS module.
        if name == "default" {
            let facts = self.files.get(file)?;
            let mut names = ["default", MODULE_VALUE].into_iter();
            let own = names.find(|n| facts.top_locals.iter().any(|b| b.name == *n));
            // A Vue or Svelte file is the component of its name.
            let stem = file.file_stem()?.to_str()?;
            let own = own.or_else(|| (facts.lang == LangId::Html).then_some(stem))?;
            return Some((file.to_path_buf(), own.to_string()));
        }
        // shortcut: an export form the extractor does not record (a destructured
        // `export const`, a global script): the own declaration is taken.
        declares.then(|| (file.to_path_buf(), name.to_string()))
    }

    /// Loads `candidates` and the files they take `symbol` from (`export * from './calc'`,
    /// `export { X } from`, a package `__init__.py` import); returns them all.
    pub(super) fn load_reexports(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
    ) -> HashSet<PathBuf> {
        let mut seen: HashSet<PathBuf> = candidates.iter().cloned().collect();
        let mut frontier = candidates.to_vec();
        for _ in 0..4 {
            let mut next = Vec::new();
            let mut unindexed = Vec::new();
            for p in &frontier {
                let (Some(facts), Some(src)) = (self.files.get(p), self.sources.get(p)) else {
                    continue;
                };
                let lang = code_lang(facts.lang);
                // Rust re-exports spell the name, or sit in files the candidates already hold.
                if !covered(lang) || lang == LangId::Rust {
                    continue;
                }
                let heads: HashSet<&str> = src
                    .match_indices(symbol)
                    .filter_map(|(at, _)| head_before(&src[..at]))
                    .collect();
                for imp in facts.imports.iter().filter(|i| {
                    i.original_name == symbol
                        || i.local_name == "*"
                        || heads.contains(i.local_name.as_str())
                }) {
                    let mut files = self.import_files(p, lang, imp);
                    if files.is_empty() {
                        // The file index may hold only the candidates.
                        files = probe_module(p, lang, &imp.module_path, &self.root);
                        unindexed.extend(files.iter().cloned());
                    }
                    for f in files {
                        if seen.insert(f.clone()) {
                            next.push(f);
                        }
                    }
                }
            }
            self.index_source_files(std::mem::take(&mut unindexed));
            if next.is_empty() {
                break;
            }
            self.load_files_parallel(&next);
            frontier = next;
        }
        seen
    }

    /// Whether `imp` brings the name from a file in `via`. A Rust import's module part is
    /// resolved as a path head (`crate`, `super`, `limits`); a glob's whole path is one.
    fn import_reaches(
        &self,
        facts: &FileFacts,
        path: &Path,
        lang: LangId,
        imp: &Import,
        symbol: &str,
        via: &HashSet<PathBuf>,
    ) -> bool {
        if lang != LangId::Rust {
            return self
                .import_files(path, lang, imp)
                .iter()
                .any(|f| via.contains(f));
        }
        let module = if imp.local_name == "*" {
            Some(imp.module_path.as_str())
        } else {
            imp.module_path
                .strip_suffix(symbol)
                .and_then(|h| h.strip_suffix("::"))
        };
        module.is_some_and(|m| self.head_binding(facts, path, m, symbol, via).is_some())
    }

    /// Whether `head` in `head.NAME` / `head::NAME` is a module defining the name.
    fn head_binding(
        &self,
        facts: &FileFacts,
        path: &Path,
        head: &str,
        symbol: &str,
        def_files: &HashSet<PathBuf>,
    ) -> Option<(Confidence, String)> {
        let lang = code_lang(facts.lang);
        let hits = |imp: &Import| {
            self.import_files(path, lang, imp)
                .iter()
                .any(|f| def_files.contains(f))
        };
        let found = match lang {
            LangId::Rust => {
                let first = head.split("::").next().unwrap_or(head);
                let last = head.rsplit("::").next().unwrap_or(head);
                if last.starts_with(char::is_uppercase) {
                    // `Config::MAX`: an associated constant of a type.
                    false
                } else if head == "self" {
                    def_files.contains(path)
                } else if head == "super" {
                    // An inline `mod tests` reaches its file; `a/b.rs` reaches `a/mod.rs` or
                    // `a.rs`, and `a/mod.rs` the module above `a`.
                    let root = |p: &Path| {
                        p.file_stem()
                            .is_some_and(|s| s == "mod" || s == "lib" || s == "main")
                    };
                    let dir = path.parent().unwrap_or(path);
                    let up = if root(path) {
                        dir.parent().unwrap_or(dir)
                    } else {
                        dir
                    };
                    def_files.contains(path)
                        || def_files.iter().any(|d| {
                            *d == up.with_extension("rs") || (d.parent() == Some(up) && root(d))
                        })
                } else if head == "crate" {
                    def_files.iter().any(|d| {
                        d.file_stem().is_some_and(|s| s == "lib" || s == "main")
                            && d.parent().is_some_and(|dir| path.starts_with(dir))
                    })
                } else {
                    // `lim::CAP` after `use crate::limits as lim`.
                    let full = match facts.imports.iter().find(|i| i.local_name == first) {
                        Some(i) => format!("{}{}", i.module_path, &head[first.len()..]),
                        None => head.to_string(),
                    };
                    hits(&Import::new(symbol, symbol, format!("{full}::{symbol}")))
                }
            }
            lang => facts
                .imports
                .iter()
                .filter(|i| {
                    i.local_name == head || (lang == LangId::Python && i.module_path == head)
                })
                .any(|i| {
                    hits(i)
                        // Go: the import path ends in the package directory; the module prefix
                        // need not match the checkout's directories.
                        || (lang == LangId::Go
                            && def_files.iter().any(|d| {
                                d.parent()
                                    .and_then(Path::file_name)
                                    .is_some_and(|n| n.to_str() == Some(i.original_name.as_str()))
                            }))
                }),
        };
        found.then(|| (Confidence::Exact, format!("module {head}")))
    }
}

/// The file a TS/JS or Python module path names, looked up on disk: `./calc` is `calc.ts` or
/// `calc/index.ts`, `.conf` is `conf.py` or `conf/__init__.py`, and `pkg.conf` is searched from
/// each directory between the importer and `root`.
fn probe_module(from: &Path, lang: LangId, module: &str, root: &Path) -> Vec<PathBuf> {
    const SCRIPT: [&str; 8] = ["ts", "tsx", "js", "jsx", "mts", "cts", "mjs", "cjs"];
    let module = module.trim_matches(['"', '\'', '`']);
    let dir = from.parent().unwrap_or(from);
    let (bases, exts): (Vec<PathBuf>, &[&str]) = match lang {
        LangId::TypeScript | LangId::JavaScript if module.starts_with('.') => {
            let mut base = dir.to_path_buf();
            for seg in module.split('/') {
                match seg {
                    "." | "" => {}
                    ".." => {
                        base.pop();
                    }
                    s => base.push(s),
                }
            }
            let ext = base.extension().and_then(|e| e.to_str());
            // `./UserCard.vue` names its file whole.
            if matches!(ext, Some("vue" | "svelte")) {
                return Vec::from_iter(crate::vfs::is_file(&base).then_some(base));
            }
            if ext.is_some_and(|e| SCRIPT.contains(&e)) {
                base.set_extension("");
            }
            (vec![base], &SCRIPT)
        }
        LangId::Python => {
            let rest = module.trim_start_matches('.');
            let segs: PathBuf = rest.split('.').filter(|s| !s.is_empty()).collect();
            let starts: Vec<PathBuf> = match module.len() - rest.len() {
                0 => dir
                    .ancestors()
                    .take_while(|a| a.starts_with(root))
                    .map(Path::to_path_buf)
                    .collect(),
                // `from ..conf import X`: one directory up per dot after the first.
                dots => dir
                    .ancestors()
                    .nth(dots - 1)
                    .map(Path::to_path_buf)
                    .into_iter()
                    .collect(),
            };
            (starts.into_iter().map(|s| s.join(&segs)).collect(), &["py"])
        }
        _ => return Vec::new(),
    };
    // `calc.service` + `.ts`: appended, since `with_extension` would replace `.service`.
    let with_ext = |base: &Path, e: &str| {
        let mut s = base.as_os_str().to_owned();
        s.push(".");
        s.push(e);
        PathBuf::from(s)
    };
    let init = if lang == LangId::Python {
        "__init__"
    } else {
        "index"
    };
    bases
        .iter()
        .find_map(|base| {
            exts.iter()
                .map(|e| with_ext(base, e))
                .chain(exts.iter().map(|e| with_ext(&base.join(init), e)))
                .find(|f| crate::vfs::is_file(f))
        })
        .into_iter()
        .collect()
}

/// `head` in `head.NAME`, `head?.NAME`, `head::NAME`, `head->NAME`: the dotted or path chain
/// right before, empty after an expression (`f().NAME`); `None` for a bare name.
fn head_before(before: &str) -> Option<&str> {
    if before.ends_with("...") {
        return None;
    }
    let rest = before
        .strip_suffix("?.")
        .or_else(|| before.strip_suffix("::"))
        .or_else(|| before.strip_suffix('.'))
        .or_else(|| before.strip_suffix("->"))?;
    let start = rest
        .char_indices()
        .rev()
        .find(|&(_, c)| !(c.is_alphanumeric() || matches!(c, '_' | '$' | '.' | ':')))
        .map_or(0, |(i, c)| i + c.len_utf8());
    Some(&rest[start..])
}

/// `@/config/calc` names `calc.ts` (or `calc/index.ts`) by its last segment.
fn module_tail_matches(module: &str, def_files: &HashSet<PathBuf>) -> bool {
    let tail = module
        .trim_matches(['"', '\'', '`'])
        .rsplit(['/', '.', ':'])
        .find(|s| !s.is_empty());
    def_files.iter().any(|d| {
        let stem = d.file_stem().and_then(|s| s.to_str());
        let named = if stem == Some("index") || stem == Some("__init__") || stem == Some("mod") {
            d.parent()
                .and_then(Path::file_name)
                .and_then(|s| s.to_str())
        } else {
            stem
        };
        named.is_some() && named == tail
    })
}

/// A text hit inside a comment or a string/char literal is no code: the smallest node
/// over it is the comment or the literal's text, while an interpolated expression
/// (`${n.value}`, `{n.Value}`) has its own identifier node.
/// shortcut: by node-kind name, so a grammar that calls literal text neither `*string*`
/// nor `*char*literal` (HTML `raw_text` of an inline script, JSX text) is not masked.
fn in_comment_or_string(root: Node<'_>, at: usize, end: usize) -> bool {
    root.descendant_for_byte_range(at, end).is_some_and(|n| {
        let k = n.kind();
        k.contains("comment")
            || k.contains("string")
            || (k.contains("char") && k.ends_with("literal"))
    })
}

/// The occurrences of `name` in `src` that may read a member, judged on the tree.
pub(crate) fn spots(root: Node<'_>, src: &str, name: &str) -> Vec<Spot> {
    (src.match_indices(name))
        .map(|(at, _)| (at, at + name.len()))
        .filter(|(_, end)| {
            let after = &src[*end..];
            !after.starts_with(is_ident_dollar) && !after.trim_start().starts_with('(')
        })
        .take_while(|_| !crate::search::cancelled())
        .map(|(at, end)| Spot {
            at,
            code: !in_comment_or_string(root, at, end),
            // `.`, `->` or PHP's `::`; the climb is only for those.
            member: src[..at].trim_end().ends_with(['.', '>', ':'])
                && names_member(root, src, at, end),
        })
        .collect()
}

/// Whether the name at `at..end`, written after a dot, can be a member read off a value: no part
/// of an import, package or type name, nor an operand PHP joins with `.`.
fn names_member(root: Node<'_>, src: &str, at: usize, end: usize) -> bool {
    root.descendant_for_byte_range(at, end).is_none_or(|n| {
        let within = |p: Node<'_>| {
            let k = p.kind();
            k.ends_with("_type")
                || ["qualified", "scoped", "package", "binary"]
                    .iter()
                    .any(|w| k.contains(w))
        };
        n.kind() != "type_identifier"
            && !n.parent().is_some_and(within)
            && !skipped_context(root, n, src, end)
    })
}

/// Whether a Python name is what a call calls: `f` of `f()`, `m.f()`.
fn is_callee(node: Node<'_>) -> bool {
    let whole = match node.parent() {
        Some(p) if p.kind() == "attribute" => p,
        _ => node,
    };
    (whole.parent()).is_some_and(|p| p.kind() == "call" && field_of(p, whole) == Some("function"))
}

/// Imports, exports, `global X`, keyword arguments (`f(MAX=1)`): mentions, not uses.
fn skipped_context<'t>(root: Node<'t>, node: Node<'t>, src: &str, end: usize) -> bool {
    if let Some(p) = node.parent()
        && p.kind().contains("argument")
        && (field_of(p, node) == Some("name") || {
            let next = src[end..].trim_start();
            next.starts_with('=') && !next.starts_with("==") && !next.starts_with("=>")
        })
    {
        return true;
    }
    // Python `def job(self)`, `class Job`: a definition of its own.
    if let Some(p) = node.parent()
        && matches!(p.kind(), "function_definition" | "class_definition")
        && field_of(p, node) == Some("name")
    {
        return true;
    }
    // `const { RATE: r } = obj`: the key names a property, the value declares a binding.
    if node.parent().is_some_and(|p| p.kind() == "pair_pattern") {
        return true;
    }
    // Go `T{MaxN: 1}`: the key names a field. shortcut: also drops a constant used as a map
    // key, `map[int]T{MaxN: x}`; tell them apart by the literal's type if that matters.
    if let Some(el) = node.parent().filter(|p| p.kind() == "literal_element")
        && let Some(kv) = el.parent().filter(|p| p.kind() == "keyed_element")
        && kv.named_child(0).is_some_and(|k| k.id() == el.id())
    {
        return true;
    }
    // Down from the root: each `parent()` walks that way on its own.
    let mut n = Some(root);
    while let Some(p) = n.filter(|p| *p != node) {
        let k = p.kind();
        if k.contains("import")
            || k.contains("namespace_use")
            || matches!(
                k,
                "use_declaration" | "export_specifier" | "global_statement" | "nonlocal_statement"
            )
        {
            return true;
        }
        n = p.child_with_descendant(node);
    }
    false
}

/// Dart: `role`, or none for a label (`f(max: 1)`, `break outer`).
fn dart_role(node: Node<'_>) -> Option<Role> {
    let parent = node.parent()?;
    let kind = parent.kind();
    let field = field_of(parent, node);
    match kind {
        "label" | "labeled_statement" | "break_statement" | "continue_statement" => None,
        "assignable_expression" if matches!(field, None | Some("property")) => Some(Role::Write),
        "annotation" => Some(Role::Read),
        "formal_parameter" | "catch_clause" => Some(Role::Decl),
        _ if field == Some("name") => Some(Role::Decl),
        _ => Some(Role::Read),
    }
}

/// The field `child` fills in `parent` (`name`, `left`, `value`, ...).
fn field_of<'t>(parent: Node<'t>, child: Node<'t>) -> Option<&'t str> {
    let mut c = parent.walk();
    if !c.goto_first_child() {
        return None;
    }
    loop {
        if c.node() == child {
            return c.field_name();
        }
        if !c.goto_next_sibling() {
            return None;
        }
    }
}

/// Whether the leaf reads the name, writes it, or declares a local or parameter of that name.
fn role(node: Node<'_>) -> Role {
    let (mut parent, mut child) = match node.parent() {
        Some(p) => (p, node),
        None => return Role::Read,
    };
    // `a, b = ..`, `x, y := ..`, `let (a, b) = ..`: the name sits in a list.
    while matches!(
        parent.kind(),
        "expression_list" | "pattern_list" | "tuple_pattern" | "list_pattern" | "identifier_list"
    ) {
        match parent.parent() {
            Some(p) => (parent, child) = (p, parent),
            None => return Role::Read,
        }
    }
    let kind = parent.kind();
    let field = field_of(parent, child);
    // Python `(x := ..)`, `except E as x`, `case x`, `case {"a": x}`, `case [*x]`, `case P() as x`.
    let bound = match kind {
        "named_expression" => field == Some("name"),
        "as_pattern_target" | "splat_pattern" => true,
        "as_pattern" => child.prev_sibling().is_some_and(|s| s.kind() == "as"),
        "dotted_name" => {
            parent.named_child_count() == 1
                && (parent.parent())
                    .is_some_and(|p| matches!(p.kind(), "case_pattern" | "union_pattern"))
        }
        _ => false,
    };
    if bound {
        return Role::Assign;
    }
    if kind.contains("parameter") {
        return if matches!(field, Some("value" | "default_value" | "default" | "type")) {
            Role::Read
        } else {
            Role::Decl
        };
    }
    let assignment = kind.contains("assignment");
    let declares = [
        "declarat", "_spec", "let_", "for_", "binding", "catch", "with_", "_item", "lambda",
        "arrow",
    ]
    .iter()
    .any(|k| kind.contains(k));
    match field {
        Some("left") if kind == "assignment" || kind == "augmented_assignment" => Role::Assign,
        Some("left" | "name") if assignment => Role::Write,
        Some("name" | "pattern" | "left" | "parameter" | "alias" | "declarator") if declares => {
            Role::Decl
        }
        // Kotlin `val MAX = ..` names it in an unlabeled child.
        None if kind == "variable_declaration" => Role::Decl,
        _ if kind.contains("update") => Role::Write,
        _ => Role::Read,
    }
}
