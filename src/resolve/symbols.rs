//! Exploring a symbol: a file's outline, a name's definitions and candidates, and the uses of a
//! type.

use super::session::GoPkg;
use super::sql::{CHANGE_RANK, is_foreign_key, is_sql_change, sql_change};
use super::*;
use crate::ir::{FieldDef, MOD_PRIVATE, MOD_SELECTOR, fold_case};
use crate::lang::compact_text;
use crate::lang::web::{LAZY_IMPORT, defines_component, is_component};
use crate::text::word_hits;

/// How many calls on a receiver of unknown type one answer lists as guesses of the asked member.
const MAX_SOLE_ROWS: usize = 20;

/// Whether `f`, a field of `td`, is a member: a primary constructor's parameters, which stand
/// before the class body, are none unless they declare one, as a Scala case class's
/// first list does. A Java record's line shows its own; Kotlin has symbols for them.
fn is_member(facts: &FileFacts, src: &str, td: &TypeDef, f: &FieldDef) -> bool {
    let head = src.get(td.span.start_byte..f.span.start_byte);
    let own = src.get(f.span.start_byte..f.span.end_byte).unwrap_or("");
    match facts.lang {
        LangId::Java => !own.starts_with('('),
        LangId::Kotlin => false,
        LangId::Scala => {
            let declared = own.split(['=', ':']).next().unwrap_or("");
            let words: Vec<&str> = head.unwrap_or("").split_whitespace().collect();
            let case_class = words
                .windows(3)
                .any(|w| w[0] == "case" && w[1] == "class" && w[2].starts_with(&td.name));
            // Between two parameters of one list there is no `)`.
            let first_list = || {
                (td.fields.windows(2))
                    .take_while(|w| w[0].span.start_byte < f.span.start_byte)
                    .filter_map(|w| src.get(w[0].span.end_byte..w[1].span.start_byte))
                    .all(|gap| !gap.contains(')'))
            };
            declared
                .split_whitespace()
                .any(|w| w == "val" || w == "var")
                || case_class && first_list()
        }
        _ => true,
    }
}

/// The line that names `f`, below the decorators its span may start with.
fn field_line(src: &str, f: &FieldDef) -> usize {
    let start = f.span.start_line;
    if start == f.span.end_line {
        return start;
    }
    let own = src.get(f.span.start_byte..f.span.end_byte).unwrap_or("");
    let (mut depth, mut quote, mut seen, mut prev) = (0, None, 0, ' ');
    // Not the name in a decorator's arguments (`@Column({ name: "title" })`), as one, or in a
    // comment, which is read as a quote that ends with its line or `*/`.
    let at = word_hits(own, &f.name, false, false).find(|&at| {
        for c in own.get(seen..at).unwrap_or("").chars() {
            match (quote, c) {
                (Some('/'), '/') if prev != '*' => {}
                (Some(q), _) if q == c => quote = None,
                (Some(_), _) => {}
                (None, '/') if prev == '/' => quote = Some('\n'),
                (None, '*') if prev == '/' => quote = Some('/'),
                (None, '"' | '\'' | '`') => quote = Some(c),
                (None, '(' | '[' | '{') => depth += 1,
                (None, ')' | ']' | '}') => depth -= 1,
                _ => {}
            }
            prev = c;
        }
        seen = at;
        depth == 0 && quote.is_none() && !own.get(..at).is_some_and(|h| h.ends_with('@'))
    });
    let above = at.and_then(|at| own.get(..at));
    start + above.map_or(0, |h| h.matches('\n').count())
}

/// The fields of `td` that no symbol of its file speaks for, for its row in an outline.
fn outline_fields(facts: &FileFacts, src: &str, td: &TypeDef) -> Vec<FieldResult> {
    // C# fields have rows of their own (`symbolless_members`).
    if facts.lang == LangId::CSharp {
        return Vec::new();
    }
    // An enum's own row stands for its values, whose type is the enum.
    let value = |f: &FieldDef| {
        td.kind == TypeKind::Enum
            && (!matches!(
                facts.lang,
                LangId::Java | LangId::Php | LangId::Dart | LangId::Scala
            ) || f.type_ref.as_ref().is_some_and(|t| t.base == td.name))
    };
    let has_row = |f: &FieldDef| {
        (facts.symbols.iter()).any(|s| {
            s.span.start_line == f.span.start_line
                && s.span.start_byte < f.span.end_byte
                && f.span.start_byte < s.span.end_byte
                && s.name == f.name
        })
    };
    let mut fields: Vec<FieldResult> = (td.fields.iter())
        .filter(|f| !value(f) && is_member(facts, src, td, f))
        .filter(|f| !has_row(f))
        .map(|f| FieldResult {
            name: f.name.clone(),
            line: field_line(src, f),
        })
        .collect();
    fields.sort_by_key(|f| f.line);
    if facts.lang == LangId::Python {
        // `name: str` in the class and `self.name = name` in a method are one attribute.
        let mut seen = HashSet::new();
        fields.retain(|f| seen.insert(f.name.clone()));
    }
    fields
}

impl QuerySession {
    pub(super) fn explore_file_outline(
        &mut self,
        raw_query: &str,
        file_path: &Path,
        max_results: usize,
        include_source: bool,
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
        // An enum's own row stands for its values; a positional record's line for its parameters.
        for td in facts.types.iter().filter(|t| t.kind != TypeKind::Enum) {
            defs.extend(self.symbolless_members(facts, td).into_iter().filter(|d| {
                let at = (d.def.span.start_line, d.def.span.end_line);
                seen_defs.insert((at.0, at.1, d.def.signature.clone()))
            }));
        }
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
            // A tag is one row under whichever of its spellings comes first.
            let mut seen_calls: HashSet<(usize, String)> = HashSet::new();
            for c in &facts.calls {
                let is_custom_tag =
                    src_bytes.and_then(|b| b.get(c.byte_offset.saturating_sub(1))) == Some(&b'<');
                let is_test_hook = c.callee_name.starts_with("data-test")
                    || c.callee_name.starts_with("data-cy")
                    || c.callee_name.starts_with("data-qa");
                if (c.receiver.is_some() || is_custom_tag || is_test_hook)
                    && seen_calls.insert(match is_custom_tag {
                        true => (c.byte_offset, String::new()),
                        false => (c.line, c.callee_name.clone()),
                    })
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
            &label, // Config outlines can be huge (`package-lock.json`): they keep `max_results`.
            if facts.lang.is_config() {
                max_results
            } else {
                max_results.max(MIN_OUTLINE_RESULTS)
            },
            false,
            Answer {
                defs: &defs,
                type_defs: &type_defs,
                calls: &outline_calls,
                ..Answer::default()
            },
        );
        // The outline's defs carry no source; its rows keep their lines unless asked for
        // locations only.
        res.include_source = include_source;
        res.outline = true;
        let src = self.sources.get(file_path).map_or("", String::as_str);
        for (row, td) in res.types.iter_mut().zip(&facts.types) {
            row.fields = outline_fields(facts, src, td);
        }
        res.outline_file = Some(file_path.to_path_buf());
        // Where the line is the content (a selector, a column, a heading, a key's value), it stays.
        res.names_only = !include_source
            && !facts.lang.is_config()
            && !matches!(
                facts.lang,
                LangId::Markdown | LangId::Proto | LangId::Html | LangId::Css | LangId::Sql
            );
        if nested_keys > 0 {
            res.scope_note = Some(format!(
                "{nested_keys} deeper key(s) not listed; ask for one by its path (`a.b.c`)."
            ));
        }
        Ok(res)
    }

    /// A field, property or enum member as a definition of its own.
    /// `lines`: the file's.
    fn field_def(
        &self,
        facts: &FileFacts,
        lines: &[&str],
        td: &TypeDef,
        f: &FieldDef,
    ) -> MatchedDef {
        let src = self.sources.get(&facts.path).map_or("", String::as_str);
        let signature = (facts.declared_from.get(&f.span.start_byte))
            .and_then(|&from| src.get(from..f.span.end_byte))
            .map(compact_text)
            .or_else(|| {
                let line = lines.get(f.span.start_line.saturating_sub(1))?;
                Some(line.trim().to_string())
            })
            .unwrap_or_else(|| f.name.clone());
        MatchedDef {
            path: facts.path.clone(),
            // No symbol: a field has no body to collect callees from.
            sym_idx: usize::MAX,
            def: SymbolDef {
                name: f.name.clone(),
                owner_type: Some(td.name.clone()),
                kind: SymbolKind::Variable,
                return_type: f.type_ref.clone(),
                signature,
                span: f.span,
                ..Default::default()
            },
        }
    }

    /// The members of `td` its file has no symbol for: a C# entity is made of them.
    // shortcut: C# only; other outlines name fields on the type's row, `## Members` leaves them out.
    pub(super) fn symbolless_members(&self, facts: &FileFacts, td: &TypeDef) -> Vec<MatchedDef> {
        if facts.lang != LangId::CSharp {
            return Vec::new();
        }
        let bodied: HashSet<usize> = facts.symbols.iter().map(|s| s.span.start_byte).collect();
        let lines: Vec<&str> =
            (self.sources.get(&facts.path)).map_or_else(Vec::new, |src| src.lines().collect());
        // A class's primary constructor parameters stand before its body and are no members;
        // a record's are properties (C# 15.2.8, 15.16.2).
        let src = self.sources.get(&facts.path).map_or("", String::as_str);
        let member = |f: &FieldDef| {
            facts.declared_from.contains_key(&f.span.start_byte)
                || (src.get(td.span.start_byte..f.span.start_byte)).is_none_or(|h| h.contains('{'))
        };
        (td.fields.iter())
            .filter(|f| !bodied.contains(&f.span.start_byte) && member(f))
            .map(|f| self.field_def(facts, &lines, td, f))
            .collect()
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn explore_symbol(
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
        self.rule_scan = None;
        self.files_by_name.clear();
        self.files_by_dir.clear();
        let (mut candidates, exact_types, hierarchy_types, kin) = if let Some(owner) = owner_type {
            self.owner_candidates(raw_query, owner, symbol)?
        } else {
            let candidates = self.symbol_candidates(symbol, arg_types.is_some())?;
            (candidates, HashSet::new(), HashSet::new(), None)
        };

        // Go `store.New`, `state.Store`: the bare name's answer, within that package.
        if let Some(owner) = owner_type
            && let Some(pkg) = self.go_package_of(owner, symbol, &candidates)?
        {
            self.go_pkg = Some(pkg);
            let res = match arg_types {
                Some(_) => self.explore_symbol(
                    raw_query,
                    None,
                    symbol,
                    arg_types,
                    false,
                    max_results,
                    include_source,
                ),
                None => {
                    self.explore_single_ident(raw_query, symbol, false, max_results, include_source)
                }
            };
            self.go_pkg = None;
            return res;
        }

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
            if self.only_home && self.prefer_path.as_ref() != Some(path) {
                continue;
            }
            let ci = facts.lang.is_case_insensitive();
            for (idx, sym) in facts.symbols.iter().enumerate() {
                if !eq_name(&sym.name, symbol, ci) {
                    continue;
                }
                let elsewhere = |g: &GoPkg| sym.owner_type.is_some() || !g.declares_in(path);
                if self.go_pkg.as_ref().is_some_and(elsewhere) {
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
                            && ts_namespace_at(facts, &sym.span)
                                .is_some_and(|n| eq_name(n, owner, ci)))
                        || (sym.owner_type.is_none()
                            && owner_module.as_deref().is_some_and(|m| in_module(path, m)));
                    // C# local functions and some Java anonymous classes' methods are recorded
                    // with the class around them, not as `Outer$1`'s: no members a relative of
                    // it inherits or overrides.
                    let inner = || {
                        matches!(facts.lang, LangId::CSharp | LangId::Java)
                            && !sym_owner.contains('$')
                            && !eq_name(sym_owner, owner, ci)
                            && enclosing_function(facts, idx).is_some_and(|f| {
                                // A type declared inside that function has members of its own.
                                let f = facts.symbols[f].span;
                                !facts.types.iter().any(|t| {
                                    t.name == sym_owner
                                        && f.start_byte <= t.span.start_byte
                                        && t.span.end_byte <= f.end_byte
                                })
                            })
                    };
                    if !matches_owner || inner() {
                        continue;
                    }
                }
                if let Some(expected_args) = arg_types
                    && !def_matches_arg_types(sym, expected_args)
                    && !(facts.lang == LangId::CSharp && cs_operand_named(sym, expected_args))
                {
                    continue;
                }
                defs.push(MatchedDef::new(path, idx, sym));
            }
        }
        // C# and Java: a signature that spells one overload's parameter types as written names that
        // overload alone (`L(long)` beside `L(int)`, `Pa(int[])` beside `Pa(int)`, `P2(int...)`
        // beside `P2(int)`); when none is spelled so, all stay.
        if arg_types.is_some() {
            for lang in [LangId::CSharp, LangId::Java] {
                let of = |d: &MatchedDef| self.files.get(&d.path).is_some_and(|f| f.lang == lang);
                if defs
                    .iter()
                    .any(|d| of(d) && spells(raw_query, &d.def, lang))
                {
                    defs.retain(|d| !of(d) || spells(raw_query, &d.def, lang));
                }
            }
        }
        // `Storage.Name`, `Color.Red`: a field, property, constant or enum member.
        let only_members = defs.iter().all(|d| d.def.kind == SymbolKind::Variable);
        // A bare `vlastniNazev` names a field when no method does. Only a compound name
        // (camelCase, snake_case): `size` or `id` is in half the classes.
        // A C# property goes by any name, beside those with a body (`Total => ..`): how it is
        // written must not decide whether it is found.
        let compound = symbol.chars().skip(1).any(|c| c.is_uppercase() || c == '_');
        let bare_fields = owner_type.is_none();
        let bodied = !defs.is_empty();
        let property = |facts: &FileFacts, at: usize| facts.declared_from.contains_key(&at);
        let mut bare_exact: HashSet<String> = HashSet::new();
        let mut beside_methods = Vec::new();
        if (only_members || bare_fields) && arg_types.is_none() {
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
                        || (bare_fields
                            && (bodied || !compound)
                            && !property(facts, f.span.start_byte))
                        || defs
                            .iter()
                            .chain(&found)
                            .any(|d| d.path == *path && d.def.span.start_line == f.span.start_line)
                    {
                        continue;
                    }
                    let lines = self.sources.get(path).map_or("", String::as_str).lines();
                    found.push(self.field_def(facts, &lines.collect::<Vec<_>>(), td, f));
                }
            }
            if bare_fields && !bodied {
                bare_exact = (found.iter())
                    .filter_map(|d| d.def.owner_type.clone())
                    .collect();
            }
            if !only_members {
                beside_methods.clone_from(&found);
            }
            defs.extend(found);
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
            beside_methods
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
                        defs.push(MatchedDef::new(path, idx, sym));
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
        self.related = kin;
        if let Some(kin) = &self.related {
            let related = |d: &MatchedDef| {
                (d.def.owner_type.as_deref()).is_none_or(|o| {
                    Some(o) == owner_type
                        || (self.owner_home(&d.path, o, Some(&d.def.span)))
                            .is_none_or(|home| kin.may_be(o, &home))
                })
            };
            defs.retain(related);
            field_defs.retain(related);
        }
        let (mut calls, mut filtered_out, mut unresolved) = self.match_symbol_calls(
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
        // The rules list the calls of the name and, for a Java field, of its accessors.
        for name in std::iter::once(symbol).chain(accessors.iter().map(String::as_str)) {
            let (out, untyped) = self.apply_rules(
                owner_type,
                name,
                &defs,
                &mut calls,
                arg_types,
                twins.as_ref().map(|t| t.meant.as_str()),
            );
            filtered_out += out;
            unresolved.extend(untyped);
        }
        // No value has a package's function: `x.New()` is another `New`, whatever `x` is.
        if let Some(g) = &self.go_pkg {
            let listed = calls.len();
            calls.retain(|c| {
                c.confidence == Confidence::Exact || g.writes(&c.path, &c.snippet, symbol)
            });
            filtered_out += listed - calls.len();
        }
        // C, C++: a function local to its file is not what another file's call means.
        let local = |d: &MatchedDef| d.def.owner_type.is_none() && d.def.decl.has(MOD_PRIVATE);
        if !defs.is_empty() && defs.iter().all(local) {
            let homes: Vec<&Path> = defs.iter().map(|d| d.path.as_path()).collect();
            let hidden = self.cannot_see(&homes);
            let listed = calls.len();
            calls.retain(|c| {
                c.reason != "direct call" || !self.files.get(&c.path).is_some_and(&hidden)
            });
            filtered_out += listed - calls.len();
        }

        if arg_types.is_none() {
            calls.extend(self.sql_string_uses(&candidates, symbol, owner_type));
        }

        // `getByTestId('login')`, `cy.get('[data-cy=login]')` use a `data-testid="login"` hook,
        // `getElementById('login')` an id.
        let hook_def = defs.iter().any(|d| {
            ["data-test", "data-cy", "data-qa", " id=\""]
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
            arg_types,
            &defs,
            &exact_types,
            &hierarchy_types,
            &mut calls,
        );
        // A member no def declares any more (a field a diff removed): its accesses on the owner.
        let gone_member = defs.is_empty() && owner_type.is_some() && !exact_types.is_empty();
        let mut unknown = Vec::new();
        let hierarchy_types = self.kotlin_heirs(owner_type, &field_defs, hierarchy_types);
        if field_query || !field_defs.is_empty() || gone_member {
            unknown = self.match_field_accesses(
                &candidates,
                symbol,
                &field_defs,
                &exact_types,
                &hierarchy_types,
                &mut calls,
            );
        }
        if field_query || defs.is_empty() {
            let xml = self.mapper_xml_files(&candidates, symbol);
            calls.extend(self.sql_string_uses(&xml, symbol, owner_type));
            let owners = exact_types.union(&hierarchy_types).cloned().collect();
            let (named, open): (Vec<_>, Vec<_>) = (self
                .mapper_xml_members(&xml, symbol, &field_defs, &owners)
                .into_iter())
            .partition(|r| r.confidence != Confidence::Unresolved);
            calls.extend(named);
            unknown.extend(open);
        }
        // A module-level constant or variable (`RATE`, `conf.MAX_RETRY`): only then, so function,
        // type and member queries pay nothing.
        let mut unsearched_lang = None;
        let mut unplaced = Vec::new();
        if field_query {
            calls.extend(self.sql_column_uses(&candidates, symbol, owner_type, &field_defs));
        }
        // JavaScript, Dart: a function of the name elsewhere does not end the uses of its variables.
        let mut values = Vec::new();
        if field_query {
            values.clone_from(&field_defs);
        } else if arg_types.is_none() {
            // `src/app.js path` asks for that file's.
            let home = (self.prefer_path.as_ref()).filter(|h| defs.iter().any(|d| d.path == **h));
            let ts_js = |p: &PathBuf| {
                (self.files.get(p)).is_some_and(|f| f.lang.is_ts_js() || f.lang == LangId::Dart)
            };
            let ours = |d: &&MatchedDef| ts_js(&d.path) && home.is_none_or(|h| d.path == *h);
            values.extend(defs.iter().filter(ours).cloned());
        }
        if !values.is_empty() && owner_type.is_none() {
            let (unexplained, lang) =
                self.match_module_name_uses(&candidates, symbol, &values, &mut calls);
            filtered_out += unexplained.len();
            unplaced = unexplained;
            unsearched_lang = lang;
        }
        self.fixture_uses(&candidates, symbol, &defs, &mut calls);
        if owner_type.is_none() && arg_types.is_none() {
            let functions: Vec<(PathBuf, usize)> = (defs.iter())
                .filter(|d| d.def.owner_type.is_none() && d.def.kind == SymbolKind::Function)
                .filter(|d| {
                    self.files.get(&d.path).is_some_and(|f| {
                        f.lang == LangId::Python && enclosing_function(f, d.sym_idx).is_none()
                    })
                })
                .map(|d| (d.path.clone(), d.def.span.start_byte))
                .collect();
            self.python_name_uses(&candidates, symbol, &functions, &mut calls);
        }
        // Accesses on a receiver of unknown type, as calls on one: rows of a bare name, and of
        // `Type.field` when no other type has the name; else only counted and placed.
        unknown.retain(|u| !(calls.iter()).any(|c| c.line == u.line && c.path == u.path));
        if owner_type.is_none() {
            calls.extend(unknown);
        } else {
            let names = accessors.iter().map(String::as_str).chain([symbol]);
            let family = |o: &str, ci| {
                set_contains(&exact_types, o, ci) || set_contains(&hierarchy_types, o, ci)
            };
            // A type `--exclude` hides may define the name too.
            let rivals = (crate::vfs::exclude_note().is_none())
                .then(|| {
                    self.rival_langs(names, &defs, arg_types.is_some(), twins.as_ref(), family)
                })
                .flatten();
            let only = |c: &MatchedCall| {
                let lang = self.files.get(&c.path).map(|f| f.lang);
                (rivals.as_ref().zip(lang)).is_some_and(|(r, l)| !r.iter().any(|&r| l.can_call(r)))
            };
            // A field without a definition, or a Scala `val`, is met as a call and as an access.
            let met: HashSet<(&Path, usize)> = (unresolved.iter())
                .map(|c| (c.path.as_path(), c.line))
                .collect();
            unknown.retain(|u| !met.contains(&(u.path.as_path(), u.line)));
            filtered_out += unknown.len();
            unresolved.extend(unknown);
            // Past a screenful the name is a common one (a library's, a column's): such calls
            // stay counted places, where rows would bury the answer under guesses.
            let guesses = (unresolved.iter().filter(|c| only(c)).count())
                + (calls.iter())
                    .filter(|c| c.reason == UNKNOWN_RECEIVER && only(c))
                    .count();
            let only = |c: &MatchedCall| guesses <= MAX_SOLE_ROWS && only(c);
            let (mut sole, rest): (Vec<_>, Vec<_>) = unresolved.into_iter().partition(only);
            unresolved = rest;
            filtered_out = filtered_out.saturating_sub(sole.len());
            // The rules list some of these themselves.
            let listed = (calls.iter_mut()).filter(|c| c.reason == UNKNOWN_RECEIVER && only(c));
            for c in listed.chain(&mut sole) {
                c.confidence = Confidence::Probable;
                c.reason = format!("{UNKNOWN_RECEIVER}, no other type defines the name");
                c.sort_rank = u8::MAX;
            }
            calls.extend(sole);
        }

        // `.user-card` asks for the class and `<user-card>` for the tag: in a template, the
        // row of the other kind goes. A tag's call starts right behind its `<`.
        let want_tag = match raw_query.trim().chars().next() {
            Some('<') => Some(true),
            Some('.') => Some(false),
            _ => None,
        };
        let mut other_kind = Vec::new();
        if let Some(want_tag) = want_tag.filter(|_| owner_type.is_none()) {
            calls.retain(|c| {
                let template = self.files.get(&c.path).filter(|f| f.lang == LangId::Html);
                let src = self.sources.get(&c.path).map(String::as_bytes);
                let mut tags = (template.iter().flat_map(|f| &f.calls))
                    .filter(|s| s.line == c.line && s.callee_name == symbol)
                    .map(|s| src.and_then(|b| b.get(s.byte_offset.wrapping_sub(1))) == Some(&b'<'))
                    .peekable();
                let keep = tags.peek().is_none() || tags.any(|tag| tag == want_tag);
                if !keep {
                    other_kind.push((c.path.clone(), c.line));
                }
                keep
            });
        }

        calls.sort_by(|a, b| {
            (is_sql_change(&a.reason).cmp(&is_sql_change(&b.reason)))
                .then_with(|| a.confidence.cmp(&b.confidence))
                .then_with(|| a.sort_rank.cmp(&b.sort_rank))
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.line.cmp(&b.line))
        });

        let (callees, callee_defs, domain_callees) =
            self.collect_outgoing_callees(&defs, max_results);
        if owner_type.is_some() {
            self.add_go_implementations(&mut defs)?;
        }
        let suggestions = if defs.is_empty() && calls.is_empty() && filtered_out == 0 {
            self.suggest_similar_names(symbol)
        } else {
            Vec::new()
        };

        let mut res = self
            .build_result(
                raw_query,
                symbol,
                max_results,
                include_source,
                Answer {
                    defs: &defs,
                    calls: &calls,
                    filtered_out,
                    callees: &callees,
                    suggestions: &suggestions,
                    ..Answer::default()
                },
            )
            .with_callee_defs(callee_defs, domain_callees);
        let unresolved_at: Vec<(PathBuf, usize)> =
            (unresolved.into_iter()).map(|u| (u.path, u.line)).collect();
        res.unresolved_out = unresolved_at.len() + unplaced.len();
        let mut left = self.unclassified(symbol, &defs, &[], &calls);
        self.account_judged_calls(&mut left, symbol, &candidates, &defs);
        for (path, line) in unresolved_at.iter().chain(&unplaced) {
            left.account(path, *line);
        }
        for (path, line) in &other_kind {
            left.restore(path, *line);
        }
        res.unclassified = vec![left];
        res.unresolved_at = (unresolved_at.iter())
            .map(|(p, line)| (self.rel_path(p), *line))
            .collect();
        let in_test = |(path, line): &&(PathBuf, usize)| {
            let symbols = self.files.get(path).map_or(&[][..], |f| &f.symbols);
            symbols.iter().any(|s| {
                s.kind == SymbolKind::Test && (s.span.start_line..=s.span.end_line).contains(line)
            })
        };
        res.unresolved_in_tests = (unresolved_at.iter().filter(in_test))
            .map(|(p, line)| (self.rel_path(p), *line))
            .collect();
        res.uses_note = unsearched_lang.map(|l| {
            format!(
                "uses of module-level names are not resolved for {}; search `\"{symbol}\"` for the exact text",
                l.as_str()
            )
        })
        .or(res.uses_note.take());
        Ok(res)
    }

    /// The languages where a type outside the queried `family` has a member of one of `names`, so
    /// that a receiver of unknown type may be one; none known when the files naming it were not
    /// all read, a library's own type may be the receiver as well, or the query asks for one overload
    /// (`typed_args`) and nothing tells which one the call means.
    fn rival_langs<'n>(
        &self,
        names: impl Iterator<Item = &'n str> + Clone,
        defs: &[MatchedDef],
        typed_args: bool,
        twins: Option<&Twins>,
        family: impl Fn(&str, bool) -> bool,
    ) -> Option<HashSet<LangId>> {
        let member = defs.iter().any(|d| d.def.owner_type.is_some());
        let unread = self.rules_unjudged || self.naming.1 || crate::search::cancelled();
        if !member || unread || typed_args || names.clone().any(rules::library_member) {
            return None;
        }
        // A `path` below the repository root hides the types outside it.
        if find_repo_root(&self.root, None).is_some_and(|repo| repo != self.root) {
            return None;
        }
        for (lang, builtin) in [
            (LangId::Python, tables::PY_BUILTIN_METHODS),
            (LangId::Ruby, tables::RUBY_BUILTIN_METHODS),
        ] {
            let of = |d: &MatchedDef| self.files.get(&d.path).is_some_and(|f| f.lang == lang);
            if names.clone().any(|n| builtin.contains(&n)) && defs.iter().any(of) {
                return None;
            }
        }
        let mut out = HashSet::new();
        for (path, f) in &self.files {
            let ci = f.lang.is_case_insensitive();
            let named = |n: &str| names.clone().any(|m| eq_name(n, m, ci));
            let twin = |o: &str, span: &Span| {
                twins.is_some_and(|tw| {
                    o == tw.owner
                        && (self.owner_home(path, o, Some(span))).is_some_and(|h| h != tw.meant)
                })
            };
            let other = |o: &str, span: &Span| !family(o, ci) || twin(o, span);
            // An extension method is its static class's too, and one of the queried ones.
            let queried = |s: &SymbolDef| {
                (defs.iter()).any(|d| d.path == *path && d.def.span.start_byte == s.span.start_byte)
            };
            let methods = f.symbols.iter().any(|s| {
                named(&s.name)
                    && (s.owner_type.as_deref()).is_some_and(|o| other(o, &s.span))
                    && !queried(s)
            });
            // A table's column and a configuration's key are no type's members.
            let typed = f.lang != LangId::Sql && !f.lang.is_config();
            if typed
                && (methods
                    || (f.types.iter()).any(|t| {
                        t.fields
                            .iter()
                            .any(|x| named(&x.name) && other(&t.name, &x.span))
                    }))
            {
                out.insert(f.lang);
            }
        }
        Some(out)
    }

    /// `explore_symbol` of `owner.symbol`, written `term`. A nested object literal is recorded
    /// under its path: `api.users.list` asks for `list` of `api.users`, and so does `users.list`
    /// where nothing else has it.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn explore_qualified(
        &mut self,
        raw_query: &str,
        term: &str,
        owner: Option<&str>,
        symbol: &str,
        arg_types: Option<&[String]>,
        max_results: usize,
        include_source: bool,
    ) -> Result<ExploreResult, String> {
        let explore = |s: &mut Self, owner: Option<&str>| {
            s.explore_symbol(
                raw_query,
                owner,
                symbol,
                arg_types,
                false,
                max_results,
                include_source,
            )
        };
        let res = explore(self, owner)?;
        let Some(owner) = owner else {
            return Ok(res);
        };
        if res.total_defs == 0 && !starts_uppercase(owner) && arg_types.is_none() {
            // Rust `messages::errored`: a function of a module.
            let scan = self.search_ident(symbol, MAX_SCAN_FILES)?;
            self.load_files_parallel(&scan.files);
            let mut homes = rules::module_homes(self.files.values(), symbol, |m| m == owner);
            homes.truncate(MAX_EXACT_TERMS);
            let given = self.prefer_path.clone();
            let mut found: Option<ExploreResult> = None;
            for home in homes {
                self.prefer_path = Some(home);
                self.only_home = true;
                let of = explore(self, None);
                self.only_home = false;
                self.prefer_path = given.clone();
                let mut of = of?;
                // shortcut: same-named functions of two inline modules of one file are listed
                // together; tell them apart by span when a real file needs it.
                if of.total_defs > 1 {
                    let note = "several modules of one file declare";
                    (of.notes).push(format!("{note} `{symbol}`; rows are of all of them"));
                }
                match &mut found {
                    Some(f) => f.absorb(of),
                    None => found = Some(of),
                }
            }
            if let Some(found) = found {
                return Ok(found);
            }
        }
        let (written, mut paths) = self.literal_paths(term, owner, symbol);
        if !written && res.total_defs > 0 {
            return Ok(res);
        }
        let more = paths.len().saturating_sub(MAX_EXACT_TERMS);
        paths.truncate(MAX_EXACT_TERMS);
        let mut found = (!written && res.total_calls > 0).then(|| res.clone());
        for path in paths {
            let of = explore(self, Some(&path))?;
            match &mut found {
                Some(f) => f.absorb(of),
                None => found = Some(of),
            }
        }
        let mut found = found.unwrap_or(res);
        if more > 0 {
            found.scope_note = Some(format!(
                "{more} more object(s) under another path have `{owner}.{symbol}`; ask by the whole path."
            ));
        }
        Ok(found)
    }

    /// The nested object literals with the member that `term` names: by the whole path (then
    /// `true`), or by its end.
    fn literal_paths(&self, term: &str, owner: &str, symbol: &str) -> (bool, Vec<String>) {
        let member = format!("{owner}.{symbol}");
        let path = (term.split(|c: char| !is_ident_dollar(c) && c != '.'))
            .find(|w| w.ends_with(&member))
            .and_then(|w| w.strip_suffix(symbol)?.strip_suffix('.'))
            .unwrap_or(owner);
        let end = format!(".{path}");
        let mut out: Vec<String> = (self.files.values())
            .filter(|f| matches!(f.lang, LangId::TypeScript | LangId::Html))
            .flat_map(|f| &f.symbols)
            .filter(|s| s.name == symbol)
            .filter_map(|s| s.owner_type.as_ref())
            .filter(|o| o.contains('.') && (*o == path || o.ends_with(&end)))
            .cloned()
            .collect();
        let written = out.iter().any(|o| o == path);
        out.retain(|o| !written || o == path);
        out.sort_unstable();
        out.dedup();
        (written, out)
    }

    /// Qualified queries mostly resolve from the files that mention the owner or member;
    /// a helper's type in another file (`repo.find(1).save()` with `Repo` elsewhere) is
    /// found by file name (`files_named`), as a content walk would double the query time.
    pub(super) fn owner_candidates(
        &mut self,
        raw_query: &str,
        owner: &str,
        symbol: &str,
    ) -> Result<OwnerScope, String> {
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
        let scan = scan_owner_and_symbol(
            &self.root,
            &owner_pat,
            &sym_pat,
            &exts,
            MAX_OWNER_FILES,
            MAX_SYMBOL_ONLY_FILES,
        )?;
        self.note_truncated(scan.truncated_files);
        let naming = scan.owner_and_symbol.iter().chain(&scan.symbol_only);
        self.naming = (naming.cloned().collect(), scan.truncated_files > 0);
        let both = scan.owner_and_symbol.iter();
        self.rule_scan = Some(both.chain(&scan.owner_only).cloned().collect());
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
        // The aliases of the owner, which another file may name it by.
        let aliased = (owner_parse_list.iter().filter_map(|p| self.files.get(p)))
            .any(|f| twins::follows_aliases(f.lang));
        if aliased {
            let pat = format!(r"\b(?:typealias|type)\s+\w+\s*=\s*[\w.]*{owner_pat}");
            let files = filter_paths_matching(&scan.owner_only, &pat, MAX_SYMBOL_ONLY_PARSE)?;
            self.load_files_parallel(&files);
        }
        // Rust: a file may call `symbol` without writing it or the owner's name.
        // Only a trait impl's method is called so (`impl Add for Money`).
        let trait_method = || {
            (owner_parse_list.iter().filter_map(|p| self.files.get(p)))
                .filter(|f| f.lang == LangId::Rust)
                .flat_map(|f| &f.symbols)
                .any(|s| {
                    s.name == symbol
                        && s.trait_name.is_some()
                        && s.owner_type.as_deref() == Some(owner)
                })
        };
        if let Some(p) = rust_implied_pattern(symbol).filter(|_| trait_method()) {
            let files = find_candidate_files(&self.root, p, &["rs"], MAX_SYMBOL_ONLY_PARSE)?;
            self.note_truncated(files.total_matched.saturating_sub(files.files.len()));
            self.load_files_parallel(&files.files);
        }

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
        let mut below = down.clone();
        let known = |ts: &[String]| -> Vec<String> {
            ts.iter()
                .filter(|t| !IGNORED_UNIVERSAL_TYPES.contains(&t.as_str()))
                .cloned()
                .collect()
        };
        let usable = |ts: &[String]| -> Vec<String> {
            ts.iter().filter(|t| t.len() >= 3).cloned().collect()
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
            let up_known = known(&up);
            let down_known = known(&down);
            if up_known.is_empty() && down_known.is_empty() {
                break;
            }
            let up_tokens = usable(&up_known);
            let down_tokens = usable(&down_known);
            let mut all_tokens = up_tokens.clone();
            all_tokens.extend(down_tokens.iter().cloned());
            if !scan.symbol_only.is_empty()
                && !all_tokens.is_empty()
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
                // Matching loaded declarations needs no length floor; other languages keep it
                // until their spec maps are re-run.
                let (ups, downs) = if facts.lang == LangId::Java {
                    (&up_known, &down_known)
                } else {
                    (&up_tokens, &down_tokens)
                };
                for td in &facts.types {
                    if td
                        .supertypes
                        .iter()
                        .any(|s| downs.iter().any(|ft| eq_name(s, ft, ci)))
                        && !set_contains(&seen_types, &td.name, ci)
                    {
                        next_down.push(td.name.clone());
                    }
                    if ups.iter().any(|ft| eq_name(&td.name, ft, ci)) {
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
            below.extend(next_down.iter().cloned());
            down = next_down;
        }

        // The walk above went by name alone.
        let meant = self.twins(raw_query, owner, symbol).map(|t| t.meant);
        let kin = self.kin(owner, meant.as_deref(), &hierarchy);
        if let Some(kin) = &kin {
            hierarchy.retain(|t| kin.has(t));
            below.retain(|t| kin.has(t));
        }

        // C#: a base class's method may implement a derived class's interface (§19.6.5).
        let ifaces = self.cs_mapped_interfaces(owner, symbol, &below);
        if !ifaces.is_empty() {
            if let Ok(found) =
                filter_paths_matching(&scan.symbol_only, &alt_pat(&ifaces), MAX_SCAN_FILES)
            {
                self.load_files_parallel(&found);
                symbol_candidates.extend(found);
            }
            for i in &ifaces {
                hierarchy.extend(self.cs_declaring_ifaces(i, symbol));
            }
        }

        // C# extension methods (`app.MapDefaultEndpoints()`) are called without naming their
        // static class, so every file naming the method is a candidate.
        let extension_def = owner_parse_list.iter().any(|p| {
            self.files.get(p).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                f.lang.is_cs_vb()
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
                .filter(|p| for_path(p).is_some_and(|l| l.id.is_cs_vb()))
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
        // A C# operator use (`a + b`) never spells `op_Addition`: only files naming the owner can
        // hold it.
        // shortcut: a use without the owner's name (`a.Total + b.Total`) is not searched.
        let operator_def = crate::lang::csharp::is_operator_name(symbol)
            && owner_parse_list.iter().any(|p| {
                self.files.get(p).is_some_and(|f| {
                    f.lang == LangId::CSharp
                        && f.symbols.iter().any(|s| {
                            s.name == symbol && s.owner_type.as_deref().is_some_and(|o| o == owner)
                        })
                })
            });
        if operator_def {
            let dotnet: Vec<PathBuf> = scan
                .owner_only
                .iter()
                .filter(|p| for_path(p).is_some_and(|l| l.id.is_cs_vb()))
                .cloned()
                .collect();
            self.load_files_parallel(&dotnet);
            symbol_candidates.extend(dotnet);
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
        // `x | money` calls `MoneyPipe.transform`, naming neither.
        if symbol == "transform" {
            for pipe in self.selectors(owner) {
                let files = self.search_ident(&pipe, MAX_SCAN_FILES)?.files;
                self.load_files_parallel(&files);
                symbol_candidates.extend(files);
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
        } else if self.rule_scan.is_some() {
            // Too common a name to parse every file: the receiver rules see only the files
            // judged, and the answer says so where they run.
            self.rules_unjudged = true;
        }
        symbol_candidates.sort();
        symbol_candidates.dedup();
        Ok((symbol_candidates, exact, hierarchy, kin))
    }

    /// The selectors and pipe names Angular decorators in the loaded files give a class.
    pub(super) fn selectors(&self, class: &str) -> Vec<String> {
        let mut names: Vec<String> = (self.files.values())
            .filter(|f| f.lang.is_ts_js())
            .flat_map(|f| &f.symbols)
            .filter(|s| s.decl.has(MOD_SELECTOR))
            .filter(|s| s.return_type.as_ref().is_some_and(|t| t.base == class))
            .map(|s| s.name.clone())
            .collect();
        names.sort();
        names
    }

    /// `import UserCard from './UserCard.vue'`: a single-file component is named only by its
    /// file, which need not mention `UserCard` or `<user-card>`. The component files the
    /// candidates import under `pascal`, each once.
    fn sfc_imports(&self, candidates: &[PathBuf], pascal: &str) -> Vec<PathBuf> {
        let mut sfc: Vec<PathBuf> = candidates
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
        sfc.sort();
        sfc.dedup();
        sfc
    }

    /// Files that may define or call a bare `symbol`; `resolve_args` allows one helper lookup.
    pub(super) fn symbol_candidates(
        &mut self,
        symbol: &str,
        resolve_args: bool,
    ) -> Result<Vec<PathBuf>, String> {
        if let Some(pkg) = &self.go_pkg {
            let files = pkg.files();
            self.naming = (files.clone(), false);
            return Ok(files);
        }
        // Only allow 1 helper lookup when overload argument types need resolving.
        self.extra_walks_remaining = usize::from(resolve_args);
        let scan = self.search_ident(symbol, MAX_SCAN_FILES)?;
        self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
        self.naming = (scan.files.clone(), scan.total_matched > scan.files.len());
        let mut candidates = scan.files;
        self.load_files_parallel(&candidates);
        let pascal = pascal_case(symbol);
        let mut sfc = self.sfc_imports(&candidates, &pascal);
        // One a framework registers by its file name is imported nowhere, and its own file need
        // not say its name either.
        let mut registered = Vec::new();
        if symbol == pascal && (candidates.is_empty() || candidates.iter().any(|p| is_component(p)))
        {
            registered =
                find_candidate_files(&self.root, "", &["vue", "svelte"], usize::MAX)?.files;
            registered.retain(|p| defines_component(p, &pascal));
        }
        // A Vue component is written `<UserCard>` or `<user-card>`: where a Vue file is in
        // play, as a candidate or as the component imported, the files that spell it the other
        // way are too, with the component they import. Svelte's `<user-card>` is a custom
        // element, no component.
        let vue = |p: &PathBuf| p.extension().is_some_and(|e| e.eq_ignore_ascii_case("vue"));
        if candidates.iter().chain(&sfc).chain(&registered).any(vue)
            && let Some(other) = other_tag_spelling(symbol)
        {
            let more = self.search_ident(&other, MAX_SCAN_FILES)?.files;
            let more: Vec<PathBuf> = (more.into_iter())
                .filter(|p| !candidates.contains(p))
                .collect();
            self.load_files_parallel(&more);
            candidates.extend(more);
            sfc = self.sfc_imports(&candidates, &pascal);
        }
        for p in registered {
            if !candidates.contains(&p) && !sfc.contains(&p) {
                sfc.push(p);
            }
        }
        self.load_files_parallel(&sfc);
        candidates.extend(sfc);
        Ok(candidates)
    }

    /// C#, VB `Order Order { get; }`: the types in which a bare `Order` may be that member's
    /// value, not the type (Color Color): its class, those below and those nested in them, by
    /// their case-folded names.
    fn types_with_member(&self, candidates: &[PathBuf], ident: &str) -> HashSet<String> {
        let mut found: HashSet<String> = HashSet::new();
        for f in (candidates.iter().filter_map(|p| self.files.get(p))).filter(|f| f.lang.is_cs_vb())
        {
            let ci = f.lang.is_case_insensitive();
            let has = |t: &&TypeDef| t.fields.iter().any(|m| eq_name(&m.name, ident, ci));
            found.extend(f.types.iter().filter(has).map(|t| fold_case(&t.name)));
        }
        while !found.is_empty() {
            let mut more = Vec::new();
            for f in self.files.values().filter(|f| f.lang.is_cs_vb()) {
                let hit: Vec<&TypeDef> = (f.types.iter())
                    .filter(|t| found.contains(&fold_case(&t.name)))
                    .collect();
                more.extend(
                    (f.types.iter())
                        .filter(|t| {
                            t.supertypes.iter().any(|s| found.contains(&fold_case(s)))
                                || hit.iter().any(|o| span_within(&t.span, &o.span))
                        })
                        .map(|t| fold_case(&t.name)),
                );
            }
            let before = found.len();
            found.extend(more);
            if found.len() == before {
                break;
            }
        }
        found
    }

    /// The types that satisfy a queried Go interface, which nothing at them says.
    pub(super) fn add_go_implementers(
        &mut self,
        types: &[(PathBuf, TypeDef)],
        usages: &mut Vec<MatchedCall>,
    ) -> Result<(), String> {
        for (path, td) in types {
            if td.kind != TypeKind::Interface
                || self.files.get(path).is_none_or(|f| f.lang != LangId::Go)
            {
                continue;
            }
            for i in self.go_implementers(path, &td.name)? {
                if usages
                    .iter()
                    .any(|u| (&u.path, u.line) == (&i.path, i.line))
                {
                    continue;
                }
                let src = self.sources.get(&i.path).map_or("", String::as_str);
                usages.push(MatchedCall {
                    snippet: line_snippet_1based(src, i.line),
                    path: i.path,
                    line: i.line,
                    enclosing: i.name,
                    confidence: if i.sure {
                        Confidence::Exact
                    } else {
                        Confidence::Probable
                    },
                    reason: if i.sure {
                        "implements"
                    } else {
                        "may implement"
                    }
                    .to_string(),
                    sort_rank: 0,
                    arity: None,
                });
            }
        }
        usages.sort_by_cached_key(|u| {
            (
                is_non_prod_path(Path::new(&self.rel_path(&u.path))),
                u.sort_rank,
            )
        });
        Ok(())
    }

    /// Beside a Go interface's method, the methods that implement it.
    fn add_go_implementations(&mut self, defs: &mut Vec<MatchedDef>) -> Result<(), String> {
        for d in defs.clone() {
            let Some(owner) = d.def.owner_type.as_deref() else {
                continue;
            };
            let interface = |f: &FileFacts| {
                f.lang == LangId::Go
                    && (f.types.iter()).any(|t| t.name == owner && t.kind == TypeKind::Interface)
            };
            if !self.files.get(&d.path).is_some_and(interface) {
                continue;
            }
            for (path, sym_idx) in (self.go_implementers(&d.path, owner)?.into_iter())
                .filter(|i| i.sure)
                .flat_map(|i| i.methods)
            {
                let Some(def) = (self.files.get(&path)).and_then(|f| f.symbols.get(sym_idx)) else {
                    continue;
                };
                if def.name == d.def.name
                    && !(defs.iter()).any(|o| o.path == path && o.def.span == def.span)
                {
                    let def = def.clone();
                    defs.push(MatchedDef { path, sym_idx, def });
                }
            }
        }
        Ok(())
    }

    pub(super) fn collect_type_usages(
        &self,
        candidates: &[PathBuf],
        ident: &str,
    ) -> Vec<MatchedCall> {
        let mut usages: Vec<MatchedCall> = Vec::new();
        let mut changes: Vec<MatchedCall> = Vec::new();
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

        let member_of = self.types_with_member(candidates, ident);
        // `enclosing`: a type, or a symbol by its qualified name.
        let maybe_value = |enclosing: &str| {
            let ty = enclosing.split('.').next().unwrap_or(enclosing);
            match member_of.contains(&fold_case(ty)) {
                true => Confidence::Probable,
                false => Confidence::Exact,
            }
        };

        for path in candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            let src = self.sources.get(path).map(String::as_str).unwrap_or("");
            let ci = facts.lang.is_case_insensitive();
            // Go `store.Store`: the type text names that package's type.
            // PHP `use Vendor\Store;`: `Store` is the vendor's.
            let written = |t: &str| match &self.go_pkg {
                Some(g) => g.writes(path, t, ident),
                None => !self.php_elsewhere(facts, t, ident),
            };
            let line_in = |from: usize, to: usize, names: &[&str]| match self.go_pkg {
                None => find_token_line_in_span(src, from, to, names, ci),
                Some(_) => (from.max(1)..=to)
                    .find(|&n| written(src.lines().nth(n - 1).unwrap_or_default())),
            };
            // `progress.Model` is another package's `Model` unless the queried one lives there.
            let mentions = |tr: &TypeRef, names: &[&str]| {
                if self.go_pkg.is_some() {
                    return written(&tr.raw);
                }
                type_ref_mentions(tr, names, ci)
                    && written(&tr.raw)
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

            // `api.Store` is no part of the queried `store.Store`.
            let own = (self.go_pkg.as_ref()).is_none_or(|g| g.declares_in(path));

            // 1. Supertypes (`implements` / `extends`)
            for td in &facts.types {
                if own && eq_name(&td.name, ident, ci) {
                    continue;
                }
                if td
                    .supertypes
                    .iter()
                    .any(|s| written(s) && local_names.iter().any(|n| eq_name(s, n, ci)))
                {
                    let end = td.span.end_line.min(td.span.start_line + 8);
                    let at = line_in(td.span.start_line, end, &local_names);
                    if at.is_none() && self.go_pkg.is_some() {
                        continue;
                    }
                    let line = at.unwrap_or(td.span.start_line);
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
                        let line = line_in(f.span.start_line, f.span.end_line, &local_names)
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
                let enclosing = sym.qualified_name();
                let is_own_method = sym
                    .owner_type
                    .as_deref()
                    .is_some_and(|o| own && eq_name(o, ident, ci));

                if !is_own_method {
                    let in_params = sym.params.iter().any(|p| {
                        p.type_ref
                            .as_ref()
                            .is_some_and(|tr| mentions(tr, &local_names))
                    });
                    let in_ret = sym
                        .return_type
                        .as_ref()
                        .is_some_and(|tr| mentions(tr, &local_names))
                        // An Angular class's own decorator is no use of it.
                        && !(facts.lang.is_ts_js() && sym.decl.has(MOD_SELECTOR));
                    if let Some(reason) = match (in_params, in_ret) {
                        (true, true) => Some("param, return"),
                        (true, false) => Some("param"),
                        (false, true) => Some("return"),
                        (false, false) => None,
                    } {
                        let line = line_in(
                            sym.span.start_line,
                            sym.span.end_line.min(sym.span.start_line + 12),
                            &local_names,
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
                            if written(t)
                                && local_names
                                    .iter()
                                    .any(|n| eq_name(&normalize_type_name(t), n, ci)) =>
                        {
                            Some("new")
                        }
                        _ => None,
                    };
                    if let Some(kind) = match_kind {
                        let line = line_from_byte(src, loc.decl_byte);
                        // `let x =` above `Store {}`.
                        let line = line_in(line, loc.scope_span.end_line, &local_names)
                            .filter(|_| kind == "new")
                            .unwrap_or(line);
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

            // Go's bare `conn` names the type only in the type's package, and where no variable
            // hides it; elsewhere `conn.Close()` is a call on a value.
            let in_go_package =
                facts.lang != LangId::Go || (def_files.iter()).any(|d| d.parent() == path.parent());
            let local = |t: &str, call: &CallSite| {
                (call.enclosing_symbol.and_then(|i| facts.symbols.get(i))).is_some_and(|s| {
                    s.params.iter().any(|p| eq_name(&p.name, t, ci))
                        || find_visible_local(&s.locals, t, call.byte_offset, ci).is_some()
                })
            };
            let hidden = |t: &str, call: &CallSite| {
                facts.lang == LangId::Go
                    && !t.contains('.')
                    && (t == ident && !in_go_package || local(t, call))
            };
            let variable =
                |t: &str, call: &CallSite| def_files.is_empty() && names_variable(facts, call, t);

            // 4b. Static calls & constructor invocations
            for call in &facts.calls {
                // The call's own text starts with the type it constructs or converts to.
                let head = || {
                    let head = src.get(call.byte_offset..).unwrap_or_default();
                    // Go converts to a pointer type as `(*flags.Value)(p)`.
                    let head = head.trim_start_matches(['(', '*']);
                    // PHP `new \Vendor\Store`.
                    let head = head.strip_prefix("new ").unwrap_or(head);
                    let end = head.find(|c: char| !(is_ident_dollar(c) || matches!(c, '.' | '\\')));
                    &head[..end.unwrap_or(head.len())]
                };
                let mut in_args = false;
                let reason = match &call.receiver {
                    Some(ReceiverExpr::Constructed(t))
                        if written(t) && local_names.iter().any(|n| eq_name(&normalize_type_name(t), n, ci)) =>
                    {
                        Some("new")
                    }
                    Some(ReceiverExpr::Ident(t))
                        if written(t) && (variable(t, call) || !hidden(t, call)) && local_names.iter().any(|n| eq_name(&normalize_type_name(t), n, ci)) =>
                    {
                        // `order.total()` of a variable `order`, where no type has the name; VB
                        // `order.Close()` where a parameter `order` hides `Order`.
                        match variable(t, call) {
                            true => Some("variable"),
                            false => (!local(t, call)).then_some("static"),
                        }
                    }
                    _ if local_names.iter().any(|n| eq_name(&call.callee_name, n, ci))
                        && !rules::names_variant(
                            facts,
                            call,
                            self.files.values().flat_map(|f| &f.types),
                        )
                        && !match &call.receiver {
                            // `mem.Conn{}` is written with its package.
                            None => hidden(&call.callee_name, call) && !head().contains('.'),
                            // `p.conn()` calls a member; only a package has a type.
                            Some(ReceiverExpr::Ident(r)) => {
                                facts.lang == LangId::Go
                                    && !facts.imports.iter().any(|i| i.local_name == *r)
                            }
                            Some(_) => facts.lang == LangId::Go,
                        }
                        && written(head()) =>
                    {
                        match facts.lang {
                            LangId::Sql if is_foreign_key(src, call) => Some("references"),
                            LangId::Sql => sql_change(src, call.byte_offset).or(Some("ref")),
                            LangId::Xml => Some("mapper XML"),
                            _ => Some("new"),
                        }
                    }
                    _ if call.args.iter().any(|a| {
                        matches!(a, ArgExpr::Constructed(t) if written(t) && local_names.iter().any(|n| eq_name(&normalize_type_name(t), n, ci)))
                    }) =>
                    {
                        in_args = true;
                        Some("new")
                    }
                    _ => None,
                };
                let Some(kind) = reason else {
                    continue;
                };
                // `shopConf / .port()`: the field search lists the variable where it stands.
                let line = match kind {
                    "variable" => line_from_byte(src, call.byte_offset),
                    // `use(` above `new Store()`; `new Store()` above `.open()`.
                    "new" | "static" => {
                        let (from, to) = match in_args {
                            true => (call.line, src.lines().count()),
                            false => (line_from_byte(src, call.byte_offset), call.line),
                        };
                        line_in(from, to, &local_names).unwrap_or(call.line)
                    }
                    _ => call.line,
                };
                let change = facts.lang == LangId::Sql && is_sql_change(kind);
                if change || seen.insert((path.clone(), line)) {
                    let table = (facts.types.iter())
                        .filter(|_| kind == "references")
                        .find(|t| (t.span.start_byte..t.span.end_byte).contains(&call.byte_offset));
                    let enclosing =
                        table.map_or_else(|| enclosing_label(facts, call), |t| t.name.clone());
                    let confidence = match (kind, &call.enclosing_type) {
                        ("static", Some(t)) => maybe_value(t),
                        ("variable" | "mapper XML", _) => Confidence::Probable,
                        _ => Confidence::Exact,
                    };
                    let rows = if change { &mut changes } else { &mut usages };
                    rows.push(MatchedCall {
                        path: path.clone(),
                        line,
                        enclosing,
                        confidence,
                        reason: kind.to_string(),
                        snippet: self.call_snippet(path, call.byte_offset, call.line),
                        // Every table has one to a central table: after what uses the type.
                        sort_rank: match kind {
                            "references" => 4,
                            _ if change => CHANGE_RANK,
                            _ => 3,
                        },
                        arity: None,
                    });
                }
            }

            // 5. Type names no other step records (Java `instanceof`, class literals, `permits`).
            for u in &facts.type_uses {
                if u.reason == LAZY_IMPORT {
                    let module = join_relative(path, &u.raw);
                    let default = |f: &FileFacts| {
                        (f.generics.ts_exports.iter()).any(|(e, l)| e == "default" && l == ident)
                    };
                    let loaded = u.raw.starts_with('.')
                        && def_files.iter().any(|d| {
                            d.with_extension("") == module
                                && self.files.get(*d).is_some_and(default)
                        });
                    if !loaded {
                        continue;
                    }
                } else if !mentions(&TypeRef::from_raw(&u.raw), &local_names) {
                    continue;
                }
                if seen.insert((path.clone(), u.line)) {
                    usages.push(MatchedCall {
                        path: path.clone(),
                        line: u.line,
                        enclosing: u.enclosing.clone(),
                        confidence: match u.reason {
                            "static" | "nameof" | "is" => maybe_value(&u.enclosing),
                            _ => Confidence::Exact,
                        },
                        reason: u.reason.to_string(),
                        snippet: line_snippet_1based(src, u.line),
                        sort_rank: 3,
                        arity: None,
                    });
                }
            }
        }

        // A use on the same line goes first.
        let strings = self.sql_string_uses(candidates, ident, None);
        usages.extend(
            (strings.into_iter().chain(changes)).filter(|r| seen.insert((r.path.clone(), r.line))),
        );

        self.sort_usages(&mut usages);
        usages
    }

    pub(super) fn sort_usages(&self, usages: &mut [MatchedCall]) {
        usages.sort_by(|a, b| {
            let a_test = is_non_prod_path(Path::new(&self.rel_path(&a.path)));
            let b_test = is_non_prod_path(Path::new(&self.rel_path(&b.path)));
            a_test
                .cmp(&b_test)
                .then_with(|| a.sort_rank.cmp(&b.sort_rank))
                .then_with(|| a.path.cmp(&b.path))
                .then_with(|| a.line.cmp(&b.line))
        });
    }
}

/// Whether `name` is a parameter or local where `call` is, or a field of the file's types.
fn names_variable(facts: &FileFacts, call: &CallSite, name: &str) -> bool {
    let sym = call.enclosing_symbol.and_then(|i| facts.symbols.get(i));
    sym.is_some_and(|s| {
        s.params.iter().any(|p| p.name == name) || s.locals.iter().any(|l| l.name == name)
    }) || (facts.types.iter()).any(|t| t.fields.iter().any(|f| f.name == name))
}
