//! Matching the calls, method references and field accesses of a symbol in candidate files.

use std::borrow::Cow;

use super::rules::ts::Meant;
use super::sql::is_checked_or_renamed;
use super::*;
use crate::ir::MOD_EXPLICIT;
use crate::lang::go::FieldUse;
use crate::lang::php;
use crate::lang::web::is_component;
use crate::search::par_map;

/// What every call of the queried name is judged against.
pub(super) struct CallScope<'a> {
    owner_type: Option<&'a str>,
    arg_types: Option<&'a [String]>,
    pub(super) defs: &'a [MatchedDef],
    exact_types: &'a HashSet<String>,
    hierarchy_types: &'a HashSet<String>,
    twins: Option<&'a Twins>,
    implicit_ok: bool,
    home: Option<PathBuf>,
    elsewhere: HashSet<PathBuf>,
}

/// A call dropped (whether as an unresolved receiver) or kept.
pub(super) enum CallVerdict {
    Drop(bool),
    Keep(MatchedCall),
}

/// The pass that decides a file's calls: one per family, a C header's with C++'s.
fn pass_of(f: &FileFacts) -> LangId {
    match names::code_lang(f.lang) {
        LangId::C => LangId::Cpp,
        LangId::JavaScript => LangId::TypeScript,
        l => l,
    }
}

impl QuerySession {
    /// Calls of `symbol` (or its Java accessors) in `candidates` that bind to `defs`, and how
    /// many same-named calls were dropped as binding elsewhere.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_symbol_calls(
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
    ) -> (Vec<MatchedCall>, usize, Vec<MatchedCall>) {
        let wanted = |name: &str, ci: bool| {
            eq_name(name, symbol, ci) || accessors.iter().any(|a| eq_name(name, a, ci))
        };

        let mut calls: Vec<MatchedCall> = Vec::new();
        let mut filtered_out = 0usize;
        let mut unresolved_out = Vec::new();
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
        let mut ext_types: Vec<&str> = defs
            .iter()
            .filter(|d| {
                self.files.get(&d.path).is_some_and(|f| {
                    f.lang.is_cs_vb()
                        && owner_type
                            .zip(d.def.trait_name.as_deref())
                            .is_some_and(|(o, t)| eq_name(t, o, f.lang.is_case_insensitive()))
                })
            })
            .filter_map(|d| d.def.owner_type.as_deref())
            .collect();
        // Swift `extension View { func f() }` of a library's `View`: what conforms to it there is
        // not known.
        if let Some(owner) = owner_type.filter(|o| self.swift_extends_library(o)) {
            ext_types.push(owner);
        }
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

        let scope = CallScope {
            owner_type,
            arg_types,
            defs,
            exact_types,
            hierarchy_types,
            twins,
            implicit_ok,
            home,
            elsewhere,
        };
        // Files the receiver rules decide alone are not judged here.
        let (ruled, headers) = self.rules_scope(defs);
        for path in candidates {
            let has_match = self.files.get(path).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                !rules::decided(&ruled, headers, f)
                    && f.calls.iter().any(|c| wanted(&c.callee_name, ci))
            });
            if !has_match {
                continue;
            }
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            // Only C#/VB and Swift calls can reach an extension method.
            let ext_types: &[&str] = if facts.lang.is_cs_vb() || facts.lang == LangId::Swift {
                &ext_types
            } else {
                &[]
            };
            for call in &facts.calls {
                if !wanted(&call.callee_name, ci) {
                    continue;
                }
                match self.match_one_call(&scope, path, &facts, call, ext_types) {
                    CallVerdict::Keep(matched) => calls.push(matched),
                    CallVerdict::Drop(unresolved) => {
                        filtered_out += 1;
                        if unresolved {
                            let reason = UNKNOWN_RECEIVER.to_string();
                            let row = self.call_row(&facts, call, Confidence::Unresolved, reason);
                            unresolved_out.push(row);
                        }
                    }
                }
            }
        }
        // (A name without `(` has no arguments to judge a signature by.)
        let scope = CallScope {
            arg_types: None,
            ..scope
        };
        let (dropped, unresolved) =
            self.match_vb_refs(candidates, symbol, &scope, &ext_types, &mut calls);
        unresolved_out.extend(unresolved);
        (calls, filtered_out + dropped, unresolved_out)
    }

    /// Whose call sites the receiver rules decide for a query of `defs`: the loaded rules-only
    /// languages, and whether C headers too. A `.h` is often C++, so a query of C++ definitions
    /// (in a C++ file, or methods) has the rules decide its headers like any C++ file; one of C
    /// functions only stays wholly with the hand-written matcher, C++ call sites included.
    pub(super) fn rules_scope(&self, defs: &[MatchedDef]) -> (Vec<LangId>, bool) {
        let kinds: Vec<(LangId, bool)> = (defs.iter())
            .filter_map(|d| Some((self.files.get(&d.path)?.lang, d.def.owner_type.is_some())))
            .filter(|(l, _)| matches!(l, LangId::C | LangId::Cpp))
            .collect();
        let cpp = (kinds.iter()).any(|&(l, owned)| l == LangId::Cpp || owned);
        let c = !cpp && !kinds.is_empty();
        let mut langs: Vec<LangId> = (self.files.values())
            .map(|f| names::code_lang(f.lang))
            .filter(|&l| l.typed_by_rules() && !(c && l == LangId::Cpp))
            .collect();
        langs.sort_unstable_by_key(|l| *l as u8);
        langs.dedup();
        (langs, cpp)
    }

    /// Whether code in `lang` can call any of `defs`: a TypeScript call is none of a Java
    /// method's, whatever its receiver is. With no definition known, it may.
    fn reachable_from(&self, lang: LangId, defs: &[MatchedDef]) -> bool {
        let to = |d: &MatchedDef| {
            self.files
                .get(&d.path)
                .is_some_and(|f| lang.can_call(names::code_lang(f.lang)))
        };
        defs.is_empty() || defs.iter().any(to)
    }

    /// Lists the calls of `owner.symbol` in the files the receiver rules decide alone
    /// ([`QuerySession::rules_scope`]), whatever the defs' language. Returns how many calls of
    /// the name they left out, and how many of those with a receiver of unknown type.
    pub(super) fn apply_rules(
        &mut self,
        owner: Option<&str>,
        symbol: &str,
        defs: &[MatchedDef],
        calls: &mut Vec<MatchedCall>,
        arg_types: Option<&[String]>,
        meant: Option<&str>,
    ) -> (usize, Vec<MatchedCall>) {
        let (langs, headers) = self.rules_scope(defs);
        // One pass per family: a C header's calls go with C++'s.
        let mut fams: Vec<LangId> = (self.files.values())
            .filter(|f| rules::decided(&langs, headers, f))
            .filter(|f| {
                let refs =
                    (f.method_refs.iter()).filter(|_| matches!(f.lang, LangId::Go | LangId::Rust));
                (f.calls.iter().chain(refs))
                    .any(|c| c.callee_name == symbol || rules::aliased_call(f, c, symbol))
            })
            .map(pass_of)
            .collect();
        fams.sort_unstable_by_key(|l| *l as u8);
        fams.dedup();
        let mut out = (0, Vec::new());
        // A Rust call or operator cannot reach a member declared only in another language, unless
        // a Rust type shares the owner's name (a derived member): the Rust pass is not run, and
        // the calls it would leave out are counted here.
        if let Some(o) = owner
            && fams.contains(&LangId::Rust)
            && !self.reachable_from(LangId::Rust, defs)
            && !(self.files.values())
                .any(|f| f.lang == LangId::Rust && f.types.iter().any(|t| t.name == o))
        {
            fams.retain(|&l| l != LangId::Rust);
            out.0 = self.named_calls(LangId::Rust, (&langs, headers), symbol);
        }
        for lang in fams {
            let scope = (langs.as_slice(), headers);
            let (f, u) = self.rules_only(owner, symbol, defs, lang, scope, calls, arg_types, meant);
            out.0 += f;
            if self.reachable_from(lang, defs) {
                out.1.extend(u);
            }
        }
        // The files left unparsed may hold the calls the rules would list, though no file
        // loaded calls the name (a C++ method declared in a `.h` too).
        let ruled = (defs.iter())
            .any(|d| (self.files.get(&d.path)).is_some_and(|f| rules::decided(&langs, headers, f)));
        if ruled {
            self.rules_cut |= self.rules_unjudged;
        }
        out
    }

    /// The calls of `symbol` written in the files `lang`'s pass decides.
    fn named_calls(
        &self,
        lang: LangId,
        (langs, headers): (&[LangId], bool),
        symbol: &str,
    ) -> usize {
        (self.files.values())
            .filter(|f| rules::decided(langs, headers, f) && pass_of(f) == lang)
            .map(|f| f.calls.iter().filter(|c| c.callee_name == symbol).count())
            .sum()
    }

    /// The rules list the calls of `symbol` in `lang`'s family, in the files of `scope`
    /// ([`QuerySession::rules_scope`]), for the owner or, for a bare name, every call of it.
    /// Returns how many calls of the name they left out, and where those with a receiver of
    /// unknown type are.
    #[allow(clippy::too_many_arguments)]
    fn rules_only(
        &mut self,
        owner: Option<&str>,
        symbol: &str,
        defs: &[MatchedDef],
        lang: LangId,
        (langs, headers): (&[LangId], bool),
        calls: &mut Vec<MatchedCall>,
        arg_types: Option<&[String]>,
        meant: Option<&str>,
    ) -> (usize, Vec<MatchedCall>) {
        self.rules_cut |= self.rules_unjudged;
        // Rust: of several functions of the name, `pub use m::*` in a file that does not write it
        // may decide which one a call means.
        if lang == LangId::Rust && owner.is_none() {
            let free = |f: &FileFacts| {
                (f.lang == LangId::Rust)
                    && (f.symbols.iter()).any(|s| s.name == symbol && s.owner_type.is_none())
            };
            if self.files.values().filter(|f| free(f)).nth(1).is_some()
                && let Ok(scan) = find_candidate_files(
                    &self.root,
                    r"^\s*pub\b.*\buse\b.*\*",
                    &["rs"],
                    MAX_SCAN_FILES,
                )
            {
                self.load_files_parallel(&scan.files);
            }
        }
        // Java `X.X` with no written constructor: the query is answered as the type's.
        if lang == LangId::Java
            && owner == Some(symbol)
            && !(defs.iter()).any(|d| d.def.kind == SymbolKind::Constructor)
        {
            return (0, Vec::new());
        }
        // Java, C#: the owner's name is pinned where its own definitions are; an inherited one's
        // file (a supertype's) may mean another type by that name.
        let nominal = matches!(lang, LangId::Java | LangId::CSharp);
        let own = |d: &&MatchedDef| {
            let extension = d.def.trait_name.is_some() && !d.def.decl.has(MOD_EXPLICIT);
            !nominal
                || owner.is_none()
                || d.def.owner_type.as_deref() == owner
                || lang == LangId::CSharp && extension
        };
        let mut def_files: Vec<(PathBuf, usize)> = (defs.iter().filter(own))
            .map(|d| (d.path.clone(), d.def.span.start_byte))
            .collect();
        // The declarations of the twin the query names.
        let named = meant.map(|m| -> Vec<(PathBuf, usize)> {
            (self.files.iter())
                .flat_map(|(p, f)| f.types.iter().enumerate().map(move |(j, t)| (p, j, t)))
                .filter(|(p, j, t)| {
                    Some(t.name.as_str()) == owner && self.type_home(p, *j).as_deref() == Some(m)
                })
                .map(|(p, _, t)| (p.clone(), t.span.start_byte))
                .collect()
        });
        let named = named.filter(|v| !v.is_empty());
        // An owner (or its twin) that only inherits the member: where the type itself is
        // declared.
        if nominal && owner.is_some() && !(defs.iter()).all(|d| own(&d)) {
            match &named {
                Some(named) => def_files.extend(named.iter().cloned()),
                None => {
                    // Of one package's twins the declaring one is meant: `Finder.Query`.
                    let known: Vec<String> = (def_files.iter())
                        .map(|(p, b)| self.home_at(p, lang, *b))
                        .collect();
                    let at: Vec<(PathBuf, usize)> = (self.files.iter())
                        .flat_map(|(p, f)| f.types.iter().enumerate().map(move |(j, t)| (p, j, t)))
                        .filter(|(_, _, t)| Some(t.name.as_str()) == owner)
                        .filter(|(p, _, t)| {
                            !known.contains(&self.home_at(p, lang, t.span.start_byte))
                        })
                        .map(|(p, _, t)| (p.clone(), t.span.start_byte))
                        .collect();
                    def_files.extend(at);
                }
            }
        }
        let owners: Vec<String> = (defs.iter())
            .filter_map(|d| d.def.owner_type.clone())
            .collect();
        let free = defs.iter().any(|d| {
            d.def.owner_type.is_none()
                && matches!(d.def.kind, SymbolKind::Function | SymbolKind::Test)
        });
        // A free function named with its file (`src/main.rs print_help`, impact's lookups).
        let home = self.prefer_path.clone().filter(|p| {
            owner.is_none() && (defs.iter()).any(|d| d.path == *p && d.def.owner_type.is_none())
        });
        let q = rules::Only {
            ctx: &[],
            def_files: &def_files,
            bare: owner.is_none().then_some((owners.as_slice(), free)),
            home: home.as_deref(),
            langs,
            headers,
            judged: None,
            meant,
            named: named.as_deref(),
            pin: None,
            fits: None,
            owners: &owners,
            signed: arg_types.is_some(),
            any_count: self.overload_misses.is_some(),
            explicit_too: FOR_IMPACT.get(),
            asks: None,
        };
        let (mut found, unresolved) = self.rule_calls(owner, symbol, lang, q);
        // Java: a call on a subtype or supertype of the owner that no listed definition of
        // the name can take, by its arguments, is none of the queried method's (a
        // same-named method of a supertype from elsewhere), as the hand-written matcher has
        // it; a call on the owner itself stays (impact lists the callers a new signature breaks).
        if lang == LangId::Java {
            let impact = self.overload_misses.is_some();
            let mut named: Vec<&MatchedDef> = (defs.iter())
                .filter(|d| d.def.name == symbol && d.def.kind != SymbolKind::Variable)
                .collect();
            // Listed declarations of its relatives take calls that never run the owner's own.
            let own = |d: &MatchedDef| d.def.owner_type.as_deref() == owner;
            if !impact && named.iter().any(|d| own(d)) {
                named.retain(|d| own(d));
            }
            found.retain(|(ci, c)| {
                let call = self.files.get(&c.path).and_then(|f| f.calls.get(*ci));
                let takes = |k: &CallSite, d: &MatchedDef| {
                    let unfit =
                        || (self.files.get(&d.path)).is_some_and(|g| self.java_unfit(k, g, &d.def));
                    arity_fits(&d.def, k.args.len()) && (impact || !unfit())
                };
                let through =
                    c.confidence == Confidence::Hierarchy || c.reason.starts_with("inherited by ");
                named.is_empty()
                    || !through
                    || call.is_none_or(|k| named.iter().any(|d| takes(k, d)))
            });
        }
        // C++ overloads: a query's argument types keep the calls that can take them, as the
        // hand-written matcher judges each (`args.rs`). Rust has none.
        // Java: the same, and of several overloads the call binds to the queried one
        // (`java_binds`): the overload choice is a function over the rules' rows.
        let judged = matches!(lang, LangId::Cpp | LangId::Java | LangId::CSharp);
        if let Some(expected) = arg_types.filter(|_| judged) {
            let variadic =
                (defs.iter()).any(|d| d.def.params.last().is_some_and(|p| p.is_variadic));
            let overloads = match lang {
                LangId::Java | LangId::CSharp => self.cs_overloads(lang, symbol, arg_types, defs),
                _ => Vec::new(),
            };
            // (C# arguments: the run that found the calls typed them, `rule_args`.)
            let asks = (found.iter().filter(|_| lang == LangId::Java))
                .filter_map(|(ci, c)| Some((c, self.files.get(&c.path)?.calls.get(*ci)?)))
                .flat_map(|(c, call)| {
                    (call.args.iter())
                        .filter_map(|a| java_arg_site(call, a))
                        .map(|s| (c.path.clone(), s))
                })
                .collect();
            self.type_by_rules(asks);
            let mut facts: HashMap<PathBuf, FileFacts> = HashMap::new();
            found.retain_mut(|(ci, c)| {
                if !facts.contains_key(&c.path)
                    && let Some(f) = self.files.get(&c.path).cloned()
                {
                    facts.insert(c.path.clone(), f);
                }
                let Some(f) = facts.get(&c.path) else {
                    return false;
                };
                let Some(call) = f.calls.get(*ci) else {
                    return false;
                };
                // C#: `terms` has chosen among extension methods and conversions already.
                let chosen = ["extension", "conversion", "unresolved receiver (ext"];
                if lang == LangId::CSharp && chosen.iter().any(|r| c.reason.starts_with(r)) {
                    return true;
                }
                if lang == LangId::CSharp && !overloads.is_empty() {
                    let untyped = || vec![None; call.args.len()];
                    let types = (self.rule_args.get(&(c.path.clone(), *ci)).cloned())
                        .unwrap_or_else(untyped);
                    match self.cs_binds(f, call, &overloads, types) {
                        Some(false) => return false,
                        None => c.confidence = c.confidence.max(Confidence::Probable),
                        Some(true) => {}
                    }
                    return true;
                }
                let Some(conf) = self.match_call_args(f, call, expected, variadic) else {
                    return false;
                };
                c.confidence = c.confidence.max(conf);
                if overloads.len() >= 2 {
                    match self.java_binds(f, call, &overloads) {
                        Some(false) => return false,
                        None => c.confidence = c.confidence.max(Confidence::Probable),
                        Some(true) => {}
                    }
                }
                true
            });
        }
        if lang == LangId::CSharp {
            self.cs_operator_rows(&mut found);
            if arg_types.is_none() {
                self.cs_drop_misses(defs, &mut found);
            }
        }
        // Counted by call, as the hand-written matcher counts the calls it drops.
        let named = self.named_calls(lang, (langs, headers), symbol);
        let listed = (found.iter())
            .filter(|(ci, c)| self.files.get(&c.path).is_some_and(|f| *ci < f.calls.len()))
            .count();
        calls.extend(found.into_iter().map(|(_, c)| c));
        (named.saturating_sub(listed), unresolved)
    }

    /// C, C++: the function-like macros the loaded files define.
    fn c_macros(&self) -> HashSet<String> {
        (self.files.iter())
            .filter(|(_, f)| matches!(f.lang, LangId::C | LangId::Cpp))
            .filter_map(|(p, _)| self.sources.get(p))
            .flat_map(|s| s.lines())
            .filter_map(|l| {
                let def = l.trim_start().strip_prefix('#')?.trim_start();
                let (name, _) = def.strip_prefix("define")?.trim_start().split_once('(')?;
                (!name.contains(char::is_whitespace)).then(|| name.to_string())
            })
            .collect()
    }

    /// C#: `n1 + n2` has a site per operand: one row per use, the surest.
    fn cs_operator_rows(&self, found: &mut Vec<(usize, MatchedCall)>) {
        let at = |ci: usize, c: &MatchedCall| {
            let call = self.files.get(&c.path)?.calls.get(ci)?;
            crate::lang::csharp::is_operator_name(&call.callee_name)
                .then(|| (c.path.clone(), call.byte_offset))
        };
        let mut best: HashMap<(PathBuf, usize), (Confidence, usize)> = HashMap::new();
        for (ci, c) in found.iter() {
            if let Some(k) = at(*ci, c) {
                let b = best.entry(k).or_insert((c.confidence, *ci));
                *b = (*b).min((c.confidence, *ci));
            }
        }
        found.retain(|(ci, c)| at(*ci, c).is_none_or(|k| best.get(&k).is_some_and(|b| b.1 == *ci)));
    }

    /// C#: takes out the calls of the owner's name that none of its methods takes; `impact` lists
    /// them (a new signature breaks them).
    fn cs_drop_misses(&mut self, defs: &[MatchedDef], found: &mut Vec<(usize, MatchedCall)>) {
        if defs.is_empty() || defs.iter().any(|d| d.def.kind != SymbolKind::Method) {
            return;
        }
        let missed: Vec<bool> = (found.iter())
            .map(|(ci, c)| {
                let types = self.rule_args.get(&(c.path.clone(), *ci));
                let call = self.files.get(&c.path).and_then(|f| f.calls.get(*ci));
                (call.zip(types))
                    .filter(|_| !c.reason.starts_with("conversion"))
                    .is_some_and(|(k, t)| !defs.iter().any(|d| Self::cs_def_accepts(k, &d.def, t)))
            })
            .collect();
        let mut missed = missed.into_iter();
        let mut out = Vec::new();
        found.retain(|(_, c)| {
            let miss = missed.next() == Some(true);
            out.extend(miss.then(|| c.clone()));
            !miss
        });
        if let Some(misses) = &mut self.overload_misses {
            misses.extend(out);
        }
    }

    /// Judges one call of the queried name: dropped, with whether its receiver stayed
    /// unresolved, or kept with whether no queried overload can take it.
    pub(super) fn match_one_call(
        &mut self,
        scope: &CallScope,
        path: &PathBuf,
        facts: &FileFacts,
        call: &CallSite,
        ext_types: &[&str],
    ) -> CallVerdict {
        let &CallScope {
            owner_type,
            arg_types,
            defs,
            exact_types,
            hierarchy_types,
            twins,
            implicit_ok,
            ref home,
            ref elsewhere,
        } = scope;
        let (sites, union) = self.union_sites(facts, call);
        if !sites.is_empty() {
            for site in &sites {
                if let CallVerdict::Keep(mut c) =
                    self.match_one_call(scope, path, facts, site, ext_types)
                {
                    c.confidence = c.confidence.max(Confidence::Probable);
                    c.reason = format!("one of {union}");
                    return CallVerdict::Keep(c);
                }
            }
            return CallVerdict::Drop(false);
        }
        let ci = facts.lang.is_case_insensitive();
        let mut confidence = Confidence::Exact;
        let reason = if let Some((sure, module)) = self.vb_module_member(facts, call, defs) {
            confidence = sure;
            module
        // The contextual type of `.name()` is unknown: keep it only if the owner defines it.
        } else if owner_type.is_some() && matches!(call.receiver, Some(ReceiverExpr::Implicit)) {
            if defs.is_empty() || !self.reachable_from(facts.lang, defs) {
                return CallVerdict::Drop(false);
            }
            if !implicit_ok {
                return CallVerdict::Drop(true);
            }
            confidence = Confidence::Probable;
            "implicit member".to_string()
        } else if !ext_types.is_empty()
            && facts.lang != LangId::Swift
            && let Some(recv) = &call.receiver
            && self.resolve_receiver_type(facts, call, recv, 0).is_none()
        {
            confidence = Confidence::Unresolved;
            "unresolved receiver (extension)".to_string()
        // `new Storage(1)`, C# `: base(1)`: constructions call the queried constructor.
        } else if call.receiver.is_none()
            && owner_type.is_some_and(|o| eq_name(o, &call.callee_name, ci))
            && defs.iter().any(|d| d.def.kind == SymbolKind::Constructor)
        {
            "new".to_string()
        } else if owner_type.is_some() {
            let recv = match &call.receiver {
                Some(recv) => recv,
                // Outside a class only an import or a `new R { .. }` around gives it an owner.
                None if facts.lang == LangId::Scala
                    && self
                        .resolve_receiver_type(facts, call, &ReceiverExpr::This, 0)
                        .is_some() =>
                {
                    &ReceiverExpr::This
                }
                None => return CallVerdict::Drop(false),
            };
            // `carts.Clear()` on a `List<Cart>` is the list's own member, not `Cart.Clear`.
            // Scala: `opt.isEmpty` on an `Option[Cart]` likewise.
            let of_option = facts.lang == LangId::Scala
                && SCALA_OPTION_METHODS.contains(&call.callee_name.as_str());
            if (of_option || COLLECTION_OWN_METHODS.contains(&call.callee_name.as_str()))
                && self
                    .receiver_declared_type(call.scope(facts), recv)
                    .is_some_and(|raw| {
                        (is_plain_collection(&raw)
                            || of_option && TypeRef::from_raw(&raw).base == "Option")
                            // A repo type named like the collection owns its members.
                            && !owner_type
                                .is_some_and(|o| eq_name(o, &TypeRef::from_raw(&raw).base, ci))
                    })
            {
                return CallVerdict::Drop(false);
            }
            let blind_hits = self.blind_hits;
            let Some((resolved_ty, how)) = self.resolve_receiver_type(facts, call, recv, 0) else {
                return CallVerdict::Drop(self.reachable_from(facts.lang, defs));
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
                return CallVerdict::Drop(false);
            }
            // `progress.Model` only matches a `Model` declared in `progress/`, or one
            // there that inherits the member (`page.Page` embedding `resource.Titled`).
            // A twin among the queried owner's supertypes is told apart by the hierarchy
            // walk (`Raw` includes the `Helpers` nested beside it), not by its home.
            let twin_super = set_contains(hierarchy_types, &resolved_base, ci)
                && self.twin_homes(&resolved_base, Some(facts)).is_some();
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
                                    || (defs.iter()).any(|d| d.path.parent() == f.path.parent());
                                set_contains(hierarchy_types, last, ci)
                                    || own && set_contains(exact_types, last, ci)
                            })
                    })
                })
            {
                return CallVerdict::Drop(false);
            }
            // That walk may have told which twin is related.
            if twin_super
                && let (Some(p), Some(kin)) = (pin.filter(|p| !is_marker(p)), &self.related)
                && !kin.may_be(&resolved_base, p)
            {
                return CallVerdict::Drop(false);
            }
            if self.hidden_nested_owner(facts, defs, &resolved_base) {
                return CallVerdict::Drop(false);
            }
            // Another package's same-named type is not the queried one; an undecided
            // one may be either.
            if let Some(tw) = twins.filter(|tw| eq_name(&tw.owner, &resolved_base, ci)) {
                // A type that reached the call unpinned is named by the calling file.
                let meant = match pin {
                    Some(UNDECIDED) => None,
                    Some(p) => Some(p.to_string()),
                    None => self.decide_home(
                        facts,
                        None,
                        &tw.owner,
                        &tw.owner,
                        &tw.all,
                        Some(call.byte_offset),
                    ),
                };
                match meant {
                    Some(p) if p != tw.meant => {
                        return CallVerdict::Drop(false);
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
                match self.names_repo_type(facts, &resolved_base) {
                    Some(false) => {
                        return CallVerdict::Drop(false);
                    }
                    None => confidence = Confidence::Probable,
                    Some(true) => {}
                }
            }
            if set_contains(exact_types, &resolved_base, ci) {
                let shown = if pin.is_some_and(|p| !is_marker(p)) {
                    shown(&resolved_ty)
                } else {
                    &resolved_base
                };
                format!("{shown} ({how})")
            } else if set_contains(hierarchy_types, &resolved_base, ci) {
                // `super.m()` in the queried type calls its base's `m`, not its own.
                if how == "super"
                    && owner_type.is_some_and(|o| self.is_subtype_of(o, &resolved_base))
                {
                    return CallVerdict::Drop(false);
                }
                // A receiver typed as an external base (`TextWriter`) can dispatch to any
                // override; attributing it to this derived override is speculative and
                // shows up as hierarchy FP noise. Keep only repo-known hierarchy receivers.
                let repo_type = self
                    .files
                    .values()
                    .any(|f| f.types.iter().any(|t| eq_name(&t.name, &resolved_base, ci)));
                if !repo_type {
                    return CallVerdict::Drop(false);
                }
                // `Request.forwarded_priority` calls a class method; a module included
                // in `Request` adds only instance methods, one it extends class methods.
                let module_owner =
                    || {
                        self.files.values().flat_map(|f| &f.types).any(|t| {
                            owner_type == Some(t.name.as_str()) && t.kind == TypeKind::Trait
                        }) && !owner_type.is_some_and(|o| self.ruby_extended(&resolved_base, o))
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
                    return CallVerdict::Drop(false);
                }
                confidence = Confidence::Hierarchy;
                format!("{resolved_base} via hierarchy ({how})")
            } else {
                // `this object o` / `this T x` extend every type that has no own method
                // of the name (instance methods win).
                let on = ext_types.iter().any(|e| eq_name(e, &resolved_base, ci))
                    || (ext_types.iter().any(|e| extends_any(e))
                        && !self.declares_method(facts, &resolved_base, &call.callee_name));
                // An external receiver (`List`, `Type`) may implement the extended type; a
                // repo type must name it as a direct supertype.
                // shortcut: indirect subtypes and generic `this T` on repo types are missed;
                // walk the hierarchy of the extended type if recall matters.
                let maybe = !on
                    && !ext_types.is_empty()
                    && if facts.lang == LangId::Swift {
                        self.swift_may_conform(facts, &resolved_base, &call.callee_name, ext_types)
                    } else {
                        (self.files.values().flat_map(|f| &f.types))
                            .find(|t| eq_name(&t.name, &resolved_base, ci))
                            .is_none_or(|t| {
                                t.supertypes.iter().any(|s| {
                                    let s = normalize_type_name(s);
                                    ext_types.iter().any(|e| eq_name(e, &s, ci))
                                })
                            })
                    };
                if !on && !maybe {
                    // `T` of `Box[T <: Hook]` stands for a type the call does not say.
                    let unsaid = self.is_unsaid(facts, &resolved_base);
                    return CallVerdict::Drop(unsaid && self.reachable_from(facts.lang, defs));
                }
                if on {
                    format!("extension on {resolved_base} ({how})")
                } else {
                    confidence = Confidence::Probable;
                    format!("extension? {resolved_base} ({how})")
                }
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
                    return CallVerdict::Drop(false);
                }
                Some(recv) => {
                    if let Some((ty, how)) = self.resolve_receiver_type(facts, call, recv, 0) {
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
                            && !self
                                .files
                                .values()
                                .any(|f| f.types.iter().any(|t| eq_name(&t.name, &base, ci)))
                        {
                            return CallVerdict::Drop(false);
                        }
                        // A free function is reached through a module or type name; on a value the
                        // name is that type's method.
                        // Kotlin's `fun String.save()` is a free function with a receiver.
                        // A listed method of the receiver's own type is called for sure, and a
                        // bare `save(1)` inside a class that has none is the free function,
                        // read as `this.save(1)` where `this` is implicit.
                        let own = defs.iter().any(|d| {
                            (d.def.owner_type.as_deref()).is_some_and(|o| eq_name(o, &base, ci))
                        });
                        let implicit = matches!(recv, ReceiverExpr::This)
                            && super::callees::implicit_this(facts.lang);
                        if how != "static"
                            && facts.lang != LangId::Kotlin
                            && !own
                            && !implicit
                            && defs.iter().any(|d| {
                                d.def.owner_type.is_none()
                                    && matches!(d.def.kind, SymbolKind::Function | SymbolKind::Test)
                            })
                        {
                            confidence = Confidence::Probable;
                        }
                        // Kotlin: the receiver of the lambda around may have the member.
                        if facts.lang == LangId::Kotlin && pin_of(&ty) == Some(UNDECIDED) {
                            confidence = Confidence::Probable;
                            format!("{base} ({how})")
                        } else {
                            format!("{ty} ({how})")
                        }
                    } else {
                        confidence = Confidence::Unresolved;
                        "unresolved receiver".to_string()
                    }
                }
                // `new Site()`: a construction of a same-named type.
                None if self.sources.get(path).is_some_and(|src| {
                    let at = src.get(call.byte_offset..).unwrap_or("");
                    at.strip_prefix("new")
                        .is_some_and(|r| r.starts_with(char::is_whitespace))
                }) =>
                {
                    "new".to_string()
                }
                None if elsewhere.contains(path) => {
                    return CallVerdict::Drop(false);
                }
                // `(*self).find(x)`: a method call whose receiver the extractor did not parse.
                None if self.sources.get(path).is_some_and(|src| {
                    let at = src.get(call.byte_offset..).unwrap_or("");
                    // Followed by `(`: Angular's `[class.active]` is a binding, not a call.
                    at.find(call.callee_name.as_str()).is_some_and(|i| {
                        at.get(..i).is_some_and(|b| b.trim_end().ends_with('.'))
                            && at
                                .get(i + call.callee_name.len()..)
                                .is_some_and(|r| r.starts_with('('))
                    })
                }) =>
                {
                    confidence = Confidence::Unresolved;
                    "unresolved receiver".to_string()
                }
                None => "direct call".to_string(),
            }
        };
        if let Some(expected_args) = arg_types {
            let variadic = defs
                .iter()
                .any(|d| d.def.params.last().is_some_and(|p| p.is_variadic));
            match self.match_call_args(facts, call, expected_args, variadic) {
                Some(arg_conf) => {
                    if arg_conf > confidence {
                        confidence = arg_conf;
                    }
                }
                None => {
                    return CallVerdict::Drop(false);
                }
            }
        }

        match self.ruby_judge(facts, call, (owner_type, defs), (confidence, reason)) {
            Some((confidence, reason)) => {
                CallVerdict::Keep(self.call_row(facts, call, confidence, reason))
            }
            None => CallVerdict::Drop(false),
        }
    }

    /// Whether the loaded Swift files only extend `ty`, a library's type.
    fn swift_extends_library(&self, ty: &str) -> bool {
        let defs = self.named_type_defs(ty);
        !defs.is_empty() && defs.iter().all(|(_, t)| t.is_extension)
    }

    /// Whether a Swift `ty` may have `method` from an extension of a library's protocol or class:
    /// no type of the repo it is or inherits from declares one, and a library's is among them.
    fn swift_may_conform(
        &mut self,
        facts: &FileFacts,
        ty: &str,
        method: &str,
        ext: &[&str],
    ) -> bool {
        let (mut left, mut seen, mut library) = (vec![ty.to_string()], HashSet::new(), false);
        while let Some(t) = left.pop() {
            if !seen.insert(t.clone()) {
                continue;
            }
            // The hierarchy of the query covers only the types of the files loaded with it.
            if ext.contains(&t.as_str()) {
                return true;
            }
            self.in_repo(facts, &t);
            if self.declares_method(facts, &t, method) {
                return false;
            }
            let defs = self.named_type_defs(&t);
            library |= defs.iter().all(|(_, d)| d.is_extension);
            left.extend(defs.iter().flat_map(|(_, d)| d.supertypes.iter().cloned()));
        }
        library
    }

    /// C# and Java: what a signature query (`Ov.F(A)`) competes among: every same-named method
    /// (and, for Java, constructor) of the queried symbols' type, in its files (also another
    /// `partial` part), for Java the non-private methods of ancestors it does not override, and
    /// C# extension methods of their static class.
    // shortcut: a type's parts and ancestors count only when their files are loaded; C#
    // inherited overloads are not rivals (§12.6.4.2 removes base methods when a derived one applies).
    fn cs_overloads(
        &self,
        lang: LangId,
        symbol: &str,
        arg_types: Option<&[String]>,
        defs: &[MatchedDef],
    ) -> Vec<CsOverload> {
        let admissible = |k: SymbolKind| {
            k == SymbolKind::Method || (lang == LangId::Java && k == SymbolKind::Constructor)
        };
        let same_kind = defs.iter().all(|d| {
            self.files.get(&d.path).is_some_and(|f| f.lang == lang) && admissible(d.def.kind)
        });
        if arg_types.is_none() || defs.is_empty() || !same_kind {
            return Vec::new();
        }
        let members = || {
            self.named_members(symbol)
                .filter(|(f, s)| f.lang == lang && admissible(s.kind) && s.name == symbol)
        };
        let make = |f: &FileFacts, s: &SymbolDef| CsOverload {
            def: args::cs_unaliased(f, s).into_owned(),
            queried: defs
                .iter()
                .any(|d| d.path == f.path && d.def.span == s.span),
            private: lang == LangId::CSharp && cs_private(f, s),
        };
        // Same type: one file and one declaring type; C# `partial` parts: equal homes.
        let same_type = |d: &MatchedDef, f: &FileFacts, s: &SymbolDef| {
            let Some(o) = cs_declaring(s) else {
                return d.path == f.path;
            };
            (d.path == f.path
                && self.owner_type(&d.path, o, Some(&d.def.span))
                    == self.owner_type(&f.path, o, Some(&s.span)))
                || self
                    .owner_home(&d.path, o, Some(&d.def.span))
                    .is_some_and(|h| Some(h) == self.owner_home(&f.path, o, Some(&s.span)))
        };
        let mut own: Vec<(&FileFacts, &SymbolDef)> = members()
            .filter(|(f, s)| {
                defs.iter().any(|d| {
                    d.def.kind == s.kind
                        && cs_declaring(&d.def) == cs_declaring(s)
                        && same_type(d, f, s)
                })
            })
            .collect();
        let mut inherited = Vec::new();
        let owner = cs_declaring(&defs[0].def);
        if lang == LangId::Java
            && let Some(o) = owner
            && defs.iter().all(|d| cs_declaring(&d.def) == Some(o))
        {
            inherited = members()
                .filter(|(_, s)| {
                    s.kind == SymbolKind::Method
                        && !s.decl.has(crate::ir::MOD_PRIVATE)
                        && cs_declaring(s).is_some_and(|a| a != o && self.is_subtype_of(o, a))
                        // An override or hiding method is the candidate, not the base one.
                        && !own.iter().any(|(_, w)| w.decl.written_params == s.decl.written_params)
                })
                .collect();
        }
        own.extend(inherited);
        own.into_iter().map(|(f, s)| make(f, s)).collect()
    }

    /// Methods used as values (`r.Get(path, h.List)`, `this::save`): listed only where the
    /// receiver resolves to a type that defines the method (or, without a receiver, where a
    /// free function of that name exists), so `foo(x.length)` never shows up as `length`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_method_refs(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
        owner_type: Option<&str>,
        arg_types: Option<&[String]>,
        defs: &[MatchedDef],
        exact_types: &HashSet<String>,
        hierarchy_types: &HashSet<String>,
        calls: &mut Vec<MatchedCall>,
    ) {
        let overloads = self.cs_overloads(LangId::CSharp, symbol, arg_types, defs);
        let is_fn = |d: &&MatchedDef| d.def.kind != SymbolKind::Variable;
        // Pascal reads fields/properties exactly like it calls parameterless routines.
        let pascal_member = self.files.values().any(|f| {
            f.lang == LangId::Pascal
                && f.types
                    .iter()
                    .any(|t| t.fields.iter().any(|m| eq_name(&m.name, symbol, true)))
        });
        let asks = (candidates.iter())
            .filter_map(|p| Some((p, self.files.get(p).filter(|f| f.lang.typed_by_rules())?)))
            .flat_map(|(p, f)| {
                (f.method_refs.iter())
                    .filter(|r| r.callee_name == symbol)
                    .map(|r| (p.clone(), r.clone()))
            })
            .collect();
        self.type_by_rules(asks);
        // TypeScript and JavaScript: what a bare name used as a value is, the rules tell.
        let names: Vec<rules::Ask> = (candidates.iter())
            .filter_map(|p| self.files.get(p).filter(|f| f.lang.is_ts_js()))
            .filter(|_| owner_type.is_none())
            .flat_map(|f| f.method_refs.iter().map(|r| (f.path.clone(), r)))
            .filter(|(_, r)| r.receiver.is_none() && r.callee_name == symbol)
            .map(|(p, r)| {
                let receiver = Some(ReceiverExpr::Ident(symbol.to_string()));
                (
                    p,
                    CallSite {
                        receiver,
                        ..r.clone()
                    },
                )
            })
            .collect();
        let meant: HashMap<(PathBuf, usize), Option<Confidence>> = (names.iter())
            .zip(self.ts_meanings(&names))
            .map(|((p, r), m)| {
                let conf = match m {
                    Some(Meant::Decl(v)) => (defs.iter().filter(is_fn))
                        .any(|d| {
                            (v.iter()).any(|(p, at)| *p == d.path && *at == d.def.span.start_byte)
                        })
                        .then_some(Confidence::Exact),
                    Some(Meant::Other | Meant::Local) | None => None,
                    Some(Meant::Unknown | Meant::Unbound) => Some(Confidence::Probable),
                };
                ((p.clone(), r.byte_offset), conf)
            })
            .collect();
        let mut c_macros: Option<HashSet<String>> = None;
        let c_tag = (self.files.values())
            .filter(|f| matches!(f.lang, LangId::C | LangId::Cpp))
            .any(|f| f.types.iter().any(|t| t.name == *symbol));
        for path in candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            // The rules judge Go's method values with its calls.
            // Rust's method refs are implied calls (`for`), judged by the rules too. VB's are
            // calls without `()`, matched with its calls.
            if matches!(facts.lang, LangId::Rust | LangId::Go | LangId::VisualBasic) {
                continue;
            }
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
                // C, C++: a bare name is this file's variable or the class's field before it is
                // a function of another file.
                let c_name = matches!(facts.lang, LangId::C | LangId::Cpp) && r.receiver.is_none();
                // So is an enumerator at file scope; an `enum class` keeps its own to itself.
                let enumerator = |f: &FileFacts, t: &TypeDef| {
                    let (at, end) = (t.span.start_byte, t.span.end_byte);
                    let within = |s: &Span| s.start_byte < at && end <= s.end_byte;
                    t.kind == TypeKind::Enum
                        && t.fields.iter().any(|e| e.name == *symbol)
                        && !f.symbols.iter().any(|s| within(&s.span))
                        && !f.types.iter().any(|o| within(&o.span))
                        && !(self.sources.get(&f.path).and_then(|s| s.get(at..end))).is_some_and(
                            |s| {
                                let word = s.split_whitespace().nth(1);
                                matches!(word, Some("class" | "struct"))
                            },
                        )
                };
                let variable = |f: &FileFacts| {
                    (f.symbols.iter()).any(|s| s.kind == SymbolKind::Variable && s.name == *symbol)
                        || f.types.iter().any(|t| enumerator(f, t))
                };
                // Its class's own method (a static one), nearer than a free function.
                let own_method = (r.enclosing_type.as_deref()).filter(|t| {
                    c_name
                        && self.files.values().any(|f| {
                            (f.symbols.iter())
                                .any(|s| s.name == *symbol && s.owner_type.as_deref() == Some(*t))
                        })
                });
                // A header's variable may be the one meant when this file has no such function.
                let maybe_variable = c_name
                    && !(facts.symbols.iter())
                        .any(|s| s.name == *symbol && s.kind == SymbolKind::Function)
                    && (self.files.iter()).any(|(p, f)| {
                        p.extension()
                            .is_some_and(|x| x.to_string_lossy().starts_with('h'))
                            && variable(f)
                    });
                let nearer = c_name
                    && (variable(&facts)
                        || (r.enclosing_type.as_deref())
                            .is_some_and(|t| self.resolve_field_type(t, symbol, path).is_some()));
                // `f(newElement)` where `newElement` is a local or parameter, not the function.
                let src = self.sources.get(path).map_or("", String::as_str);
                let nameof_operand = facts.lang == LangId::CSharp
                    && src
                        .get(..r.byte_offset)
                        .is_some_and(|b| b.trim_end().ends_with("nameof("));
                let shadowed = nearer
                    || r.enclosing_symbol
                        .and_then(|i| facts.symbols.get(i))
                        .is_some_and(|sym| {
                            find_visible_local(&sym.locals, symbol, r.byte_offset, ci).is_some()
                            || destructures(src, sym.span.start_byte, r.byte_offset, symbol)
                            // Destructured `({ newElement, scene }) =>` params too.
                            || sym.params.iter().any(|p| {
                                p.name
                                    .split(|c: char| !is_ident_dollar(c))
                                    .any(|t| eq_name(t, symbol, ci))
                            })
                        });
                // `RB_HEAD(tree, item)`: a macro may take a type's or a field's name.
                let in_macro = c_name
                    && called_around(src, r.byte_offset).is_some_and(|callee| {
                        !callee.contains(|c: char| c.is_ascii_lowercase())
                            || (c_macros.get_or_insert_with(|| self.c_macros())).contains(callee)
                    });
                let matched = match &r.receiver {
                    None if facts.lang.is_ts_js() => (meant.get(&(path.clone(), r.byte_offset)))
                        .copied()
                        .flatten()
                        .filter(|_| {
                            defs.iter()
                                .filter(is_fn)
                                .any(|d| d.def.owner_type.is_none())
                        })
                        .map(|conf| (conf, "function ref".to_string())),
                    None if let Some(t) = own_method => (!shadowed
                        && (owner_type.is_none() || set_contains(exact_types, t, ci)))
                    .then(|| (Confidence::Exact, format!("method ref: {t} (this/self)"))),
                    None => (owner_type.is_none()
                        && !shadowed
                        && !(in_macro && r.enclosing_symbol.is_none() && c_tag)
                        && defs
                            .iter()
                            .filter(is_fn)
                            .any(|d| d.def.owner_type.is_none()))
                    .then(|| match maybe_variable || in_macro {
                        true => (Confidence::Probable, "function ref".to_string()),
                        false => (Confidence::Exact, "function ref".to_string()),
                    }),
                    Some(recv) => {
                        self.resolve_receiver_type(&facts, r, recv, 0)
                            // A library's same-named type: none of the repo's methods.
                            .filter(|(ty, _)| match pin_of(ty) {
                                None => {
                                    let base = normalize_type_name(ty);
                                    self.names_repo_type(&facts, &base) != Some(false)
                                }
                                pin => pin != Some(LIBRARY),
                            })
                            .map(|(ty, how)| match self.inherited_from(&ty, symbol) {
                                Some(up) => (up, format!("{how}, inherited by {}", shown(&ty))),
                                None => (ty, how),
                            })
                            .and_then(|(ty, how)| {
                                let base = normalize_type_name(&ty);
                                let home = pin_of(&ty).filter(|p| !is_marker(p));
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
                                        .any(|d| {
                                            d.def.owner_type.is_none() && in_module(&d.path, &m)
                                        })
                                        .then(|| {
                                            (Confidence::Exact, format!("function ref: {base}"))
                                        })
                                } else if !defs.iter().filter(is_fn).any(defined_in) {
                                    None
                                } else if pin_of(&ty) == Some(UNDECIDED) {
                                    Some((
                                        Confidence::Probable,
                                        format!("method ref: {base} ({how})"),
                                    ))
                                } else if owner_type.is_none()
                                    || set_contains(exact_types, &base, ci)
                                {
                                    Some((
                                        Confidence::Exact,
                                        format!("method ref: {} ({how})", shown(&ty)),
                                    ))
                                } else if set_contains(hierarchy_types, &base, ci) {
                                    Some((
                                        Confidence::Hierarchy,
                                        format!("method ref: {} via hierarchy ({how})", shown(&ty)),
                                    ))
                                } else {
                                    None
                                }
                            })
                    }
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
                                || self.resolve_receiver_type(&facts, r, recv, 0)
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
                // C# §10.8: a group converted to a delegate type is the overload that type's
                // parameters pick, so a signature query lists it for that overload alone. Where
                // the site does not write the type (an argument, `+=`), or an extension method
                // competes (its receiver fills a parameter), the group may be any of the
                // overloads: probable.
                let matched = match matched {
                    Some((conf, reason))
                        if facts.lang == LangId::CSharp && overloads.iter().any(|o| !o.queried) =>
                    {
                        let params = match r.args.as_slice() {
                            [ArgExpr::Constructed(t)]
                                if overloads.iter().all(|o| o.def.trait_name.is_none()) =>
                            {
                                cs_group_params(&facts, t)
                            }
                            _ => None,
                        };
                        let verdict = params.and_then(|ps| {
                            let types = ps.iter().cloned().map(Some).collect();
                            let call = CallSite {
                                args: ps.into_iter().map(ArgExpr::Constructed).collect(),
                                ..r.clone()
                            };
                            self.cs_binds(&facts, &call, &overloads, types)
                        });
                        match verdict {
                            Some(true) => Some((conf, reason)),
                            Some(false) => None,
                            None => Some((conf.max(Confidence::Probable), reason)),
                        }
                    }
                    m => m,
                };
                // C# `nameof(C.M)` names its operand and runs nothing: still listed, as the weakest
                // use, so a rename of `M` sees it.
                let matched = matched.map(|m| {
                    if nameof_operand {
                        (Confidence::Unresolved, "nameof operand".to_string())
                    } else {
                        m
                    }
                });
                let Some((confidence, reason)) = matched else {
                    continue;
                };
                let enclosing = enclosing_label(&facts, r);
                calls.push(self.match_at(path, r, enclosing, confidence, reason));
            }
        }
    }

    /// Loads the files named as type `base` when no loaded one declares it.
    fn load_type(&mut self, base: &str) {
        if self.named_type_defs(base).is_empty() {
            let files = self.files_named(base);
            self.load_files_parallel(&files);
        }
    }

    /// The nearest type above `ty` that declares `symbol`, pinned, a class before an interface
    /// (JLS 8.4.8); `None` when `ty` does itself, or nothing above it.
    fn inherited_from(&mut self, ty: &str, symbol: &str) -> Option<String> {
        let mut seen: HashSet<String> = HashSet::new();
        let mut todo = std::collections::VecDeque::from([ty.to_string()]);
        while let Some(ty) = todo.pop_front() {
            if pin_of(&ty) == Some(LIBRARY) || !seen.insert(ty.clone()) {
                continue;
            }
            let base = normalize_type_name(&ty);
            let home = pin_of(&ty).filter(|p| !is_marker(p));
            let declares = self.named_members(symbol).any(|(f, s)| {
                let ci = f.lang.is_case_insensitive();
                eq_name(&s.name, symbol, ci)
                    && (s.owner_type.as_deref()).is_some_and(|o| eq_name(o, &base, ci))
                    && home.is_none_or(|p| self.in_home(&f.path, &base, Some(&s.span), p))
            });
            if declares {
                return (seen.len() > 1).then_some(ty);
            }
            // Each twin has its own supertypes.
            if pin_of(&ty) == Some(UNDECIDED) {
                continue;
            }
            self.load_type(&base);
            let mut above: Vec<String> = Vec::new();
            for (f, t) in self.named_type_defs(&base) {
                let ours = |p| self.in_home(&f.path, &base, Some(&t.span), p);
                if !home.is_none_or(ours) {
                    continue;
                }
                let src = self.sources.get(&f.path).map_or("", String::as_str);
                let text = rules::type_source(src, t);
                above.extend(t.supertypes.iter().map(|sup| {
                    let raw = rules::written_super(text, &t.name, sup).unwrap_or(sup);
                    let name = resolve_import_alias(f, sup);
                    self.pin(f, raw, name, Some(t.span.start_byte))
                }));
            }
            for sup in above.into_iter().rev() {
                let base = normalize_type_name(&sup);
                self.load_type(&base);
                let mut defs = self.named_type_defs(&base).into_iter();
                match defs.any(|(_, t)| t.kind == TypeKind::Interface) {
                    true => todo.push_back(sup),
                    false => todo.push_front(sup),
                }
            }
        }
        None
    }

    /// Reads and writes of a field query's member (`s.name`, `this.name`, `a.b.name`,
    /// `$this->name`): found in the source text, then kept only when the receiver resolves to an
    /// owner of one of `fields`. Returns the accesses, one per line, on a receiver of unknown type.
    pub(super) fn match_field_accesses(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
        fields: &[MatchedDef],
        exact_types: &HashSet<String>,
        hierarchy_types: &HashSet<String>,
        calls: &mut Vec<MatchedCall>,
    ) -> Vec<MatchedCall> {
        let mut unknown: Vec<MatchedCall> = Vec::new();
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
        // `src/Profile.vue username`: that component's own variable is no member of any value,
        // whatever props of the name others declare.
        let own_variable = self.prefer_path.as_ref().is_some_and(|h| {
            is_component(h)
                && fields
                    .iter()
                    .any(|d| d.path == *h && d.def.owner_type.is_none())
        });
        let (files, sources) = (&self.files, &self.sources);
        let listed: HashSet<(&Path, usize)> =
            (calls.iter()).map(|c| (c.path.as_path(), c.line)).collect();
        let in_file = |path: &PathBuf| {
            let (facts, src) = (files.get(path)?, sources.get(path)?);
            let mut sites = Vec::new();
            let mut implicit_sites = Vec::new();
            // Python `C(name=1)`: the field a dataclass's constructor keyword sets.
            let mut keywords = HashSet::new();
            let tree = OnceCell::new();
            let tree = || {
                let parse = || crate::lang::parse_tree(path, src);
                tree.get_or_init(parse).as_ref()
            };
            // Written `x.name`: listed though the type of `x` stays unknown.
            let mut dotted = HashSet::new();
            // (A module-level name has no owner: no value holds it.)
            let listable = fields.is_empty()
                || !own_variable
                    && fields.iter().any(|d| {
                        d.def.owner_type.is_some()
                            && (files.get(&d.path)).is_some_and(|f| facts.lang.can_call(f.lang))
                    });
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
            // VB `m.title` reads `Title`; lower case keeps every offset.
            let folded = (facts.lang == LangId::VisualBasic)
                .then(|| (src.to_ascii_lowercase(), symbol.to_ascii_lowercase()));
            // The uses of the name the VB extractor read, by offset.
            let vb_refs: HashMap<usize, &CallSite> = (facts.method_refs.iter())
                .filter(|r| {
                    facts.lang == LangId::VisualBasic && eq_name(&r.callee_name, symbol, true)
                })
                .map(|r| (r.byte_offset, r))
                .collect();
            let (text, word) =
                (folded.as_ref()).map_or((src.as_str(), symbol), |(t, w)| (t.as_str(), w.as_str()));
            for (at, _) in text.match_indices(word) {
                let (before, after) = (&src[..at], &src[at + symbol.len()..]);
                if after.starts_with(is_ident_dollar) || after.trim_start().starts_with('(') {
                    continue;
                }
                let head = before
                    .strip_suffix("?.")
                    .or_else(|| before.strip_suffix('.'))
                    .or_else(|| before.strip_suffix("->"))
                    .or_else(|| php::scope_head(before, facts.lang));
                // Not the range `0..len` or the spread `...rest`.
                if listable && head.is_some_and(|h| !h.ends_with('.')) {
                    dotted.insert(at);
                }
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
                                    .all(|c| is_ident_dollar(c) || c == ',' || c.is_whitespace())
                            });
                        (label && !before.ends_with(is_ident_dollar))
                            .then(|| fields.first().and_then(|d| d.def.owner_type.clone()))
                            .flatten()
                    })
                    .flatten();
                let receiver = match head {
                    _ if let Some(owner) = case_owner => Some(ReceiverExpr::Ident(owner)),
                    // Rust `Config { limit, .. }`, a literal or a pattern.
                    _ if let Some((_, ty)) =
                        (facts.generics.rust_struct_fields.iter()).find(|(b, _)| *b == at) =>
                    {
                        Some(ReceiverExpr::Constructed(ty.clone()))
                    }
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
                        // C#, VB: `a?.Invoice?.MAX` is a chain; `ok?Invoice.MAX:0` begins after `?`.
                        let chained = facts.lang.is_cs_vb();
                        let from = head
                            .rfind(|c: char| {
                                !(is_ident_dollar(c) || c == '.' || (c == '?' && chained))
                            })
                            .map_or(0, |i| i + 1);
                        let text = head[from..].replace("?.", ".");
                        let owner = text.rsplit('?').next().unwrap_or(&text);
                        let owner = owner.trim_start_matches('.').to_string();
                        Some(ReceiverExpr::Ident(owner))
                    }
                    // VB `With m : .Title = 1`: the extractor knows what the `.` stands on.
                    Some(head)
                        if facts.lang == LangId::VisualBasic
                            && !head.ends_with(|c: char| is_ident_dollar(c) || c == ')') =>
                    {
                        vb_refs.get(&at).and_then(|r| r.receiver.clone())
                    }
                    // PHP `\Vendor\Suit::X`: the namespace tells the class.
                    Some(head) if facts.lang == LangId::Php && php::scope_path(head).is_some() => {
                        php::scope_path(head).map(|p| ReceiverExpr::Ident(p.to_string()))
                    }
                    Some(head) => match text_receiver(head) {
                        None if !dotted.contains(&at) => continue,
                        r => r,
                    },
                    None if facts.lang == LangId::Python => {
                        let set = after.trim_start().strip_prefix('=');
                        let owner = (set.filter(|a| !a.starts_with('=')))
                            .filter(|_| !fields.is_empty() && !before.ends_with(is_ident_dollar))
                            .and_then(|_| tree())
                            .and_then(|t| {
                                let end = at + symbol.len();
                                python::keyword_owner(t.root_node(), src.as_bytes(), at, end)
                            });
                        if owner.is_none() {
                            continue;
                        }
                        keywords.insert(at);
                        owner
                    }
                    // `new TodoItem { Title = x }` / `new TodoItem(1) { Title = x }`.
                    None if let Some(ty) = initializer_type(before, after) => {
                        Some(ReceiverExpr::Constructed(ty))
                    }
                    // Go `T{F: v}`: the tree tells the literal's type below.
                    None if facts.lang == LangId::Go
                        && !before.ends_with(is_ident_dollar)
                        && after.trim_start().starts_with(':') =>
                    {
                        Some(ReceiverExpr::Unknown)
                    }
                    None => {
                        let line_start = before.rfind('\n').map_or(0, |i| i + 1);
                        let line_head = &before[line_start..];
                        let next = after.split('\n').next().unwrap_or("").trim_start();
                        let next_word: String =
                            next.chars().take_while(|&c| is_ident_dollar(c)).collect();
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
                            || before.ends_with(is_ident_dollar)
                            || line_head.contains("//")
                            || line_head.trim_start().starts_with('*')
                        {
                            continue;
                        }
                        // VB `Title` may be a local's or a parameter's declaration or a named
                        // argument: only what the extractor read as a use counts.
                        if facts.lang == LangId::VisualBasic && !vb_refs.contains_key(&at) {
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
                            .filter(|_| facts.lang != LangId::Scala)
                            .find(|i| i.local_name == symbol)
                            .and_then(|i| i.module_path.rsplit('.').nth(1))
                        {
                            Some(ReceiverExpr::Ident(owner.to_string()))
                        } else {
                            implicit_sites.push(at);
                            Some(ReceiverExpr::This)
                        }
                    }
                };
                let line = line_of(src, at);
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
                sites.push(CallSite {
                    callee_name: symbol.to_string(),
                    receiver,
                    enclosing_symbol,
                    enclosing_type,
                    line,
                    byte_offset: at,
                    ..Default::default()
                });
            }
            sites.retain(|s| !listed.contains(&(path.as_path(), s.line)));
            if sites.is_empty() {
                return None;
            }
            let read = (facts.spots.as_ref()).filter(|(name, _)| name == symbol);
            let spots = match read {
                Some((_, spots)) => Some(Cow::Borrowed(spots.as_slice())),
                None => tree().map(|t| Cow::Owned(names::spots(t.root_node(), src, symbol))),
            };
            // `Type.member` in a comment or a string is text, not an access. No tree (a cancelled
            // parse): the hits stay as they are, those of unknown receivers judged by their line.
            if let Some(spots) = spots {
                let with = |is: fn(&Spot) -> bool| -> HashSet<usize> {
                    spots.iter().filter(|s| is(s)).map(|s| s.at).collect()
                };
                let (code, member) = (with(|s| s.code), with(|s| s.member));
                sites.retain(|s| code.contains(&s.byte_offset));
                dotted.retain(|at| member.contains(at));
                dotted.extend(&keywords);
                // Go: read off the tree, which has the type of a literal around a key and tells
                // the method's receiver (`b.Flushes` in `func (b *Buffer) Flush()`).
                if facts.lang == LangId::Go
                    && let Some(root) = tree().map(|t| t.root_node())
                {
                    sites.retain_mut(|s| {
                        let end = s.byte_offset + symbol.len();
                        match crate::lang::go::field_use(root, src.as_bytes(), s.byte_offset, end) {
                            FieldUse::Access(r) => s.receiver = r,
                            FieldUse::Key(r) => {
                                s.receiver = Some(r);
                                if listable {
                                    dotted.insert(s.byte_offset);
                                }
                            }
                            FieldUse::None => return false,
                        }
                        true
                    });
                }
            } else {
                let code = |at: usize| {
                    let head = src[..at].rsplit('\n').next().unwrap_or("");
                    crate::lang::vb::find_comment_start(head) == head.len()
                        && head.matches('"').count().is_multiple_of(2)
                        // VB `$"{x.Name}"`: the names in a hole are recorded.
                        || vb_refs.contains_key(&at)
                };
                dotted.retain(|&at| code(at));
                if facts.lang == LangId::VisualBasic {
                    sites.retain(|s| code(s.byte_offset));
                }
            }
            if facts.lang == LangId::Sql {
                sites.retain(|s| !is_checked_or_renamed(src, s.byte_offset));
            }
            (!sites.is_empty()).then_some((sites, implicit_sites, dotted, keywords))
        };
        let found: Vec<_> = (candidates.iter().zip(par_map(candidates, in_file)))
            .filter_map(|(path, hit)| hit.flatten().map(|hit| (path, hit)))
            .collect();
        let as_value = |path: &PathBuf, s: &CallSite| {
            let receiver = Some(value_chain(self.files.get(path)?.lang, s)?);
            Some(CallSite {
                receiver,
                ..s.clone()
            })
        };
        let asks = (found.iter())
            .flat_map(|(p, (sites, ..))| sites.iter().map(move |s| (*p, s)))
            .flat_map(|(p, s)| {
                (as_value(p, s).into_iter().chain([s.clone()])).map(|s| (p.clone(), s))
            })
            .collect();
        self.type_by_rules(asks);
        for (path, (sites, implicit_sites, dotted, keywords)) in &found {
            let path = *path;
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            for site in sites {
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
                let enclosing = enclosing_label(&facts, site);
                if let Some((confidence, module)) = self.vb_module_member(&facts, site, fields) {
                    calls.push(self.match_at(
                        path,
                        site,
                        enclosing,
                        confidence,
                        format!("access: {module}"),
                    ));
                    continue;
                }
                let (members, union) = self.union_sites(&facts, site);
                // Of `x: A | B`, the class that has the field.
                let asked = (members.iter())
                    .find(|m| {
                        matches!(&m.receiver, Some(ReceiverExpr::Cast(t))
                            if set_contains(exact_types, t, ci) || set_contains(hierarchy_types, t, ci))
                    })
                    .or(members.first())
                    .unwrap_or(site);
                let typed = value_chain(facts.lang, site)
                    .and_then(|recv| self.resolve_receiver_type(&facts, site, &recv, 0))
                    .or_else(|| {
                        let recv = asked.receiver.as_ref()?;
                        self.resolve_receiver_type(&facts, asked, recv, 0)
                    });
                let Some((ty, how)) = typed else {
                    let row = |c: &MatchedCall| c.line == site.line && c.path == *path;
                    // Ruby `m.name` is a call already met as one.
                    let call = facts.lang == LangId::Ruby
                        && (facts.calls.iter())
                            .any(|c| c.callee_name == *symbol && c.line == site.line);
                    let listed = dotted.contains(&site.byte_offset) && !call
                        || kotlin::open_name(&facts, site, self.sources.get(path));
                    if listed && !unknown.last().is_some_and(row) {
                        unknown.push(self.match_at(
                            path,
                            site,
                            enclosing,
                            Confidence::Unresolved,
                            "unresolved receiver",
                        ));
                    }
                    continue;
                };
                // A nested object literal goes by its whole path (`api.users`).
                let base = match self.declaring_facts(&ty, LangId::TypeScript).is_empty() {
                    true => normalize_type_name(&ty),
                    false => ty.clone(),
                };
                let pin = pin_of(&ty);
                // Another twin's (or a library's same-named type's) field.
                let other_twin = match pin {
                    Some(LIBRARY) => true,
                    None => self.names_repo_type(&facts, &base) == Some(false),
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
                // `Kid::MAX` is `Kid`'s own; `static::MAX` may be any subclass's.
                let scope = (facts.lang == LangId::Php)
                    .then(|| self.sources.get(path)?.get(..site.byte_offset))
                    .flatten()
                    .map(|b| b.strip_suffix('$').unwrap_or(b))
                    .filter(|b| b.ends_with("::") && !exact_types.is_empty());
                let elsewhere = scope.is_some_and(|b| {
                    let mut owners = exact_types.iter().map(String::as_str);
                    !(b.ends_with("static::") && owners.any(|o| self.is_subtype_of(o, &base)))
                        && self.constant_elsewhere(
                            &base,
                            symbol,
                            exact_types.iter().map(String::as_str),
                        )
                });
                if other_twin
                    || elsewhere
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
                // An `__init__` the class writes itself has parameters, not fields.
                let keyword = keywords.contains(&site.byte_offset);
                if keyword && self.declares_method(&facts, &base, "__init__") {
                    continue;
                }
                let confidence = if !union.is_empty() {
                    Confidence::Probable
                } else if set_contains(hierarchy_types, &base, ci) {
                    Confidence::Hierarchy
                } else if pin == Some(UNDECIDED) {
                    Confidence::Probable
                } else {
                    Confidence::Exact
                };
                calls.push(self.match_at(
                    path,
                    site,
                    enclosing,
                    confidence,
                    if keyword {
                        format!("keyword: {base}")
                    } else if union.is_empty() {
                        format!("access: {} ({how})", shown(&ty))
                    } else {
                        format!("access: one of {union}")
                    },
                ));
            }
        }
        unknown
    }

    /// The original name behind an import alias (`Storage` for `import { Storage as Store }`),
    /// when no file defines `alias` itself.
    pub(super) fn import_alias_target(&mut self, alias: &str) -> Result<Option<String>, String> {
        let scan = self.search_ident(alias, MAX_SCAN_FILES)?;
        self.load_files_parallel(&scan.files);
        let mut target = None;
        for path in &scan.files {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            // Go's `type A = B` is a declaration of its own, yet `A.Run` is `B`'s member.
            let go_alias = |t: &TypeDef| facts.lang == LangId::Go && t.kind == TypeKind::TypeAlias;
            if (facts.types.iter()).any(|t| eq_name(&t.name, alias, ci) && !go_alias(t))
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
}

/// The name called where byte `at` of `src` stands in the argument list, by its text.
fn called_around(src: &str, at: usize) -> Option<&str> {
    let mut depth = 0;
    let mut open = None;
    for (i, b) in src
        .as_bytes()
        .get(..at)?
        .iter()
        .enumerate()
        .rev()
        .take(4096)
    {
        match b {
            b')' => depth += 1,
            b'(' if depth == 0 => {
                open = Some(i);
                break;
            }
            b'(' => depth -= 1,
            b';' | b'{' | b'}' if depth == 0 => return None,
            _ => {}
        }
    }
    let before = src.get(..open?)?.trim_end();
    let name = before.trim_end_matches(is_ident_dollar);
    before.get(name.len()..).filter(|n| !n.is_empty())
}

/// Parameter types of the delegate type `raw` names: `Func<int, C1>`, `Action`, or a delegate
/// this file declares (`fn_aliases`).
// shortcut: a delegate declared in another file is not found; the group stays probable.
fn cs_group_params(facts: &FileFacts, raw: &str) -> Option<Vec<String>> {
    let name = normalize_type_name(raw);
    let raw = (facts.fn_aliases.iter())
        .find(|(n, _)| *n == name)
        .map_or(raw, |(_, v)| v.as_str());
    Some(
        cs_delegate_sig(raw)?
            .0
            .into_iter()
            .map(str::to_string)
            .collect(),
    )
}

/// C#, VB: `e.Order.Status` read as members of the value `e`, where a type named `Order` had
/// [`QuerySession::match_field_accesses`] take `e.Order` for a qualified type.
fn value_chain(lang: LangId, site: &CallSite) -> Option<ReceiverExpr> {
    match &site.receiver {
        Some(ReceiverExpr::Ident(path)) if lang.is_cs_vb() && path.contains('.') => Some(
            ReceiverExpr::FieldChain(path.split('.').map(str::to_string).collect()),
        ),
        _ => None,
    }
}
