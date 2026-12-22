//! Matching the calls, method references and field accesses of a symbol in candidate files.

use super::*;
use crate::lang::ts_js::TS_NAMESPACE;

/// What every call of the queried name is judged against.
struct CallScope<'a> {
    symbol: &'a str,
    owner_type: Option<&'a str>,
    arg_types: Option<&'a [String]>,
    overloads: &'a [CsOverload],
    defs: &'a [MatchedDef],
    exact_types: &'a HashSet<String>,
    hierarchy_types: &'a HashSet<String>,
    twins: Option<&'a Twins>,
    implicit_ok: bool,
    home: Option<PathBuf>,
    elsewhere: HashSet<PathBuf>,
}

/// A call dropped (whether as an unresolved receiver) or kept (whether as an overload miss).
enum CallVerdict {
    Drop(bool),
    Keep(MatchedCall, bool),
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
                    f.lang.is_cs_vb()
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

        // A Java method's: for its callers in Kotlin and Scala; Java's own are the rules'.
        let java = self.cs_overloads(LangId::Java, symbol, arg_types, defs);
        let overloads = if !java.is_empty() {
            java
        } else {
            self.cs_overloads(LangId::CSharp, symbol, arg_types, defs)
        };
        let scope = CallScope {
            symbol,
            owner_type,
            arg_types,
            overloads: &overloads,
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
            let aliases = if owner_type.is_none()
                || !defs.is_empty() && defs.iter().all(|d| d.def.owner_type.is_none())
            {
                self.ts_import_aliases(path, symbol, candidates)
            } else {
                Vec::new()
            };
            // ECMA-262 §20.2.3.2: locals initialized from `<symbol>.bind(...)` in TS files.
            let bound: Vec<String> = if owner_type.is_none() {
                self.files
                    .get(path)
                    .filter(|f| names::code_lang(&f.path, f.lang) == LangId::TypeScript)
                    .map(|f| {
                        f.top_locals
                            .iter()
                            .chain(f.symbols.iter().flat_map(|s| s.locals.iter()))
                            .filter(|b| {
                                matches!(
                                    &b.source,
                                    TypeSource::CallReturn {
                                        receiver: Some(ReceiverExpr::Ident(n)),
                                        method,
                                        ..
                                    } if method == "bind" && n == symbol
                                )
                            })
                            .map(|b| b.name.clone())
                            .collect()
                    })
                    .unwrap_or_default()
            } else {
                Vec::new()
            };
            let aliased = |c: &CallSite| {
                c.receiver.is_none()
                    && (aliases.contains(&c.callee_name) || bound.contains(&c.callee_name))
            };
            let has_match = self.files.get(path).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                !rules::decided(&ruled, headers, f)
                    && f.calls
                        .iter()
                        .any(|c| wanted(&c.callee_name, ci) || aliased(c))
            });
            if !has_match {
                continue;
            }
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            // Only C#/VB calls can reach an extension method.
            let ext_types: &[&str] = if facts.lang.is_cs_vb() {
                &ext_types
            } else {
                &[]
            };
            let mut operator_uses: HashSet<usize> = HashSet::new();
            for call in &facts.calls {
                if !wanted(&call.callee_name, ci) && !aliased(call) {
                    continue;
                }
                let (matched, overload_miss) =
                    match self.match_one_call(&scope, path, &facts, call, ext_types) {
                        // `n1 + n2` has a site per operand: one row per use.
                        CallVerdict::Keep(..)
                            if facts.lang == LangId::CSharp
                                && crate::lang::csharp::is_operator_name(&call.callee_name)
                                && !operator_uses.insert(call.byte_offset) =>
                        {
                            continue;
                        }
                        CallVerdict::Keep(matched, overload_miss) => (matched, overload_miss),
                        CallVerdict::Drop(unresolved) => {
                            filtered_out += 1;
                            unresolved_out += usize::from(unresolved);
                            continue;
                        }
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

    /// The receiver rules' mode in `lang`: by [`LangId::rules_mode`], or in development builds
    /// off with `HALUZ_RULES=off`.
    pub(super) fn rules_mode(&self, lang: LangId) -> RulesMode {
        let dev = cfg!(debug_assertions).then(|| std::env::var("HALUZ_RULES").unwrap_or_default());
        match dev.as_deref() {
            Some("off") => RulesMode::Off,
            _ => lang.rules_mode(),
        }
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
            .map(|f| f.lang)
            .filter(|&l| self.rules_mode(l) == RulesMode::Only && !(c && l == LangId::Cpp))
            .collect();
        langs.sort_unstable_by_key(|l| *l as u8);
        langs.dedup();
        let headers = cpp && self.rules_mode(LangId::Cpp) == RulesMode::Only;
        (langs, headers)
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
    ) -> (usize, usize) {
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
            .map(|f| match f.lang {
                LangId::C => LangId::Cpp,
                l => l,
            })
            .collect();
        fams.sort_unstable_by_key(|l| *l as u8);
        fams.dedup();
        let mut out = (0, 0);
        for lang in fams {
            let scope = (langs.as_slice(), headers);
            let (f, u) = self.rules_only(owner, symbol, defs, lang, scope, calls, arg_types, meant);
            out = (out.0 + f, out.1 + u);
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

    /// The rules list the calls of `symbol` in `lang`'s family, in the files of `scope`
    /// ([`QuerySession::rules_scope`]), for the owner or, for a bare name, every call of it.
    /// Returns how many calls of the name they left out, and how many of those with a
    /// receiver of unknown type.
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
    ) -> (usize, usize) {
        self.rules_cut |= self.rules_unjudged;
        // Java `X.X` with no written constructor: the query is answered as the type's.
        if lang == LangId::Java
            && owner == Some(symbol)
            && !(defs.iter()).any(|d| d.def.kind == SymbolKind::Constructor)
        {
            return (0, 0);
        }
        // Java: the owner's name is pinned where its own definitions are; an inherited one's
        // file (a supertype's) may mean another type by that name.
        let own = |d: &&MatchedDef| {
            lang != LangId::Java || owner.is_none() || d.def.owner_type.as_deref() == owner
        };
        let mut def_files: Vec<(PathBuf, usize)> = (defs.iter().filter(own))
            .map(|d| (d.path.clone(), d.def.span.start_byte))
            .collect();
        // Java: an owner (or its twin) that only inherits the member: where the type itself is
        // declared. (Of one package's twins the declaring one is meant: `Finder.Query`.)
        if owner.is_some() && !(defs.iter()).all(|d| own(&d)) {
            let known: Vec<Option<String>> = (def_files.iter())
                .map(|(p, b)| Some(self.home_at(p, lang, *b)))
                .collect();
            let mut at: Vec<(PathBuf, usize, bool)> = (self.files.iter())
                .flat_map(|(p, f)| f.types.iter().enumerate().map(move |(j, t)| (p, j, t)))
                .filter(|(_, _, t)| Some(t.name.as_str()) == owner)
                .filter(|(p, j, _)| !known.contains(&self.type_home(p, *j)))
                .map(|(p, j, t)| {
                    let named = meant.is_some() && self.type_home(p, j).as_deref() == meant;
                    (p.clone(), t.span.start_byte, named)
                })
                .collect();
            if at.iter().any(|x| x.2) {
                at.retain(|x| x.2);
            }
            def_files.extend(at.into_iter().map(|(p, b, _)| (p, b)));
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
            meant,
            pin: None,
            fits: None,
            owners: &owners,
            signed: arg_types.is_some(),
            asks: None,
        };
        let (mut found, unresolved) = self.rule_calls(owner, symbol, lang, q);
        // Java: a call on a subtype or supertype of the owner that no listed definition of
        // the name can take, by its argument count, is none of the queried method's (a
        // same-named method of a supertype from elsewhere), as the hand-written matcher has
        // it; a call on the owner itself stays (impact lists the callers a new signature breaks).
        if lang == LangId::Java {
            let named: Vec<&MatchedDef> = (defs.iter())
                .filter(|d| d.def.name == symbol && d.def.kind != SymbolKind::Variable)
                .collect();
            found.retain(|(ci, c)| {
                let argc = (self.files.get(&c.path))
                    .and_then(|f| f.calls.get(*ci))
                    .map(|k| k.args.len());
                let through =
                    c.confidence == Confidence::Hierarchy || c.reason.starts_with("inherited by ");
                named.is_empty()
                    || !through
                    || argc.is_none_or(|n| named.iter().any(|d| arity_fits(&d.def, n)))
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
                    let types = self.rule_args.get(&(c.path.clone(), *ci)).cloned();
                    match self.cs_binds(f, call, &overloads, types) {
                        Some(false) => return false,
                        None => c.confidence = c.confidence.max(Confidence::Probable),
                        Some(true) => {}
                    }
                    return true;
                }
                let Some(conf) = self.match_call_args(&c.path, f, call, expected, variadic) else {
                    return false;
                };
                c.confidence = c.confidence.max(conf);
                if overloads.len() >= 2 {
                    match self.java_binds(&c.path, f, call, &overloads) {
                        Some(false) => return false,
                        None => c.confidence = c.confidence.max(Confidence::Probable),
                        Some(true) => {}
                    }
                }
                if overloads.iter().any(|o| o.split) {
                    c.confidence = c.confidence.max(Confidence::Probable);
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
        let named = (self.files.values())
            .filter(|f| rules::decided(langs, headers, f))
            .map(|f| f.calls.iter().filter(|c| c.callee_name == symbol).count())
            .sum::<usize>();
        let listed = (found.iter())
            .filter(|(ci, c)| self.files.get(&c.path).is_some_and(|f| *ci < f.calls.len()))
            .count();
        calls.extend(found.into_iter().map(|(_, c)| c));
        (named.saturating_sub(listed), unresolved)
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

    /// TS "Union Types" / "Intersection Types": a union or intersection, also through `type X = ..`
    /// aliases. A member access on `A | B` needs the member on every part, so a call that compiles
    /// while one part declares it was narrowed to that part; on `A & B` it binds to the declaring
    /// part; several declaring parts may each run. Returns the part the call binds to and whether
    /// that is sure.
    /// Handbook "Mapped Types", "Conditional Types": when a receiver's declared type is a mapped,
    /// conditional, or library mapped utility type, a named type it is built from may supply the
    /// queried member (`probable`).
    // shortcut: the type-level computation is not evaluated; any named type in it may supply the
    // member.
    fn ts_computed_pick(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        owner: &str,
    ) -> Option<(String, bool)> {
        // `Readonly<T>` keeps every member of T (Handbook, Utility Types): left to the resolved
        // receiver, which is exact.
        let is_lib_mapped = |s: &str| {
            let base = normalize_type_name(s);
            matches!(
                base.as_str(),
                "Partial" | "Required" | "Pick" | "Omit" | "NonNullable"
            ) && s.contains('<')
        };
        let raw = self.receiver_declared_type(
            facts,
            call.enclosing_symbol,
            call.enclosing_type.as_deref(),
            call.byte_offset,
            recv,
        )?;
        let text = if is_lib_mapped(&raw) {
            raw
        } else {
            let name = normalize_type_name(&raw);
            let (_, value) = facts.fn_aliases.iter().find(|(n, _)| *n == name)?;
            let v = value.trim();
            let is_cond = v.contains(" extends ") && split_top_level(v, '?').len() > 1;
            let is_mapped = v.starts_with('{') && v.contains(" in ");
            if !(is_cond || is_mapped || is_lib_mapped(v)) {
                return None;
            }
            let args = generic_args(&raw);
            let params = facts
                .generics
                .params
                .iter()
                .find(|(n, _)| *n == name)
                .map(|(_, ps)| ps.as_slice())
                .unwrap_or(&[]);
            let subst: Vec<(String, String)> = params
                .iter()
                .zip(args.iter())
                .map(|(p, a)| (p.clone(), a.to_string()))
                .collect();
            if subst.is_empty() {
                v.to_string()
            } else {
                apply_subst(v, &subst)
            }
        };
        whole_ident_outside_infer(&text, owner).then(|| (owner.to_string(), false))
    }

    // shortcut: callees (`collect_outgoing_callees`) still list the first part, and parts are not
    // expanded one by one; upgrade with the impact pass / if nested aliases matter.
    fn ts_union_pick(
        &mut self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        exact_types: &HashSet<String>,
        hierarchy_types: &HashSet<String>,
    ) -> Option<(String, bool)> {
        if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
            && let ReceiverExpr::CallChain {
                receiver: None,
                method,
                ..
            } = recv
        {
            // Fills the home memo the overload lookup reads.
            self.ts_free_fn_bound(&facts.path, facts, method);
        }
        let raw = self.receiver_declared_type(
            facts,
            call.enclosing_symbol,
            call.enclosing_type.as_deref(),
            call.byte_offset,
            recv,
        )?;
        let raw = self.ts_expand_alias(facts, &raw).unwrap_or(raw);
        let and_parts = split_top_level(&raw, '&');
        let parts = if and_parts.len() > 1 {
            and_parts
                .into_iter()
                .map(str::trim)
                .filter(|p| !p.is_empty() && !p.contains('{'))
                .map(str::to_string)
                .collect()
        } else {
            ts_union_members(&raw)
        };
        if parts.len() < 2 {
            return None;
        }
        let bases: Vec<String> = parts.iter().map(|p| normalize_type_name(p)).collect();
        for base in &bases {
            let files = self.files_for_type(base, facts);
            self.load_files_parallel(&files);
        }
        let owners: Vec<String> = std::iter::once(facts)
            .flat_map(|f| &f.symbols)
            .chain(self.named_members(&call.callee_name).map(|(_, s)| s))
            .filter(|s| s.name == call.callee_name)
            .filter_map(|s| s.owner_type.clone())
            .collect();
        let types = |name: &str| {
            std::iter::once(facts)
                .flat_map(|f| &f.types)
                .chain(self.named_type_defs(name).into_iter().map(|(_, t)| t))
                .collect::<Vec<_>>()
        };
        // A class type whose whole supertype chain is declared in the repo has no hidden members.
        let closed = |base: &str| {
            let mut stack = vec![base.to_string()];
            let mut seen: HashSet<String> = HashSet::new();
            while let Some(t) = stack.pop() {
                if !seen.insert(t.clone()) {
                    continue;
                }
                if seen.len() > 8 {
                    return false;
                }
                let Some(def) =
                    (types(&t).into_iter()).find(|d| d.name == t && d.kind != TypeKind::TypeAlias)
                else {
                    return false;
                };
                stack.extend(def.supertypes.iter().map(|s| normalize_type_name(s)));
            }
            true
        };
        let mut declaring: Vec<&str> = Vec::new();
        let mut unknown = false;
        for base in &bases {
            if owners
                .iter()
                .any(|o| o == base || self.is_subtype_of(base, o))
            {
                declaring.push(base);
            } else if !closed(base) {
                unknown = true;
            }
        }
        if declaring.is_empty() {
            return None;
        }
        let sure = declaring.len() == 1 && !unknown;
        let pick = declaring
            .iter()
            .find(|b| set_contains(exact_types, b, false))
            .or_else(|| {
                declaring
                    .iter()
                    .find(|b| set_contains(hierarchy_types, b, false))
            })
            .unwrap_or(&declaring[0]);
        Some(((*pick).to_string(), sure))
    }

    /// Judges one call of the queried name: dropped, with whether its receiver stayed
    /// unresolved, or kept with whether no queried overload can take it.
    fn match_one_call(
        &mut self,
        scope: &CallScope,
        path: &PathBuf,
        facts: &FileFacts,
        call: &CallSite,
        ext_types: &[&str],
    ) -> CallVerdict {
        let &CallScope {
            symbol,
            owner_type,
            arg_types,
            overloads,
            defs,
            exact_types,
            hierarchy_types,
            twins,
            implicit_ok,
            ref home,
            ref elsewhere,
        } = scope;
        if facts.lang == LangId::CSharp
            && matches!(call.callee_name.as_str(), "op_Implicit" | "op_Explicit")
        {
            return self.cs_conversion(scope, path, facts, call);
        }
        let ci = facts.lang.is_case_insensitive();
        let mut overload_miss = false;
        if self.cs_overload_miss(path, facts, call, owner_type, defs) {
            if self.overload_misses.is_none() {
                return CallVerdict::Drop(false);
            }
            // Judged like a call to keep, and counted out once, wherever it ends.
            overload_miss = true;
        }
        let mut confidence = Confidence::Exact;
        let mut recv_base: Option<String> = None;
        let mut union_unsure = false;

        // TS: a bare call in a query on a module's free functions (`dflt.named`) is theirs only
        // through an import that binds to one of them (possibly renamed).
        let ts_module_bare = owner_type.is_some()
            && call.receiver.is_none()
            && !defs.is_empty()
            && defs.iter().all(|d| d.def.owner_type.is_none())
            && names::code_lang(&facts.path, facts.lang) == LangId::TypeScript;
        let ts_module_target = if ts_module_bare {
            // `import Check = N.check`: only the member of the queried namespace.
            let elsewhere = (facts.imports.iter())
                .find(|i| i.local_name == call.callee_name)
                .and_then(|i| i.module_path.strip_prefix(TS_NAMESPACE))
                .is_some_and(|ns| ns.rsplit('.').next() != owner_type);
            match elsewhere {
                true => None,
                false => self.ts_bare_import_target(path, facts, call),
            }
        } else {
            None
        };
        // The contextual type of `.name()` is unknown: keep it only if the owner defines it.
        let reason = if owner_type.is_some()
            && matches!(call.receiver, Some(ReceiverExpr::Implicit))
        {
            if defs.is_empty() || !implicit_ok {
                return CallVerdict::Drop(false);
            }
            confidence = Confidence::Probable;
            "implicit member".to_string()
        // C# §12.3.3: a call on a `dynamic` receiver is bound at run time, to any method of the
        // name that its arguments fit; never to an extension method (§12.8.10.3, CS1973).
        // shortcut: members of a dynamic value (`d.X.M()`) are not followed.
        } else if facts.lang == LangId::CSharp
            && owner_type.is_some()
            && let Some(recv) = &call.receiver
            && self
                .receiver_declared_type(
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    recv,
                )
                .is_some_and(|raw| raw.split_whitespace().collect::<String>() == "dynamic")
        {
            if defs.iter().all(|d| d.def.trait_name.is_some())
                || !defs.iter().any(|d| arity_fits(&d.def, call.args.len()))
            {
                return CallVerdict::Drop(false);
            }
            confidence = Confidence::Probable;
            "dynamic receiver".to_string()
        // C# §12.8.10.3: a receiver of a framework type (`List<C1>`, `C1[]`) takes an extension
        // method through the interfaces it converts to.
        } else if facts.lang == LangId::CSharp
            && !ext_types.is_empty()
            && let Some(recv) = &call.receiver
            && let Some(raw) = self.receiver_declared_type(
                facts,
                call.enclosing_symbol,
                call.enclosing_type.as_deref(),
                call.byte_offset,
                recv,
            )
            && !is_type_param(&normalize_type_name(&raw))
            && let Some(verdict) = self.cs_extension_on(facts, call, &raw, defs)
        {
            let Some(label) = verdict else {
                return CallVerdict::Drop(false);
            };
            let base = normalize_type_name(&raw);
            if self.cs_nearer_extension(path, call, &base, defs) {
                return CallVerdict::Drop(false);
            }
            confidence = label;
            let how = (self.resolve_receiver_type(path, facts, call, recv, 0))
                .map_or_else(|| "declared".to_string(), |(_, h)| h);
            recv_base = Some(base.clone());
            match label {
                Confidence::Exact => format!("extension on {base} ({how})"),
                _ => format!("extension? {base} ({how})"),
            }
        } else if !ext_types.is_empty()
            && let Some(recv) = &call.receiver
            && self
                .resolve_receiver_type(path, facts, call, recv, 0)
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
        } else if ts_module_bare && let Some(m) = names::ts_scope_member(facts, call) {
            if !(defs.iter()).any(|d| d.path == *path && d.def.span.start_byte == m.span.start_byte)
            {
                return CallVerdict::Drop(false);
            }
            "namespace member".to_string()
        } else if ts_module_bare {
            match ts_module_target {
                Some((p, n)) if defs.iter().any(|d| d.path == p && d.def.name == n) => {
                    "import".to_string()
                }
                _ => return CallVerdict::Drop(false),
            }
        } else if owner_type.is_some() {
            let Some(recv) = &call.receiver else {
                return CallVerdict::Drop(false);
            };
            // `carts.Clear()` on a `List<Cart>` is the list's own member, not `Cart.Clear`.
            if COLLECTION_OWN_METHODS.contains(&call.callee_name.as_str())
                && self
                    .receiver_declared_type(
                        facts,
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
                return CallVerdict::Drop(false);
            }
            let union = if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript {
                self.ts_union_pick(facts, call, recv, exact_types, hierarchy_types)
            } else {
                None
            };
            union_unsure = union.as_ref().is_some_and(|u| !u.1);
            let blind_hits = self.blind_hits;
            let resolved = self.resolve_receiver_type(path, facts, call, recv, 0);
            let computed = || {
                if names::code_lang(&facts.path, facts.lang) != LangId::TypeScript {
                    return None;
                }
                let owner = owner_type?;
                let (pick, sure) = self.ts_computed_pick(facts, call, recv, owner)?;
                Some((pick, sure))
            };
            let Some((resolved_ty, how)) = (match union {
                Some((pick, _)) => {
                    Some((pick, resolved.map_or_else(|| "union".to_string(), |r| r.1)))
                }
                None => computed()
                    .map(|(pick, sure)| {
                        if !sure {
                            union_unsure = true;
                        }
                        (pick, "computed type".to_string())
                    })
                    .or(resolved),
            }) else {
                return CallVerdict::Drop(!overload_miss);
            };
            // The type came from every loaded `send()` agreeing on its return type; the
            // receiver's own (`HttpClient.send`) may be another, unloaded one.
            if self.blind_hits > blind_hits {
                confidence = Confidence::Probable;
            }
            let resolved_base = normalize_type_name(&resolved_ty);
            recv_base = Some(resolved_base.clone());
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
            if self.hidden_nested_owner(path, facts, defs, &resolved_base) {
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
                match self.names_repo_type(path, facts, &resolved_base) {
                    Some(false) => {
                        return CallVerdict::Drop(false);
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
                // the queried owner declares no such member: the call reaches the inherited
                // declaration, which the reason names.
                if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                    && let Some(o) = owner_type
                    && !defs.is_empty()
                    && !defs.iter().any(|d| {
                        d.def
                            .owner_type
                            .as_deref()
                            .is_some_and(|x| eq_name(x, o, ci))
                            || d.def
                                .trait_name
                                .as_deref()
                                .is_some_and(|x| eq_name(x, o, ci))
                    })
                    && let Some(from) = defs.first().and_then(|d| d.def.owner_type.as_deref())
                {
                    confidence = Confidence::Hierarchy;
                    format!("{shown} ({how}), inherited from {from}")
                } else {
                    format!("{shown} ({how})")
                }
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
                // in `Request` adds only instance methods.
                // shortcut: `extend Mod` (class-level) is recorded like `include`, so its
                // `Klass.mod_method` calls drop too; mark extend edges if that matters.
                let module_owner = || {
                    self.files
                        .values()
                        .flat_map(|f| &f.types)
                        .any(|t| owner_type == Some(t.name.as_str()) && t.kind == TypeKind::Trait)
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
                // C# §12.5, §12.6.4.2, §15.6.5: the receiver's static type says which declaration
                // the call binds to. Only for a receiver type that is sure, and not for a
                // collection typed as its element.
                let bound = if facts.lang == LangId::CSharp
                    && confidence == Confidence::Exact
                    && let Some(owner) = owner_type
                    && !self.is_collection_receiver(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        recv,
                    ) {
                    let own: Vec<&SymbolDef> = defs
                        .iter()
                        .map(|d| &d.def)
                        .filter(|s| {
                            s.kind == SymbolKind::Method
                                && s.trait_name.is_none()
                                && s.owner_type.as_deref() == Some(owner)
                        })
                        .collect();
                    self.cs_inherited_binding(facts, call, &resolved_base, owner, &own)
                } else if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                    && confidence == Confidence::Exact
                    && let Some(owner) = owner_type
                {
                    self.ts_inherited_binding(path, facts, call, recv, &resolved_base, owner)
                } else {
                    None
                };
                match bound {
                    Some(false) => return CallVerdict::Drop(false),
                    // The queried method itself, reached through a type that inherits it.
                    Some(true) => format!("inherited by {resolved_base} ({how})"),
                    None => {
                        confidence = Confidence::Hierarchy;
                        format!("{resolved_base} via hierarchy ({how})")
                    }
                }
            } else if facts.lang == LangId::CSharp
                && cs_object_virtual(&resolved_base, call, owner_type, defs)
            {
                // §8.2.3: `o.ToString()` binds object's virtual; any repo override may run.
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
                        });
                if !on && !maybe {
                    return CallVerdict::Drop(false);
                }
                // C# §12.8.10.3: an extension method is tried only when no instance method takes
                // the call, and those of the call's own namespace before imported ones. A
                // collection is typed as its element, whose methods are not the receiver's.
                if facts.lang == LangId::CSharp
                    && !self.is_collection_receiver(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        recv,
                    )
                {
                    match self.cs_instance_takes(facts, call, &resolved_base) {
                        Some(true) => return CallVerdict::Drop(false),
                        None => confidence = Confidence::Probable,
                        Some(false) => {}
                    }
                    if self.cs_nearer_extension(path, call, &resolved_base, defs) {
                        return CallVerdict::Drop(false);
                    }
                }
                if on {
                    format!("extension on {resolved_base} ({how})")
                } else {
                    confidence = Confidence::Probable;
                    format!("extension? {resolved_base} ({how})")
                }
            }
        } else {
            // TS: a module receiver reaches `home` only through what that module exports.
            let ts_imp = match (&call.receiver, home.as_deref()) {
                (Some(ReceiverExpr::Ident(n)), Some(_))
                    if owner_type.is_none()
                        && names::code_lang(&facts.path, facts.lang) == LangId::TypeScript =>
                {
                    facts.imports.iter().find(|i| i.local_name == *n).cloned()
                }
                _ => None,
            };
            let ts_reach: Option<bool> = match (ts_imp, home.as_deref()) {
                (Some(imp), Some(h)) => {
                    let files = self.ts_namespace_files(path, &imp, 0);
                    if files.is_empty() {
                        None
                    } else {
                        Some(files.iter().any(|f| {
                            self.ts_export_origin(f, &call.callee_name, 0)
                                .is_some_and(|(p, _)| p == *h)
                        }))
                    }
                }
                _ => None,
            };
            // TS: `import { g as gee }` binds `gee()` to the declaration it exports.
            let ts_renamed = self
                .ts_bare_import_target(path, facts, call)
                .filter(|(_, n)| *n != call.callee_name);
            // ECMA-262 §20.2.3.2: a `.bind()` result calls its target; which function a bound
            // value calls is data flow, hence `probable`.
            let ts_bound: Option<String> = (owner_type.is_none()
                && call.receiver.is_none()
                && names::code_lang(&facts.path, facts.lang) == LangId::TypeScript)
                .then(|| {
                    let local = call
                        .enclosing_symbol
                        .and_then(|i| facts.symbols.get(i))
                        .and_then(|s| {
                            find_visible_local(
                                &s.locals,
                                &call.callee_name,
                                call.byte_offset,
                                false,
                            )
                        })
                        .or_else(|| {
                            find_visible_local(
                                &facts.top_locals,
                                &call.callee_name,
                                call.byte_offset,
                                false,
                            )
                        })?;
                    match &local.source {
                        TypeSource::CallReturn {
                            receiver: Some(ReceiverExpr::Ident(n)),
                            method,
                            ..
                        } if method == "bind" && n == symbol => Some(n.clone()),
                        _ => None,
                    }
                })
                .flatten();
            match &call.receiver {
                Some(_) if ts_reach == Some(false) => return CallVerdict::Drop(false),
                // A free function named with its file is reached through a receiver
                // only when that names its module (`util.save`, Go `st.Open`), not on
                // a value (`this.users.save(u)`). Python `pkg.util.save`: its last part.
                Some(recv)
                    if ts_reach.is_none()
                        && home.as_deref().is_some_and(|h| {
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
                    if let Some((ty, how)) = self.resolve_receiver_type(path, facts, call, recv, 0)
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
                            && !self
                                .files
                                .values()
                                .any(|f| f.types.iter().any(|t| eq_name(&t.name, &base, ci)))
                        {
                            return CallVerdict::Drop(false);
                        }
                        // A free function is reached through a module or type name, or the
                        // browser's `window`; on a value the name is that type's method.
                        // Kotlin's `fun String.save()` is a free function with a receiver.
                        // A listed method of the receiver's own type is called for sure, and a
                        // bare `save(1)` inside a class that has none is the free function,
                        // read as `this.save(1)` where `this` is implicit.
                        let own = defs.iter().any(|d| {
                            (d.def.owner_type.as_deref()).is_some_and(|o| eq_name(o, &base, ci))
                        });
                        let implicit = matches!(recv, ReceiverExpr::This)
                            && super::callees::implicit_this(facts.lang);
                        if (!matches!(how.as_str(), "static" | "global")
                            || self.ts_external_binding(path, facts, recv, defs))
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
                        format!("{ty} ({how})")
                    } else if matches!(recv, ReceiverExpr::Constructed(t) if t.starts_with('<')) {
                        // A binding on a component the repo does not define: a kebab
                        // `(gov-click)` is a DOM event, any other name an outside prop.
                        if !call.callee_name.contains('-') {
                            return CallVerdict::Drop(false);
                        }
                        "direct call".to_string()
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
                None if ts_renamed.is_some() => {
                    let kept = ts_renamed.as_ref().is_some_and(|(p, n)| {
                        owner_type.is_none()
                            && defs.iter().any(|d| {
                                d.path == *p && d.def.name == *n && d.def.owner_type.is_none()
                            })
                            && home.as_ref().is_none_or(|h| h == p)
                    });
                    if !kept {
                        return CallVerdict::Drop(false);
                    }
                    "import alias".to_string()
                }
                None if ts_bound.is_some() => {
                    let kept = ts_bound.as_deref().is_some_and(|n| {
                        defs.iter().any(|d| {
                            d.def.owner_type.is_none()
                                && d.def.name == n
                                && home.as_ref().is_none_or(|h| *h == d.path)
                                && (d.path == *path
                                    || facts
                                        .imports
                                        .iter()
                                        .find(|i| i.local_name == n && i.original_name != "*")
                                        .cloned()
                                        .and_then(|imp| self.ts_import_origin(path, &imp))
                                        .is_some_and(|(p, orig)| p == d.path && orig == n))
                        })
                    });
                    if !kept {
                        return CallVerdict::Drop(false);
                    }
                    confidence = Confidence::Probable;
                    "bound by .bind()".to_string()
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
        // Declared by several parts, or a part not seen to lack it: the call may bind to any.
        if union_unsure {
            confidence = confidence.max(Confidence::Probable);
        }

        // C#: the signature names one overload; the call is its only if it is the best of them all.
        if facts.lang == LangId::CSharp && !overloads.is_empty() {
            // A collection is typed as its element (`IQueryable<Item> q` -> `Item`): its own type is
            // not known here.
            let this = recv_base.clone().filter(|_| {
                !call.receiver.as_ref().is_some_and(|r| {
                    self.is_collection_receiver(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        r,
                    )
                })
            });
            let verdict = self.cs_picks(facts, call, overloads, recv_base.as_deref(), this);
            match verdict {
                Some(true) => {}
                Some(false) => return CallVerdict::Drop(false),
                None => confidence = confidence.max(Confidence::Probable),
            }
        } else if let Some(expected_args) = arg_types {
            let variadic = defs
                .iter()
                .any(|d| d.def.params.last().is_some_and(|p| p.is_variadic));
            match self.match_call_args(path, facts, call, expected_args, variadic) {
                Some(arg_conf) => {
                    if arg_conf > confidence {
                        confidence = arg_conf;
                    }
                    if overloads.iter().any(|o| o.split) {
                        confidence = confidence.max(Confidence::Probable);
                    }
                }
                None => {
                    return CallVerdict::Drop(false);
                }
            }
        }

        let enclosing = enclosing_label(facts, call);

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
        CallVerdict::Keep(matched, overload_miss)
    }

    /// C# overloads: whether no queried method can take the call, whatever its receiver
    /// (`writer.WriteLineAsync()` on a `TextWriter` subclass overriding only the one-argument
    /// form): it binds to another overload. Overrides share the owner's signature, so the owner's
    /// own defs decide; subclass overloads are other methods.
    fn cs_overload_miss(
        &mut self,
        path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        owner: Option<&str>,
        defs: &[MatchedDef],
    ) -> bool {
        let Some(owner) = owner.filter(|_| {
            facts.lang == LangId::CSharp
                && !defs.is_empty()
                && defs.iter().all(|d| d.def.kind == SymbolKind::Method)
        }) else {
            return false;
        };
        let owned = |d: &&MatchedDef| {
            [&d.def.owner_type, &d.def.trait_name]
                .iter()
                .any(|o| o.as_deref() == Some(owner))
        };
        let own: Vec<&MatchedDef> = match defs.iter().any(|d| owned(&d)) {
            true => defs.iter().filter(owned).collect(),
            false => defs.iter().collect(),
        };
        // Only primitive parameters are judged: skip resolving arguments otherwise.
        let judged =
            (own.iter()).any(|d| d.def.params.iter().any(|p| cs_primitive_param(p).is_some()));
        let arg_types: Vec<Option<String>> = (call.args.iter())
            .map(|a| judged.then(|| self.resolve_arg_type(path, facts, call, a))?)
            .collect();
        !(own.iter()).any(|d| Self::cs_def_accepts(call, &d.def, &arg_types))
    }

    /// C# §12.6.4: whether `call` binds to one of `overloads` the query names. `a.Hi()` is
    /// `Ext.Hi(a)` (§12.8.10.3): the receiver, of type `this`, fills the `this` parameter and only
    /// extension methods compete; a receiver naming their static class (`recv`) is the static form.
    fn cs_picks(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        overloads: &[CsOverload],
        recv: Option<&str>,
        this: Option<String>,
    ) -> Option<bool> {
        let exts: Vec<CsOverload> = (overloads.iter())
            .filter(|_| call.receiver.is_some())
            .filter(|o| o.def.trait_name.as_deref().is_some_and(|c| recv != Some(c)))
            .cloned()
            .collect();
        if exts.is_empty() {
            return self.cs_binds(facts, call, overloads, None);
        }
        let mut shifted = call.clone();
        shifted
            .args
            .insert(0, this.map_or(ArgExpr::Unknown, ArgExpr::Constructed));
        shifted.ref_args <<= 1;
        self.cs_binds(facts, &shifted, &exts, None)
    }

    /// C# §10.5.3-10.5.5: a conversion site (`receiver` = source `S`, the one argument = target
    /// `T`) binds to the queried owner's `op_Implicit`/`op_Explicit` taking `S` and giving `T`.
    // shortcut: bases of S/T declaring operators (§10.5.3), lifted `T?` conversions and "most
    // specific" ranking among several fitting operators are not modelled.
    fn cs_conversion(
        &mut self,
        scope: &CallScope,
        path: &Path,
        facts: &FileFacts,
        call: &CallSite,
    ) -> CallVerdict {
        let (Some(owner), Some(recv), Some(ArgExpr::Constructed(target))) =
            (scope.owner_type, call.receiver.as_ref(), call.args.first())
        else {
            return CallVerdict::Drop(false);
        };
        let target = normalize_type_name(target);
        let source = match self.resolve_receiver_type(path, facts, call, recv, 0) {
            Some((_, how)) if how == "static" => return CallVerdict::Drop(false),
            Some((ty, _)) if pin_of(&ty) == Some(LIBRARY) => return CallVerdict::Drop(false),
            Some((ty, _)) => Some(normalize_type_name(&ty)),
            None => self
                .receiver_declared_type(
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    recv,
                )
                .map(|raw| normalize_type_name(&raw)),
        };
        if self.is_collection_receiver(
            facts,
            call.enclosing_symbol,
            call.enclosing_type.as_deref(),
            call.byte_offset,
            recv,
        ) {
            return CallVerdict::Drop(false);
        }
        // No conversion between a type and itself or its base.
        if let Some(s) = &source {
            for ty in [s, &target] {
                let files = self.files_for_type(ty, facts);
                self.load_files_parallel(&files);
            }
            if *s == target
                || self.cs_subtype(s, &target) == Some(true)
                || self.cs_subtype(&target, s) == Some(true)
            {
                return CallVerdict::Drop(false);
            }
        }
        let mut best: Option<Confidence> = None;
        for d in scope.defs.iter().filter(|d| {
            d.def.name == call.callee_name && d.def.owner_type.as_deref() == Some(owner)
        }) {
            if d.def
                .return_type
                .as_ref()
                .is_none_or(|r| normalize_type_name(&r.raw) != target)
            {
                continue;
            }
            let param = d
                .def
                .params
                .first()
                .and_then(|p| p.type_ref.as_ref())
                .map(|t| normalize_type_name(&t.raw));
            let conf = match (&source, &param) {
                (Some(s), Some(p)) if s == p || self.cs_subtype(s, p) == Some(true) => {
                    Confidence::Exact
                }
                (Some(_), Some(p)) if is_type_param(p) => Confidence::Probable,
                (Some(_), _) => continue,
                // Unsure is listed weakly, not dropped.
                (None, _) => Confidence::Unresolved,
            };
            best = Some(best.map_or(conf, |b| b.min(conf)));
        }
        let Some(confidence) = best else {
            return CallVerdict::Drop(false);
        };
        CallVerdict::Keep(
            MatchedCall {
                path: path.to_path_buf(),
                line: call.line,
                enclosing: enclosing_label(facts, call),
                confidence,
                reason: format!(
                    "conversion {} -> {target}",
                    source.as_deref().unwrap_or("?")
                ),
                snippet: self.call_snippet(path, call.byte_offset, call.line),
                sort_rank: 0,
                arity: None,
            },
            false,
        )
    }

    /// C# and Java: what a signature query (`Ov.F(A)`) competes among: every same-named method
    /// (and, for Java, constructor) of the queried symbols' type, in its files (also another
    /// `partial` part), for Java the non-private methods of ancestors it does not override, and
    /// C# extension methods of their static class. Two same-named nested Java types of one
    /// package are told apart only by file and span (`split` marks the ambiguity).
    // shortcut: nested same-named Java types of one package are not told apart (`probable` under each).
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
            def: s.clone(),
            queried: defs
                .iter()
                .any(|d| d.path == f.path && d.def.span == s.span),
            private: lang == LangId::CSharp && cs_private(f, s),
            split: false,
        };
        // Same type: one file and one declaring type; C# `partial` parts: equal homes.
        let same_type = |d: &MatchedDef, f: &FileFacts, s: &SymbolDef| {
            let Some(o) = cs_declaring(s) else {
                return d.path == f.path;
            };
            (d.path == f.path
                && self.owner_type(&d.path, o, Some(&d.def.span))
                    == self.owner_type(&f.path, o, Some(&s.span)))
                || (lang == LangId::CSharp && {
                    let (h1, h2) = (
                        self.owner_home(&d.path, o, Some(&d.def.span)),
                        self.owner_home(&f.path, o, Some(&s.span)),
                    );
                    h1.is_some() && h1 == h2
                })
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
        let split = lang == LangId::Java
            && members().any(|(f, s)| {
                defs.iter().any(|d| {
                    d.def.kind == s.kind
                        && cs_declaring(&d.def) == cs_declaring(s)
                        && !same_type(d, f, s)
                        && cs_declaring(s).is_some_and(|o| {
                            let h = self.owner_home(&d.path, o, Some(&d.def.span));
                            h.is_some() && h == self.owner_home(&f.path, o, Some(&s.span))
                        })
                })
            });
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
        own.into_iter()
            .map(|(f, s)| CsOverload {
                split,
                ..make(f, s)
            })
            .collect()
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
        for path in candidates {
            let Some(facts) = self.files.get(path) else {
                continue;
            };
            // The rules judge Go's method values with its calls.
            // Rust's method refs are implied calls (`for`), judged by the rules too.
            if facts.lang == LangId::Rust
                || facts.lang == LangId::Go && self.rules_mode(LangId::Go) == RulesMode::Only
            {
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
                // `f(newElement)` where `newElement` is a local or parameter, not the function.
                let src = self.sources.get(path).map_or("", String::as_str);
                let nameof_operand = facts.lang == LangId::CSharp
                    && src
                        .get(..r.byte_offset)
                        .is_some_and(|b| b.trim_end().ends_with("nameof("));
                let shadowed = r
                    .enclosing_symbol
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
                            let call = CallSite {
                                args: ps.into_iter().map(ArgExpr::Constructed).collect(),
                                ..r.clone()
                            };
                            self.cs_binds(&facts, &call, &overloads, None)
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
    pub(super) fn match_field_accesses(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
        fields: &[MatchedDef],
        exact_types: &HashSet<String>,
        hierarchy_types: &HashSet<String>,
        calls: &mut Vec<MatchedCall>,
    ) {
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
        let mut found: Vec<(&PathBuf, Vec<CallSite>, Vec<usize>)> = Vec::new();
        for path in candidates {
            let (Some(facts), Some(src)) = (self.files.get(path), self.sources.get(path)) else {
                continue;
            };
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
                if after.starts_with(is_ident_dollar) || after.trim_start().starts_with('(') {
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
                                    .all(|c| is_ident_dollar(c) || c == ',' || c.is_whitespace())
                            });
                        (label && !before.ends_with(is_ident_dollar))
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
                            .rfind(|c: char| !(is_ident_dollar(c) || c == '.'))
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
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: symbol.to_string(),
                    receiver: Some(receiver),
                    args: Vec::new(),
                    enclosing_symbol,
                    enclosing_type,
                    line,
                    byte_offset: at,
                });
            }
            // `Type.member` in a comment or a string is text, not an access. No tree (VB, a
            // cancelled parse): the hits stay as they are.
            if !sites.is_empty()
                && let Some(tree) = crate::lang::parse_tree(path, src)
            {
                let root = tree.root_node();
                sites.retain(|s| {
                    !names::in_comment_or_string(root, s.byte_offset, s.byte_offset + symbol.len())
                });
            }
            sites.retain(|s| !(calls.iter()).any(|c| c.path == *path && c.line == s.line));
            if !sites.is_empty() {
                found.push((path, sites, implicit_sites));
            }
        }
        let asks = (found.iter())
            .flat_map(|(p, sites, _)| sites.iter().map(|s| ((*p).clone(), s.clone())))
            .collect();
        self.type_by_rules(asks);
        for (path, sites, implicit_sites) in &found {
            let path = *path;
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            for site in sites {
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
    pub(super) fn import_alias_target(&mut self, alias: &str) -> Result<Option<String>, String> {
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
}

/// Whether `target` appears in `text` as a whole identifier, excluding immediately after `infer `.
fn whole_ident_outside_infer(text: &str, target: &str) -> bool {
    if target.is_empty() {
        return false;
    }
    let bytes = text.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut from = 0;
    while let Some(rel) = text[from..].find(target) {
        let i = from + rel;
        let end = i + target.len();
        let before_ok = i == 0 || !is_id(bytes[i - 1]);
        let after_ok = end == bytes.len() || !is_id(bytes[end]);
        let after_infer = text[..i]
            .trim_end()
            .strip_suffix("infer")
            .is_some_and(|pre| pre.is_empty() || !is_id(pre.as_bytes()[pre.len() - 1]));
        if before_ok && after_ok && !after_infer {
            return true;
        }
        from = i + target.len().max(1);
    }
    false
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
