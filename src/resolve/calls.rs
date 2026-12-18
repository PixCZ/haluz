//! Matching the calls, method references and field accesses of a symbol in candidate files.

use super::*;

/// What every call of the queried name is judged against.
struct CallScope<'a> {
    owner_type: Option<&'a str>,
    arg_types: Option<&'a [String]>,
    defs: &'a [MatchedDef],
    exact_types: &'a HashSet<String>,
    hierarchy_types: &'a HashSet<String>,
    accessors: &'a [String],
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
    ) -> (Vec<MatchedCall>, usize, usize, HashSet<(PathBuf, usize)>) {
        let wanted = |name: &str, ci: bool| {
            eq_name(name, symbol, ci) || accessors.iter().any(|a| eq_name(name, a, ci))
        };

        let mut calls: Vec<MatchedCall> = Vec::new();
        let mut filtered_out = 0usize;
        let mut unresolved_out = 0usize;
        // Calls judged to bind elsewhere (another type, a library's): the receiver rules, which
        // know neither homes nor origins, do not bring them back.
        let mut bound_elsewhere: HashSet<(PathBuf, usize)> = HashSet::new();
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

        let scope = CallScope {
            owner_type,
            arg_types,
            defs,
            exact_types,
            hierarchy_types,
            accessors,
            twins,
            implicit_ok,
            home,
            elsewhere,
        };
        for path in candidates {
            // Files the receiver rules decide alone are not judged here.
            let has_match = self.files.get(path).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                self.rules_mode(f.lang) != RulesMode::Only
                    && f.calls.iter().any(|c| wanted(&c.callee_name, ci))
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
            for call in &facts.calls {
                if !wanted(&call.callee_name, ci) {
                    continue;
                }
                let (matched, overload_miss) =
                    match self.match_one_call(&scope, path, &facts, call, ext_types) {
                        CallVerdict::Keep(matched, overload_miss) => (matched, overload_miss),
                        CallVerdict::Drop(unresolved) => {
                            filtered_out += 1;
                            unresolved_out += usize::from(unresolved);
                            if !unresolved {
                                bound_elsewhere.insert((path.clone(), call.line));
                            }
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
        (calls, filtered_out, unresolved_out, bound_elsewhere)
    }

    /// The receiver rules' mode in `lang`: by [`LangId::rules_mode`], or in development builds
    /// off with `HALUZ_RULES=off`.
    pub(super) fn rules_mode(&self, lang: LangId) -> RulesMode {
        let off = cfg!(debug_assertions) && std::env::var("HALUZ_RULES").is_ok_and(|v| v == "off");
        match off {
            true => RulesMode::Off,
            false => lang.rules_mode(),
        }
    }

    /// Lists the calls of `owner.symbol` in the files the receiver rules decide alone
    /// ([`RulesMode::Only`]), whatever the defs' language, and adds the calls only the rules
    /// find in the language of the first def where it is [`RulesMode::Add`], each `probable`
    /// at most. Returns how many calls of the name the rules-only languages left out, and how
    /// many of those with a receiver of unknown type.
    pub(super) fn apply_rules(
        &mut self,
        owner: Option<&str>,
        symbol: &str,
        defs: &[MatchedDef],
        calls: &mut Vec<MatchedCall>,
        elsewhere: &HashSet<(PathBuf, usize)>,
        arg_typed: bool,
    ) -> (usize, usize) {
        let mut only: Vec<LangId> = (self.files.values())
            .filter(|f| self.rules_mode(f.lang) == RulesMode::Only)
            .filter(|f| f.calls.iter().any(|c| c.callee_name == symbol))
            .map(|f| f.lang)
            .collect();
        only.sort_unstable_by_key(|l| *l as u8);
        only.dedup();
        let mut out = (0, 0);
        for lang in only {
            let (f, u) = self.rules_only(owner, symbol, defs, lang, calls);
            out = (out.0 + f, out.1 + u);
        }
        let lang = defs
            .iter()
            .find_map(|d| self.files.get(&d.path).map(|f| f.lang))
            .filter(|l| !rules::family(*l).0.is_empty());
        // The files left unparsed may hold the calls the rules would list, though no file
        // loaded calls the name.
        if lang.is_some_and(|l| self.rules_mode(l) == RulesMode::Only) {
            self.rules_cut |= self.rules_unjudged;
        }
        let Some(lang) = lang.filter(|l| self.rules_mode(*l) == RulesMode::Add) else {
            return out;
        };
        // A bare name's rules look for free-function calls only; its methods' rows stay as judged.
        if arg_typed || owner.is_none() && defs.iter().any(|d| d.def.owner_type.is_some()) {
            return out;
        }
        self.rules_cut |= self.rules_unjudged;
        let listed: HashSet<(PathBuf, usize)> =
            calls.iter().map(|c| (c.path.clone(), c.line)).collect();
        // The rules type only the receivers of calls they could add: not listed, nor bound
        // elsewhere to a type. Judged now, while the resolver's memo of these receivers holds.
        let mut by_file: BTreeMap<PathBuf, HashSet<usize>> = BTreeMap::new();
        for (p, l) in elsewhere {
            by_file.entry(p.clone()).or_default().insert(*l);
        }
        let mut skip = listed.clone();
        for (p, lines) in by_file {
            let bound = self.bound_lines(&p, &lines, symbol);
            skip.extend(bound.into_iter().map(|l| (p.clone(), l)));
        }
        let (found, _) = self.rule_calls(owner, symbol, lang, &skip, None);
        for mut c in found {
            let site = (c.path.clone(), c.line);
            // Loading declarations may have bound a receiver the resolver left a bare name.
            if listed.contains(&site)
                || elsewhere.contains(&site)
                    && !(self.bound_lines(&c.path, &HashSet::from([c.line]), symbol)).is_empty()
            {
                continue;
            }
            // The rules know no namespaces, overloads or origins: what they find is likely,
            // never proven.
            c.confidence = c.confidence.max(Confidence::Probable);
            calls.push(c);
        }
        out
    }

    /// [`RulesMode::Only`]: the rules list the calls of `symbol` in `lang`'s family, for the
    /// owner or, for a bare name, every call of it. Returns how many calls of the name they
    /// left out, and how many of those with a receiver of unknown type.
    fn rules_only(
        &mut self,
        owner: Option<&str>,
        symbol: &str,
        defs: &[MatchedDef],
        lang: LangId,
        calls: &mut Vec<MatchedCall>,
    ) -> (usize, usize) {
        self.rules_cut |= self.rules_unjudged;
        let def_files: Vec<PathBuf> = defs.iter().map(|d| d.path.clone()).collect();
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
        };
        let (found, unresolved) = self.rule_calls(owner, symbol, lang, &HashSet::new(), Some(q));
        let (fam, _) = rules::family(lang);
        // Counted by call, as the hand-written matcher counts the calls it drops.
        let named = (self.files.values())
            .filter(|f| fam.contains(&f.lang))
            .map(|f| f.calls.iter().filter(|c| c.callee_name == symbol).count())
            .sum::<usize>();
        let listed = found.len();
        calls.extend(found);
        (named.saturating_sub(listed), unresolved)
    }

    /// The lines among `lines` of `path` whose call of `symbol` the resolver typed as a
    /// declared type or a library's: there it bound the call elsewhere for good. The rules
    /// know neither a type's home nor its origin, so they bring back only a call whose
    /// receiver the resolver read as a name that is no type (an alias or re-export it did not
    /// follow).
    fn bound_lines(&mut self, path: &Path, lines: &HashSet<usize>, symbol: &str) -> HashSet<usize> {
        let Some(facts) = self.files.get(path).cloned() else {
            return lines.clone();
        };
        let ci = facts.lang.is_case_insensitive();
        let last = |n: &str| n.rsplit(['.', ':']).next().unwrap_or(n).to_string();
        let mut bound = HashSet::new();
        let calls = (facts.calls.iter())
            .filter(|k| lines.contains(&k.line) && eq_name(&k.callee_name, symbol, ci));
        for k in calls {
            if bound.contains(&k.line) {
                continue;
            }
            let hit = match &k.receiver {
                None => true,
                Some(recv) => self
                    .resolve_receiver_type(path, &facts, k, recv, 0)
                    .is_some_and(|(ty, _)| {
                        let base = last(&normalize_type_name(&ty));
                        pin_of(&ty) == Some(LIBRARY)
                            || (self.files.values())
                                .any(|f| f.types.iter().any(|t| eq_name(&last(&t.name), &base, ci)))
                    }),
            };
            if hit {
                bound.insert(k.line);
            }
        }
        bound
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
            owner_type,
            arg_types,
            defs,
            exact_types,
            hierarchy_types,
            accessors,
            twins,
            implicit_ok,
            ref home,
            ref elsewhere,
        } = scope;
        let ci = facts.lang.is_case_insensitive();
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
                .map(|a| judged.then(|| self.resolve_arg_type(path, facts, call, a))?)
                .collect();
            if !own
                .iter()
                .any(|d| Self::cs_def_accepts(call, &d.def, &arg_types))
            {
                if self.overload_misses.is_none() {
                    return CallVerdict::Drop(false);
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
                return CallVerdict::Drop(false);
            }
            confidence = Confidence::Probable;
            "implicit member".to_string()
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
        // Go: a receiver of unknown type may be the owner's when no other repo
        // type defines the name; listed weakly, the reader decides.
        } else if implicit_ok
            && facts.lang == LangId::Go
            && let Some(recv) = &call.receiver
            && self
                .resolve_receiver_type(path, facts, call, recv, 0)
                .is_none()
        {
            confidence = Confidence::Unresolved;
            UNKNOWN_RECEIVER.to_string()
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
            let blind_hits = self.blind_hits;
            let Some((resolved_ty, how)) = self.resolve_receiver_type(path, facts, call, recv, 0)
            else {
                return CallVerdict::Drop(!overload_miss);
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
                // A same-named supertype from elsewhere (`jakarta.validation.Validator`
                // vs Spring's, Go's `io.Reader` vs the repo's): without default
                // arguments, a call no listed def can take is not a call of the queried
                // method where overloads exist. Go has none: it may be the method's own
                // call, broken by a changed signature, so it stays, weakly.
                let misfit = matches!(facts.lang, LangId::Java | LangId::Go)
                    && !accessors.contains(&call.callee_name)
                    && !defs.iter().any(|d| arity_fits(&d.def, call.args.len()));
                if misfit && facts.lang == LangId::Java {
                    return CallVerdict::Drop(false);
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
                    && !self.declares_method(facts, &resolved_base, &call.callee_name))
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
                return CallVerdict::Drop(false);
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
                        if !matches!(how.as_str(), "static" | "global")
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
                // `new Site()`, Go `&Site{}`: a construction of a same-named type.
                None if self.sources.get(path).is_some_and(|src| {
                    let at = src.get(call.byte_offset..).unwrap_or("");
                    at.strip_prefix("new")
                        .is_some_and(|r| r.starts_with(char::is_whitespace))
                        || facts.lang == LangId::Go
                            && at
                                .strip_prefix(call.callee_name.as_str())
                                .is_some_and(|r| r.trim_start().starts_with('{'))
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
            match self.match_call_args(path, facts, call, expected_args, variadic) {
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

    /// Methods used as values (`r.Get(path, h.List)`, `this::save`): listed only where the
    /// receiver resolves to a type that defines the method (or, without a receiver, where a
    /// free function of that name exists), so `foo(x.length)` never shows up as `length`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_method_refs(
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
