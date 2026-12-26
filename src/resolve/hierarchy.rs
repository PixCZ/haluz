//! Supertypes and subtypes: inherited methods' return types and subtype checks.

use super::*;

impl QuerySession {
    /// Return type of `method` declared by an ancestor of `owner`, with the ancestor's type
    /// parameters replaced by the arguments given along the `extends` / `implements` chain.
    /// An ancestor with the right parameter count wins over a nearer one with another count.
    pub(super) fn inherited_return_type(
        &mut self,
        owner: &str,
        method: &str,
        arg_count: usize,
        hint: &FileFacts,
    ) -> Option<String> {
        self.inherited_walk(owner, method, arg_count, hint, true)
            .or_else(|| self.inherited_walk(owner, method, arg_count, hint, false))
    }

    pub(super) fn inherited_walk(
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
                let in_project = !self.files_declaring(&sup).is_empty() || defines(hint);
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
    pub(super) fn declares_method(&self, hint: &FileFacts, ty: &str, method: &str) -> bool {
        let ci = hint.lang.is_case_insensitive();
        std::iter::once(hint)
            .flat_map(|f| &f.symbols)
            .chain(self.named_members(method).map(|(_, s)| s))
            .any(|s| {
                eq_name(&s.name, method, ci)
                    && s.owner_type.as_deref().is_some_and(|o| eq_name(o, ty, ci))
            })
    }

    /// `base.M()`: the nearest class from `sup` up that declares `method` (an override keeps the
    /// call exact), else `sup` itself.
    pub(super) fn nearest_declaring(
        &mut self,
        sup: &str,
        method: &str,
        hint: &FileFacts,
    ) -> String {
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
                .flat_map(|f| &f.types)
                .chain(self.named_type_defs(&ty).into_iter().map(|(_, t)| t))
                .find(|t| eq_name(&t.name, &ty, ci) && t.kind == TypeKind::Class)
                .and_then(|t| t.supertypes.first())
                .filter(|b| {
                    !std::iter::once(hint)
                        .flat_map(|f| &f.types)
                        .chain(self.named_type_defs(b).into_iter().map(|(_, t)| t))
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

    /// The types below the listed subtypes of a queried type (`class T implements Leaf`, where
    /// `interface Leaf extends Asked`), whose own line does not name it. Go satisfies interfaces
    /// by methods, and a Rust type has an `impl` of each trait.
    pub(super) fn add_indirect_subtypes(
        &mut self,
        usages: &mut Vec<MatchedCall>,
    ) -> Result<(), String> {
        const DEPTH: usize = 8;
        const NAMES: usize = 200;
        let followed = |f: &FileFacts| !matches!(f.lang, LangId::Go | LangId::Rust);
        let (mut level, langs): (Vec<String>, Vec<LangId>) = (usages.iter())
            .filter(|u| u.reason == "implements")
            .filter_map(|u| Some((u, self.files.get(&u.path).filter(|f| followed(f))?)))
            .map(|(u, f)| (u.enclosing.clone(), twins::family(f.lang)))
            .unzip();
        // A Scala trait has no subtype in JavaScript.
        let ex: Vec<&str> = (crate::lang::all_languages().iter())
            .filter(|l| langs.contains(&twins::family(l.id)))
            .flat_map(|l| l.extensions.iter().copied())
            .collect();
        let mut seen: HashSet<(PathBuf, usize)> =
            usages.iter().map(|u| (u.path.clone(), u.line)).collect();
        let mut names: HashSet<String> = HashSet::new();
        for depth in 0.. {
            level.retain(|n| names.insert(n.clone()));
            self.subtypes_cut |= level.len() > NAMES || depth == DEPTH && !level.is_empty();
            level.truncate(NAMES);
            if level.is_empty() || depth == DEPTH {
                break;
            }
            // `\b` knows ASCII only here.
            let word = |n: &String| match n.is_ascii() {
                true => format!(r"\b{}\b", regex_escape(n)),
                false => regex_escape(n),
            };
            let alt: Vec<String> = level.iter().map(word).collect();
            let alt = alt.join("|");
            // The line naming a supertype has the declaration's keyword, starts with what ends a
            // header (`: Mid`, `) : Mid(y)`), or is one of a list (`implements A,` over `B {`).
            let kw = "class|interface|struct|record|enum|trait|type|object|module|protocol|\
                      extension|actor|mixin|extends|implements|with|Inherits|Implements";
            let pat = format!(
                r"(?m-u)^[^\n]*\b(?:{kw})\b[^\n]*(?:{alt})|^\s*[):,][^\n]*(?:{alt})|^\s*(?:{alt})(?:[^\n;=()]*|[^\n;=]*[,{{]\s*)$"
            );
            let scan = find_candidate_files(&self.root, &pat, &ex, MAX_SYMBOL_ONLY_PARSE)?;
            self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
            self.load_files_parallel(&scan.files);
            let mut next = Vec::new();
            for f in scan.files.iter().filter_map(|p| self.files.get(p)) {
                let ci = f.lang.is_case_insensitive();
                let src = self.sources.get(&f.path).map_or("", String::as_str);
                for td in f.types.iter().filter(|_| followed(f)) {
                    let Some(via) = (td.supertypes.iter().map(|s| normalize_type_name(s)))
                        .find_map(|s| level.iter().find(|n| eq_name(n, &s, ci)))
                    else {
                        continue;
                    };
                    let end = td.span.end_line.min(td.span.start_line + 8);
                    let line = find_token_line_in_span(src, td.span.start_line, end, &[via], ci)
                        .unwrap_or(td.span.start_line);
                    if eq_name(&td.name, via, ci) {
                        continue;
                    }
                    next.push(td.name.clone());
                    if !seen.insert((f.path.clone(), line)) {
                        continue;
                    }
                    let several = self.twin_homes(via, Some(f)).is_some();
                    usages.push(MatchedCall {
                        path: f.path.clone(),
                        line,
                        enclosing: td.name.clone(),
                        confidence: match several {
                            true => Confidence::Probable,
                            false => Confidence::Hierarchy,
                        },
                        reason: format!("implements via {via}"),
                        snippet: line_snippet_1based(src, line),
                        sort_rank: 1,
                        arity: None,
                    });
                }
            }
            level = next;
        }
        Ok(())
    }

    /// Whether `actual` extends or implements `exp` through types the repo declares.
    pub(super) fn is_subtype_of(&self, actual: &str, exp: &str) -> bool {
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
            for (_, td) in self.named_type_defs(&t) {
                if td.name == t {
                    stack.extend(td.supertypes.iter().map(|s| normalize_type_name(s)));
                }
            }
        }
        false
    }

    /// A mismatch that cannot be judged: one of the types is declared nowhere in the repo and
    /// neither is a plain value type (`String`, `int`), which overloads are told apart by.
    pub(super) fn is_unrelated_unknown(&self, actual: &str, exp: &str) -> bool {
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
}
