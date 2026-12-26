//! Type inference: the type of a call's receiver, of a local, a field or a call's result.

use super::*;

impl QuerySession {
    /// The type of a receiver; `None` too for one of several classes (Python `x: A | B`), which
    /// [`QuerySession::union_sites`] tells apart.
    pub(super) fn resolve_receiver_type(
        &mut self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        depth: u8,
    ) -> Option<(String, String)> {
        self.receiver_type_or_union(facts, call, recv, depth)
            .filter(|(ty, _)| !ty.contains(UNION))
    }

    /// Python, PHP: `x.m()` with `x: A | B`: the site read once per class, and the union; empty
    /// for any other receiver.
    pub(super) fn union_sites(
        &mut self,
        facts: &FileFacts,
        site: &CallSite,
    ) -> (Vec<CallSite>, String) {
        let union = (site.receiver.as_ref())
            .filter(|_| matches!(facts.lang, LangId::Python | LangId::Php))
            .and_then(|recv| self.receiver_type_or_union(facts, site, recv, 0))
            .map(|(ty, _)| ty)
            .filter(|ty| ty.contains(UNION))
            .unwrap_or_default();
        let sites = (union.split(UNION).filter(|m| !m.is_empty()))
            .map(|m| CallSite {
                receiver: Some(ReceiverExpr::Cast(m.to_string())),
                ..site.clone()
            })
            .collect();
        (sites, union)
    }

    fn receiver_type_or_union(
        &mut self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        depth: u8,
    ) -> Option<(String, String)> {
        let file_path = facts.path.as_path();
        if names::typed(facts) {
            let found = self.rule_type(facts, call, recv);
            // Rust's `io::stdin()`, `FLAGS.iter()`, Go's `fmt.Errorf()`: a module or a constant the
            // rules know no type of is still named.
            let named = matches!(facts.lang, LangId::Rust | LangId::Go | LangId::Dart)
                && matches!(recv, ReceiverExpr::Ident(n) if !n.contains(char::is_lowercase)
                    || facts.imports.iter().any(|i| i.local_name == *n));
            if found.is_some() || !named {
                return found;
            }
        }
        if self.too_deep(depth) {
            return None;
        }
        // shortcut: a 64-bit hash stands for the key (the receiver tree can be thousands of links
        // long); a collision would reuse another receiver's type, at odds of about n^2 / 2^64.
        let key = {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            (
                file_path,
                call.byte_offset,
                call.enclosing_symbol,
                &call.enclosing_type,
            )
                .hash(&mut h);
            (&call.callee_name, recv).hash(&mut h);
            h.finish()
        };
        if let Some((hit, from, blind)) = self.receiver_memo.get(&key)
            && *from <= depth
        {
            self.blind_hits += usize::from(*blind);
            return hit.clone();
        }
        if self.resolve_budget == 0 {
            return None;
        }
        self.resolve_budget -= 1;
        // A long chain is resolved from its innermost link out, each link answered by the memo
        // of the one inside it: recursing from the outer end alone would stop at
        // `MAX_RESOLVE_DEPTH`, a dozen links in, and as deep on the stack.
        if !self.warming {
            let spine = receiver_spine(call, recv);
            if spine.len() > 4 {
                self.warming = true;
                for (ctx, inner) in spine.iter().rev() {
                    self.resolve_receiver_type(facts, ctx, inner, depth);
                }
                self.warming = false;
            }
        }
        let (cutoffs, blind_hits) = (self.depth_cutoffs, self.blind_hits);
        let found = (self.resolve_receiver_type_uncached(facts, call, recv, depth))
            .map(|(ty, how)| (self.unaliased(facts, call, recv, ty), how));
        let from = if self.depth_cutoffs == cutoffs {
            0
        } else {
            depth
        };
        let blind = self.blind_hits > blind_hits;
        self.receiver_memo.insert(key, (found.clone(), from, blind));
        found
    }

    pub(super) fn resolve_receiver_type_uncached(
        &mut self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        depth: u8,
    ) -> Option<(String, String)> {
        let file_path = facts.path.as_path();
        match recv {
            // `*w` of an owned value is what its `deref` gives, not `w`'s type.
            ReceiverExpr::Star(_, at) if facts.generics.rust_star.contains(&(*at, true)) => None,
            ReceiverExpr::RustCall { call: inner, .. } | ReceiverExpr::Star(inner, _) => {
                self.resolve_receiver_type_uncached(facts, call, inner, depth)
            }
            ReceiverExpr::This => {
                if let Some(ty) = self.scala_anonymous(facts, call) {
                    return Some((ty, "this/self".to_string()));
                }
                if let Some(ty) = self.self_typed(facts, call) {
                    return Some((ty, "self type".to_string()));
                }
                if let Some(object) = self.scala_opened(facts, call) {
                    return Some((object, "import".to_string()));
                }
                let inner = call.enclosing_type.as_ref()?;
                let owner = outer_declaring(facts, inner, &call.callee_name)
                    .unwrap_or_else(|| inner.clone());
                let owner = self.pin(facts, &owner.clone(), owner, Some(call.byte_offset));
                Some((owner, "this/self".to_string()))
            }
            ReceiverExpr::Constructed(t) => {
                let resolved = self.pin(
                    facts,
                    t,
                    resolve_import_alias(facts, t),
                    written_at(facts, call.byte_offset),
                );
                Some((resolved, "new".to_string()))
            }
            ReceiverExpr::Cast(t) => {
                let resolved = self.pin(
                    facts,
                    t,
                    resolve_import_alias(facts, &normalize_type_name(t)),
                    written_at(facts, call.byte_offset),
                );
                Some((resolved, "cast".to_string()))
            }
            ReceiverExpr::Field(base, field) => {
                let (ty, _) =
                    self.resolve_receiver_type(facts, call, base, depth + 1)?;
                let ty = self.resolve_field_type(&ty, field, file_path)?;
                Some((ty, format!("field .{field}")))
            }
            ReceiverExpr::Element(inner) if facts.lang == LangId::Scala => {
                let raw = self.scala_written(call.scope(facts), inner, depth + 1)?;
                let (of, arg) = raw.trim().strip_suffix(']')?.split_once('[')?;
                let tr = TypeRef::from_raw(arg);
                // A type of the repo may pass its functions anything, and an element may be no
                // type's name: `Option[Hook]`, `A with B`, a type parameter, an alias.
                if self.in_repo(facts, &normalize_type_name(of))
                    || tr.unwrapped.is_some()
                    || !self.in_repo(facts, &tr.base)
                {
                    return None;
                }
                Some((self.pinned_type(facts, &tr, None), "element".to_string()))
            }
            ReceiverExpr::Element(inner) => {
                let declared = |this: &Self, r: &ReceiverExpr| {
                    this.receiver_declared_type(call.scope(facts), r)
                };
                // Swift: a type of the repository holds what it says, not its type argument.
                let own = facts.lang == LangId::Swift
                    && declared(self, inner).is_some_and(|raw| {
                        !raw.starts_with('[') && self.in_repo(facts, &TypeRef::from_raw(&raw).base)
                    });
                // A dictionary yields its value type, a collection its element.
                if let Some(raw) = declared(self, recv).filter(|_| !own) {
                    if facts.lang == LangId::Swift && raw.ends_with(".Type") {
                        return None;
                    }
                    return Some((
                        self.pinned_type(facts, &TypeRef::from_raw(&raw), None),
                        "element".to_string(),
                    ));
                }
                // A declared non-collection type may have its own indexer (`Cell this[int]`);
                // shortcut: the argument count is assumed to be 1. An undeclared receiver is
                // skipped: its resolved type may be a collection's element, not the collection.
                if declared(self, inner).is_some()
                    && let Some(ret) = self.resolve_call_return_type(call.scope(facts), Some(inner), "this", 1, depth + 1)
                {
                    return Some((ret, "indexer".to_string()));
                }
                if facts.lang == LangId::Swift {
                    return None;
                }
                self.resolve_receiver_type(facts, call, inner, depth + 1)
            }
            ReceiverExpr::Either(on, around) if facts.lang == LangId::Kotlin => {
                self.kotlin_implicit_type(facts, call, (on, around), depth)
            }
            ReceiverExpr::Either(..)
            | ReceiverExpr::Implicit
            // Only of languages the rules type.
            | ReceiverExpr::Lookup { .. }
            | ReceiverExpr::Unknown => None,
            ReceiverExpr::Ident(name) => {
                if let Some(found) = self.scala_named_self(facts, call, name) {
                    return Some(found);
                }
                let (ty, how) = self.resolve_ident_type(call.scope(facts), name, depth)?;
                if how == "this/self"
                    && let Some(ty) = self.self_typed(facts, call)
                {
                    return Some((ty, "self type".to_string()));
                }
                if how == "super" && !call.callee_name.is_empty() {
                    return Some((self.nearest_declaring(&ty, &call.callee_name, facts), how));
                }
                // A field typed by a type parameter of a generic base (`T Sut` of `TestBase<T>`).
                if is_type_param(&ty)
                    && let Some(raw) = self.receiver_declared_type(call.scope(facts), recv)
                    && let found = self.pinned_type(facts, &TypeRef::from_raw(&raw), None)
                    && !is_type_param(&found)
                {
                    return Some((found, how));
                }
                Some((ty, how))
            }
            ReceiverExpr::FieldChain(parts) => {
                // `dict.Values` / `dict.Keys`: only the declared type keeps the type arguments.
                if matches!(parts.last().map(String::as_str), Some("Keys" | "Values"))
                    && let Some(raw) = self.receiver_declared_type(call.scope(facts), recv)
                {
                    let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                    return Some((ty, format!("field .{}", parts[parts.len() - 1])));
                }
                if parts.is_empty() {
                    return None;
                }
                let (mut cur_type, mut how) = if parts[0] == "this" {
                    let t = call.enclosing_type.as_ref()?.clone();
                    (t, "this".to_string())
                } else {
                    self.resolve_ident_type(call.scope(facts), &parts[0], depth)?
                };
                let mut declared: Option<(usize, String)> = None;
                for (i, field) in parts.iter().enumerate().skip(1) {
                    cur_type = match self.resolve_field_type(&cur_type, field, file_path) {
                        Some(t) => t,
                        // `Outer.Inner.m()`: a nested type named through its enclosing one
                        // (`Outer.INSTANCE` is a field).
                        None if how == "static"
                            && starts_uppercase(field)
                            && field.contains(char::is_lowercase) =>
                        {
                            // `Ship.Invoice.Parse()`: the qualifier picks the twin.
                            cur_type = self.pin(
                                facts,
                                &parts[..=i].join("."),
                                field.clone(),
                                Some(call.byte_offset),
                            );
                            continue;
                        }
                        None => return None,
                    };
                    // `sutProvider.Sut` of a `SutProvider<CipherService>`: the type argument. The
                    // declared type of the previous prefix, when known, is extended by one member
                    // rather than the whole prefix walked again.
                    if is_type_param(&cur_type) {
                        let raw = match declared.take() {
                            Some((j, prev)) if j + 1 == i => self.member_raw(facts, &prev, field),
                            _ => self.receiver_declared_type(call.scope(facts), &ReceiverExpr::FieldChain(parts[..=i].to_vec())),
                        };
                        if let Some(raw) = raw {
                            cur_type = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                            declared = Some((i, raw));
                        }
                    }
                    how = format!("field .{field}");
                }
                Some((cur_type, how))
            }
            ReceiverExpr::CallChain {
                receiver,
                method,
                arg_count,
            } => {
                let at = call.scope(facts);
                let mut ret = self.resolve_call_return_type(at, receiver.as_deref(), method, *arg_count, depth + 1);
                if ret.is_none() && facts.lang == LangId::Scala {
                    if starts_uppercase(method) {
                        ret = self.scala_applied(facts, method);
                        // `x.Plain(1)`: another `Plain` may be the one of `x`.
                        self.blind_hits += usize::from(ret.is_some() && receiver.is_some());
                    } else if receiver.is_none() && *arg_count == 1 {
                        // `xs(0)`
                        let of = ReceiverExpr::Element(Arc::new(ReceiverExpr::Ident(method.clone())));
                        return self.resolve_receiver_type(facts, call, &of, depth + 1);
                    }
                }
                Some((ret?, format!("inferred via {method}()")))
            }
        }
    }

    /// Scala: the `R` of the `new R { .. }` around `call` whose member a call on `this` names.
    fn scala_anonymous(&mut self, facts: &FileFacts, call: &CallSite) -> Option<String> {
        let holds = |s: &Span| (s.start_byte..s.end_byte).contains(&call.byte_offset);
        let types = facts.types.iter().map(|t| &t.span);
        let around = types.filter(|s| holds(s)).map(|s| s.start_byte).max();
        let mut found: Vec<&(Span, String)> = (facts.anonymous.iter())
            .filter(|(s, _)| holds(s) && around.is_none_or(|t| t < s.start_byte))
            .collect();
        found.sort_by_key(|(s, _)| std::cmp::Reverse(s.start_byte));
        for (span, of) in found {
            // One it declares itself is listed as the outer type's.
            let own = |s: &SymbolDef| {
                s.name == call.callee_name
                    && span.start_byte <= s.span.start_byte
                    && s.span.end_byte <= span.end_byte
            };
            if facts.symbols.iter().any(own) {
                return None;
            }
            if self.has_member(facts, of, &call.callee_name) {
                return Some(self.pinned_name(facts, of));
            }
        }
        None
    }

    /// Scala: the type of `outer` in a class that starts with `outer: Issues =>` or `outer =>`.
    fn scala_named_self(
        &mut self,
        facts: &FileFacts,
        call: &CallSite,
        name: &str,
    ) -> Option<(String, String)> {
        let at = call.byte_offset;
        let of = (facts.types.iter())
            .filter(|t| t.self_name.as_deref() == Some(name))
            .filter(|t| (t.span.start_byte..t.span.end_byte).contains(&at))
            .max_by_key(|t| t.span.start_byte)?;
        let site = CallSite::new(&call.callee_name, None, None, 0, of.span.start_byte);
        Some(match self.self_typed(facts, &site) {
            Some(ty) => (ty, "self type".to_string()),
            None => (self.pinned_name(facts, &of.name), "this/self".to_string()),
        })
    }

    /// Scala: the type of `self: Issues with Other =>` that has the member a call on `this` names,
    /// unless a class around the call declares it closer.
    fn self_typed(&mut self, facts: &FileFacts, call: &CallSite) -> Option<String> {
        let mut around: Vec<(&Span, &str, &[String])> = (facts.types.iter())
            .map(|t| (&t.span, t.name.as_str(), &t.self_types[..]))
            .chain((facts.anonymous.iter()).map(|(span, of)| (span, of.as_str(), &[][..])))
            .filter(|(span, ..)| (span.start_byte..span.end_byte).contains(&call.byte_offset))
            .collect();
        let sym = call.enclosing_symbol.and_then(|i| facts.symbols.get(i));
        if around.iter().all(|(.., own)| own.is_empty())
            || sym.is_some_and(|s| {
                find_visible_local(&s.locals, &call.callee_name, call.byte_offset, false).is_some()
                    || s.params.iter().any(|p| p.name == call.callee_name)
            })
        {
            return None;
        }
        around.sort_by_key(|(span, ..)| span.end_byte - span.start_byte);
        for (_, name, self_types) in around {
            if self.has_member(facts, name, &call.callee_name) {
                return None;
            }
            for of in self_types {
                if self.has_member(facts, of, &call.callee_name) {
                    return Some(self.pinned_name(facts, of));
                }
            }
        }
        None
    }

    /// Scala: `Registry()` is a `Registry` where every `apply` the repo writes for it returns one,
    /// or where there is none (a case class).
    fn scala_applied(&mut self, facts: &FileFacts, name: &str) -> Option<String> {
        if self.in_repo(facts, name) && !self.has_member(facts, name, "apply") {
            // `object LibF extends LibFactory[Other]`: a library's `apply` may make another type.
            let defs = self.named_type_defs(name);
            let supers = defs.iter().flat_map(|(_, t)| t.supertypes.clone());
            let supers: HashSet<String> = supers.collect();
            let library = supers.iter().any(|s| !self.in_repo(facts, s));
            self.blind_hits += usize::from(library);
            return Some(self.pinned_name(facts, name));
        }
        let made: Vec<_> = (self.named_members("apply"))
            .filter(|(_, s)| s.owner_type.as_deref() == Some(name))
            .map(|(_, s)| s.return_type.as_ref().is_some_and(|t| t.base == name))
            .collect();
        (made.contains(&true) && !made.contains(&false)).then(|| self.pinned_name(facts, name))
    }

    /// Whether the repo declares a type `ty`; loads its files.
    pub(super) fn in_repo(&mut self, facts: &FileFacts, ty: &str) -> bool {
        let files = self.files_for_type(ty, facts);
        self.load_files_parallel(&files);
        !self.named_type_defs(ty).is_empty()
    }

    /// Whether the repo's type `ty` declares or inherits `member`.
    fn has_member(&mut self, facts: &FileFacts, ty: &str, member: &str) -> bool {
        self.in_repo(facts, ty);
        let owners: HashSet<String> = std::iter::once(facts)
            .flat_map(|f| &f.symbols)
            .chain(self.named_members(member).map(|(_, s)| s))
            .filter(|s| s.name == member)
            .filter_map(|s| s.owner_type.clone())
            .collect();
        (owners.iter()).any(|o| self.is_subtype_of(ty, o))
    }

    /// Scala: the type of `recv` as its declaration writes it (`Seq[Hook]`), through members
    /// without parentheses and the calls that keep the elements.
    fn scala_written(&mut self, at: Scope<'_>, recv: &ReceiverExpr, depth: u8) -> Option<String> {
        let facts = at.facts;
        if self.too_deep(depth) {
            return None;
        }
        if let Some(raw) = self.receiver_declared_type(at, recv) {
            return Some(raw);
        }
        let before;
        // `xs(0)` of an `xs: List[List[P]]`
        if let ReceiverExpr::CallChain {
            receiver: None,
            method,
            arg_count: 1,
        } = recv
            && let Some(raw) = self.receiver_declared_type(at, &ReceiverExpr::Ident(method.clone()))
        {
            let (_, arg) = raw.trim().strip_suffix(']')?.split_once('[')?;
            return (split_top_level(arg, ',').len() == 1).then(|| arg.to_string());
        }
        let called = matches!(recv, ReceiverExpr::CallChain { arg_count: 1.., .. });
        let (of, member) = match recv {
            ReceiverExpr::Ident(n) => (&ReceiverExpr::This, n),
            ReceiverExpr::FieldChain(parts) => {
                let (last, rest) = parts.split_last()?;
                before = match rest {
                    [one] => ReceiverExpr::Ident(one.clone()),
                    _ => ReceiverExpr::FieldChain(rest.to_vec()),
                };
                (&before, last)
            }
            ReceiverExpr::Field(of, member) => (&**of, member),
            ReceiverExpr::CallChain {
                receiver, method, ..
            } => (receiver.as_deref().unwrap_or(&ReceiverExpr::This), method),
            _ => return None,
        };
        let sym = at.sym.and_then(|i| facts.symbols.get(i));
        if matches!(of, ReceiverExpr::This)
            && sym.is_some_and(|s| find_visible_local(&s.locals, member, at.byte, false).is_some())
        {
            return None;
        }
        if SCALA_KEEPS_ELEMENTS.contains(&member.as_str()) {
            return self.scala_written(at, of, depth + 1);
        }
        let site = CallSite::new(member, at.owner, at.sym, 0, at.byte);
        let (ty, _) = self.resolve_receiver_type(facts, &site, of, depth + 1)?;
        let ty = normalize_type_name(&ty);
        self.in_repo(facts, &ty);
        // `groups(0)` of a `def groups: Seq[Seq[Hook]]` is an element of what it returns.
        let field = (!called).then(|| self.member_raw(facts, &ty, member));
        field.flatten().or_else(|| {
            std::iter::once(facts)
                .flat_map(|f| &f.symbols)
                .chain(self.named_members(member).map(|(_, s)| s))
                .filter(|s| s.name == *member && s.owner_type.as_deref() == Some(ty.as_str()))
                .filter(|s| !called || !s.params.is_empty())
                .find_map(|s| s.return_type.as_ref())
                .map(|t| t.raw.clone())
        })
    }

    /// The repo type `name` denotes in `from`: declared there, or imported from the repo file
    /// that declares it, directly or through barrels that re-export it (`export * from`). The
    /// import is relative, or a path alias (`@core/user.service`, `@core`, tsconfig `paths`)
    /// whose segments after the alias root end a repo file's or directory's path. `None` for a
    /// package's type, even when the repo has a same-named one elsewhere.
    pub(super) fn repo_class(&mut self, name: &str, from: &FileFacts) -> Option<String> {
        if from.types.iter().any(|t| t.name == name) {
            return Some(name.to_string());
        }
        let imp = from.imports.iter().find(|i| i.local_name == name)?;
        let orig = imp.original_name.clone();
        (!self.repo_class_files(name, from).is_empty()).then_some(orig)
    }

    /// The repo files declaring the type `name` denotes in `from` (see [`Self::repo_class`]).
    pub(super) fn repo_class_files(&mut self, name: &str, from: &FileFacts) -> Vec<PathBuf> {
        if from.types.iter().any(|t| t.name == name) {
            return vec![from.path.clone()];
        }
        let Some(imp) = from.imports.iter().find(|i| i.local_name == name) else {
            return Vec::new();
        };
        let module = imp.module_path.trim_matches(['"', '\'', '`']);
        let orig = imp.original_name.clone();
        let mut files = if module.starts_with('.') {
            self.imported_files(&from.path, from.lang, imp)
        } else {
            // The alias root (`@core`, `~`, `#app`) is no directory: the rest names the path;
            // a bare root names its own directory. Only the last two segments are matched,
            // since tsconfig `paths` may map the root onto deeper directories.
            let segs: Vec<&str> = module.split('/').filter(|s| !s.is_empty()).collect();
            let rest = match segs.split_first() {
                Some((root, rest)) if root.starts_with(['@', '~', '#']) && !rest.is_empty() => {
                    rest[rest.len().saturating_sub(2)..].join("/")
                }
                Some((root, [])) => root.trim_start_matches(['@', '~', '#']).to_string(),
                _ => segs[segs.len().saturating_sub(2)..].join("/"),
            };
            let tail = format!("/{rest}");
            let mut named = self.files_named(&orig);
            named.extend(self.files_named("index"));
            named.extend(self.files.keys().cloned());
            named
                .into_iter()
                .filter(|p| {
                    let bare = p.with_extension("");
                    let bare = bare.to_string_lossy().replace('\\', "/");
                    bare.ends_with(&tail) || bare.contains(&format!("{tail}/"))
                })
                .collect()
        };
        files.sort();
        files.dedup();
        files.truncate(MAX_HELPER_FILES);
        self.load_files_parallel(&files);
        let reached = self.load_reexports(&files, &orig);
        reached
            .into_iter()
            .filter(|p| {
                self.files
                    .get(p)
                    .is_some_and(|f| f.types.iter().any(|t| t.name == orig))
            })
            .collect()
    }

    /// The type of the module-level binding `imp` brings in, in the file that declares it
    /// (through barrels that re-export it).
    pub(super) fn imported_value_type(
        &mut self,
        facts: &FileFacts,
        imp: &Import,
        depth: u8,
    ) -> Option<(String, String)> {
        let files = self.imported_files(&facts.path, names::code_lang(facts.lang), imp);
        self.load_files_parallel(&files);
        let mut reached: Vec<PathBuf> = self
            .load_reexports(&files, &imp.original_name)
            .into_iter()
            .collect();
        reached.sort();
        for p in reached {
            let Some(other) = self.files.get(&p) else {
                continue;
            };
            let ci = other.lang.is_case_insensitive();
            // Visible at the end of its file: a module-level binding.
            let end = self.sources.get(&p).map_or(0, String::len);
            // A default import (its local name is all the IR keeps) of `export default new X()`;
            // a named import of a file without that binding would not compile.
            let declared = |n: &str| {
                other.symbols.iter().any(|s| s.name == n) || other.types.iter().any(|t| t.name == n)
            };
            let Some(b) = other.top_local(&imp.original_name, end, ci).or_else(|| {
                (imp.original_name == imp.local_name && !declared(&imp.original_name))
                    .then(|| other.top_local("default", end, ci))?
            }) else {
                continue;
            };
            let (source, decl) = (b.source.clone(), b.decl_byte);
            let other = other.clone();
            let found =
                self.resolve_type_source(Scope::new(&other, None, None, decl), &source, depth + 1);
            if let Some((ty, _)) = found {
                return Some((ty, "import".to_string()));
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_ident_type(
        &mut self,
        at: Scope<'_>,
        name: &str,
        depth: u8,
    ) -> Option<(String, String)> {
        let facts = at.facts;
        if self.too_deep(depth) {
            return None;
        }
        let ci = facts.lang.is_case_insensitive();
        if name.eq_ignore_ascii_case("this") || name.eq_ignore_ascii_case("self") {
            return at.owner.map(|t| (t.to_string(), "this/self".to_string()));
        }
        // `super.m()`, VB `MyBase.M()`: the base class, the first supertype the
        // class names.
        if name == "super"
            || (facts.lang == LangId::VisualBasic && name.eq_ignore_ascii_case("MyBase"))
        {
            let sup = facts
                .types
                .iter()
                .find(|t| Some(t.name.as_str()) == at.owner)?
                .supertypes
                .first()?;
            return Some((self.pinned_name(facts, sup), "super".to_string()));
        }

        if let Some(sym_idx) = at.sym
            && let Some(sym) = facts.symbols.get(sym_idx)
        {
            // 1. Local bindings (prefer latest visible binding before `byte_offset`).
            if let Some((chosen, branches)) = local_with_branches(&sym.locals, name, at.byte, ci) {
                return self.resolve_local(at, chosen, &branches, depth);
            }

            // 2. Method/function parameters.
            for param in &sym.params {
                if eq_name(&param.name, name, ci)
                    && let Some(tr) = &param.type_ref
                {
                    return Some((
                        self.pinned_type(facts, tr, written_at(facts, at.byte)),
                        "param".to_string(),
                    ));
                }
            }
        }

        // 3. Fields on enclosing type (and supertypes).
        let bare_fields = !facts.lang.fields_need_receiver();
        if bare_fields
            && let Some(owner) = at.owner
            && let Some(field_ty) = self.resolve_field_type(owner, name, &facts.path)
        {
            return Some((field_ty, "field".to_string()));
        }
        // A local or parameter of an enclosing function, captured by a method of an anonymous
        // class (`new TypeAdapter<T>() { void write(..) { delegate.write(..); } }`).
        let mut outer = at.sym.and_then(|i| enclosing_function(facts, i));
        while let Some(o) = outer {
            let sym = &facts.symbols[o];
            if let Some((chosen, branches)) = local_with_branches(&sym.locals, name, at.byte, ci) {
                return self.resolve_local(
                    Scope::new(facts, Some(o), sym.owner_type.as_deref(), 0),
                    chosen,
                    &branches,
                    depth,
                );
            }
            if let Some(tr) = sym
                .params
                .iter()
                .find(|p| eq_name(&p.name, name, ci))
                .and_then(|p| p.type_ref.as_ref())
            {
                return Some((
                    self.pinned_type(facts, tr, written_at(facts, at.byte)),
                    "param".to_string(),
                ));
            }
            outer = enclosing_function(facts, o);
        }
        // A field of an enclosing class is in scope in a nested one (a JUnit `@Nested` class).
        if bare_fields && let Some(inner) = at.owner {
            for outer in lexical_outers(facts, inner) {
                if let Some(field_ty) = self.resolve_field_type(&outer, name, &facts.path) {
                    return Some((field_ty, "field".to_string()));
                }
            }
        }

        // Module-level variables are visible inside functions after their own locals, params
        // and fields; a same-named parameter hides them even when its type is unknown.
        let param_shadows = at
            .sym
            .and_then(|i| facts.symbols.get(i))
            .is_some_and(|sym| {
                // A destructured parameter's name is its pattern text (`{ o }`, `[a, o]`).
                sym.params.iter().any(|p| {
                    p.name
                        .split(|c: char| !is_ident_dollar(c))
                        .any(|t| eq_name(t, name, ci))
                })
            });
        if !param_shadows
            && let Some(binding) = facts.top_local(name, at.byte, ci)
            && let Some(found) = self.resolve_type_source(
                Scope {
                    byte: binding.decl_byte,
                    ..at
                },
                &binding.source,
                depth + 1,
            )
        {
            return Some(found);
        }

        // An imported module-level value (`import { repo } from './repo'` of
        // `export const repo = new Repo()`): its type where it is declared.
        if facts.lang == LangId::Python
            && name.starts_with(char::is_lowercase)
            && let Some(imp) = facts.imports.iter().find(|i| i.local_name == name)
            && let Some(found) = self.imported_value_type(facts, imp, depth)
        {
            return Some(found);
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
            let pinned = self.pin(facts, name, unaliased, Some(at.byte));
            return Some((pinned, "static".to_string()));
        }

        None
    }

    /// A local's type from its visible binding and the branch reassignments that may follow it
    /// (see [`local_with_branches`]): a type only when all of them agree. A `null` binding says
    /// nothing when values come after it (`let found = None; .. found = Some(it)`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_local(
        &mut self,
        at: Scope<'_>,
        chosen: Option<&LocalBinding>,
        branches: &[&LocalBinding],
        depth: u8,
    ) -> Option<(String, String)> {
        let null = |b: &&LocalBinding| match &b.source {
            TypeSource::Branch(s) => s.is_null(),
            s => s.is_null(),
        };
        let mut values: Vec<&LocalBinding> =
            chosen.into_iter().chain(branches.iter().copied()).collect();
        if values.iter().any(|b| !null(b)) {
            values.retain(|b| !null(b));
        }
        let mut found: Option<(String, String)> = None;
        for b in values {
            let (ty, how) = self.resolve_type_source(
                Scope {
                    byte: b.decl_byte,
                    ..at
                },
                &b.source,
                depth + 1,
            )?;
            match &found {
                // Same-named twins disagree as well.
                Some((t, _))
                    if normalize_type_name(t) != normalize_type_name(&ty)
                        || pin_of(t).zip(pin_of(&ty)).is_some_and(|(a, b)| a != b) =>
                {
                    return None;
                }
                Some(_) => {}
                None => found = Some((ty, how)),
            }
        }
        found
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_type_source(
        &mut self,
        at: Scope<'_>,
        source: &TypeSource,
        depth: u8,
    ) -> Option<(String, String)> {
        let facts = at.facts;
        if self.too_deep(depth) {
            return None;
        }
        match source {
            TypeSource::Explicit(tr) | TypeSource::Promoted(tr) => Some((
                self.pinned_type(facts, tr, written_at(facts, at.byte)),
                "local".to_string(),
            )),
            TypeSource::Constructed(t) => Some((
                self.pin(
                    facts,
                    t,
                    resolve_import_alias(facts, t),
                    written_at(facts, at.byte),
                ),
                "inferred new".to_string(),
            )),
            TypeSource::CallReturn {
                receiver,
                method,
                arg_count,
            } => {
                let ret = self.resolve_call_return_type(
                    at,
                    receiver.as_ref(),
                    method,
                    *arg_count,
                    depth + 1,
                )?;
                Some((ret, format!("inferred via {method}()")))
            }
            TypeSource::FieldAccess { receiver, field } => {
                let dummy_call = CallSite::new(String::new(), at.owner, at.sym, 0, at.byte);
                let (base_ty, _) =
                    self.resolve_receiver_type(facts, &dummy_call, receiver, depth + 1)?;
                let mut field_ty = self.resolve_field_type(&base_ty, field, &facts.path)?;
                if is_type_param(&field_ty)
                    && let Some(raw) = self
                        .receiver_declared_type(at, receiver)
                        .and_then(|raw| self.member_raw(facts, &raw, field))
                {
                    field_ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                }
                Some((field_ty, format!("inferred field .{field}")))
            }
            TypeSource::Alias(other) => self.resolve_ident_type(at, other, depth + 1),
            TypeSource::Literal(p) => Some((p.canonical_name().to_string(), "literal".to_string())),
            // Only Go's rules type a range key.
            TypeSource::Opaque | TypeSource::KeyOf(_) => None,
            TypeSource::Branch(inner) => self.resolve_type_source(at, inner, depth),
            TypeSource::OneOf(all) => {
                let mut found: Option<(String, String)> = None;
                for s in all.iter().filter(|s| !s.is_null()) {
                    let (ty, how) = self.resolve_type_source(at, s, depth + 1)?;
                    match &found {
                        Some((t, _)) if normalize_type_name(t) != normalize_type_name(&ty) => {
                            return None;
                        }
                        Some(_) => {}
                        None => found = Some((ty, how)),
                    }
                }
                found
            }
            TypeSource::FnParam { fn_type, index } => {
                // shortcut: only aliases the file itself declares are followed.
                let ci = facts.lang.is_case_insensitive();
                let tr = callback_param_via_aliases(facts, fn_type, *index, ci, 0)?;
                Some((self.pinned_type(facts, &tr, None), "param".to_string()))
            }
            // TypeScript and JavaScript are typed by the rules.
            TypeSource::Within { .. } => None,
            TypeSource::Receiver(receiver) => {
                let dummy_call = CallSite::new(String::new(), at.owner, at.sym, 0, at.byte);
                self.resolve_receiver_type(facts, &dummy_call, receiver, depth + 1)
            }
            TypeSource::ElementOf(receiver) => {
                let dummy_call = CallSite::new(String::new(), at.owner, at.sym, 0, at.byte);
                if facts.lang == LangId::Swift {
                    let (of, on_optional) = match receiver {
                        ReceiverExpr::CallChain {
                            receiver: Some(of),
                            method,
                            ..
                        } if method == "map" => (of.as_ref(), true),
                        _ => (receiver, false),
                    };
                    let raw = self.receiver_declared_type(at, of)?;
                    // `dictionary["a"]` is an optional too.
                    let looked_up = matches!(of, ReceiverExpr::Element(d)
                        if (self.receiver_declared_type(at, d)).is_none_or(|d| swift_pairs(&d)));
                    // A step over `[K: V]` gives a pair, which has no type to name.
                    if swift_pairs(&raw) || on_optional && (looked_up || raw.ends_with('?')) {
                        return None;
                    }
                    let of = ReceiverExpr::Element(Arc::new(of.clone()));
                    return self.resolve_receiver_type(facts, &dummy_call, &of, depth + 1);
                }
                if let Some(raw) = self.receiver_declared_type(at, receiver) {
                    // `foreach (var kv in dict)`: a pair whose `.Key`/`.Value` `resolve_field_type`
                    // reads.
                    if let Some((k, v)) = dictionary_args(&raw) {
                        return Some((format!("KeyValuePair<{k}, {v}>"), "element".to_string()));
                    }
                    // `var l = new List<Foo>()` resolves to `List`; its element is `Foo`.
                    let tr = if facts.lang == LangId::Python {
                        (python::union_members(&raw)
                            .into_iter()
                            .map(python::type_ref))
                        .find(|t| t.unwrapped.is_some())
                        .unwrap_or_else(|| python::type_ref(&raw))
                    } else {
                        TypeRef::from_raw(&raw)
                    };
                    if tr.unwrapped.is_some() {
                        return Some((self.pinned_type(facts, &tr, None), "element".to_string()));
                    }
                }
                // Collections unwrap to their element (`List<Storage>` -> `Storage`).
                let (ty, _) =
                    self.resolve_receiver_type(facts, &dummy_call, receiver, depth + 1)?;
                Some((ty, "element".to_string()))
            }
            TypeSource::CallbackParam {
                receiver,
                method,
                arg_count,
                arg_index,
                param_index,
            } => {
                let ty = self.resolve_declared_return_type(
                    at,
                    receiver.as_ref(),
                    method,
                    *arg_count,
                    Some((*arg_index, *param_index)),
                    depth + 1,
                )?;
                let via = if param_index.is_some() {
                    "callback"
                } else {
                    "out"
                };
                Some((ty, format!("{via} of {method}()")))
            }
        }
    }

    /// Return type of `receiver.method(...)`, plus two library-agnostic rules: a generic `T`
    /// comes from the receiver's declared type (`Repo<Storage>.find()` -> `Storage`), and
    /// collection/stream/Optional/LINQ methods that keep the element (`stream()`, `filter`,
    /// `get(0)`, `First()`) pass the receiver's element type on when no definition is found.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_call_return_type(
        &mut self,
        at: Scope<'_>,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        depth: u8,
    ) -> Option<String> {
        let facts = at.facts;
        // VB `Get(1)`, `Me.Get(1)`, `MyBase.Get(1)` in a `Repo(Of Customer)`: the own or inherited
        // method, the base's type arguments filled in, not a same-named one of another class.
        if facts.lang == LangId::VisualBasic
            && let Some(own) = at.owner
            && match receiver {
                None | Some(ReceiverExpr::This) => true,
                Some(ReceiverExpr::Ident(b)) => b.eq_ignore_ascii_case("mybase"),
                _ => false,
            }
        {
            // Loads the bases declaring it.
            self.nearest_declaring(own, method, facts);
            if let Some(raw) = self.member_raw_in(facts, own, method, Some(arg_count))
                && let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None)
                && !ty.is_empty()
                && !is_type_param(&ty)
            {
                return Some(ty);
            }
        }
        let ret = self.resolve_declared_return_type(at, receiver, method, arg_count, None, depth);
        let Some(recv) = receiver else {
            if ret.is_some() {
                return ret;
            }
            // `const make = () => new Repo(); make().save()`: a local arrow's return.
            let factory = at
                .sym
                .and_then(|i| facts.symbols.get(i))
                .and_then(|s| {
                    let name = format!("{method}()");
                    find_visible_local(&s.locals, &name, at.byte, false)
                })
                .map(|b| (b.decl_byte, b.source.clone()));
            if let Some((decl, source)) = factory {
                return self
                    .resolve_type_source(Scope { byte: decl, ..at }, &source, depth + 1)
                    .map(|(t, _)| t);
            }
            return None;
        };
        match ret {
            // A method's own `T` (`T Get<T>(..)`) is not the receiver's type argument.
            Some(t) if is_type_param(&t) && self.method_type_param(facts, method, &t).is_none() => {
                Some(
                    self.receiver_declared_type(at, recv)
                        .and_then(|raw| self.type_arg_of(facts, &raw, &t))
                        .unwrap_or(t),
                )
            }
            Some(t) => Some(t),
            // NSubstitute `repo.Received(1).Save()` (`static T Received<T>(this T x, int n)`,
            // often imported by a `global using`) is the same mock, unless the repo defines one.
            None if (facts.lang.is_cs_vb() && MOCK_IDENTITY_METHODS.contains(&method))
                || (ELEMENT_PRESERVING_METHODS.contains(&method)
                    && depth <= MAX_RESOLVE_DEPTH
                    && self.is_collection_receiver(at, recv)) =>
            {
                let dummy = CallSite::new(method, at.owner, at.sym, 0, at.byte);
                // `var l = new List<Foo>(); l.ToList()`: the element comes from the declared type.
                self.receiver_declared_type(at, recv)
                    .map(|raw| match map_value(&raw).filter(|_| method == "get") {
                        // `handlers.get(key)` on a `Map<K, V>`: the value.
                        Some(v) => TypeRef::from_raw(&format!("List<{v}>")),
                        None => TypeRef::from_raw(&raw),
                    })
                    .filter(|tr| tr.unwrapped.is_some())
                    .map(|tr| self.pinned_type(facts, &tr, None))
                    .or_else(|| {
                        self.resolve_receiver_type(facts, &dummy, recv, depth + 1)
                            .map(|(t, _)| t)
                    })
            }
            None => None,
        }
    }

    /// Whether `recv` is known to be a collection, stream, Optional or task (`List<Storage>`,
    /// `Storage[]`, or a chain of element-keeping calls on one), so an element-keeping method
    /// without a definition may pass its element type on. A repo type whose method is merely
    /// not loaded must not.
    pub(super) fn is_collection_receiver(&self, at: Scope<'_>, recv: &ReceiverExpr) -> bool {
        let facts = at.facts;
        // Element-keeping links pass the question to their receiver; walked in a loop, as a
        // fluent chain may run to thousands of links.
        let mut recv = recv;
        while let ReceiverExpr::CallChain {
            receiver, method, ..
        }
        | ReceiverExpr::Lookup {
            receiver, method, ..
        } = recv
            && ELEMENT_PRESERVING_METHODS.contains(&method.as_str())
        {
            let Some(r) = receiver.as_deref() else {
                return false;
            };
            recv = r;
        }
        match recv {
            ReceiverExpr::CallChain { method, .. } | ReceiverExpr::Lookup { method, .. } => {
                let ci = facts.lang.is_case_insensitive();
                std::iter::once(facts)
                    .chain(self.files.values())
                    .flat_map(|f| f.symbols.iter())
                    .filter(|s| eq_name(&s.name, method, ci))
                    .filter_map(|s| s.return_type.as_ref())
                    .any(|tr| is_collection(&tr.raw))
            }
            // `xs.Select(x => x.Child)`, read as `xs.Child` (`project_element`): still a
            // collection, of children.
            ReceiverExpr::Field(inner, _) if self.is_collection_receiver(at, inner) => true,
            _ => self
                .receiver_declared_type(at, recv)
                .is_some_and(|raw| is_collection(&raw)),
        }
    }

    /// Declared, unnormalized type of a variable or field receiver (`Repo<Storage>`), for its
    /// generic arguments.
    pub(super) fn receiver_declared_type(
        &self,
        at: Scope<'_>,
        recv: &ReceiverExpr,
    ) -> Option<String> {
        let facts = at.facts;
        let ci = facts.lang.is_case_insensitive();
        let field_raw = |owner: &str, field: &str| {
            std::iter::once(facts)
                .chain(self.files.values())
                .flat_map(|f| f.types.iter())
                .filter(|t| eq_name(&t.name, owner, ci))
                .flat_map(|t| t.fields.iter())
                .find(|f| eq_name(&f.name, field, ci))
                .and_then(|f| f.type_ref.as_ref())
                .map(|tr| tr.raw.clone())
        };
        let name = match recv {
            ReceiverExpr::Ident(n) => n.as_str(),
            // `this.items`, `_context.TodoItems`, `this.ctx.Orders`: follow declared field types.
            ReceiverExpr::FieldChain(parts) if parts.len() >= 2 => {
                let (first, rest) = parts.split_first()?;
                let own = facts.lang == LangId::Rust && first == "self";
                let mut raw = if own || first == "this" {
                    at.owner?.to_string()
                } else {
                    self.receiver_declared_type(at, &ReceiverExpr::Ident(first.clone()))?
                };
                for part in rest {
                    raw = match (part.as_str(), dictionary_args(&raw)) {
                        ("Keys", Some((k, _))) => format!("IEnumerable<{k}>"),
                        ("Values", Some((_, v))) => format!("IEnumerable<{v}>"),
                        _ => self.member_raw(facts, &raw, part)?,
                    };
                }
                return Some(raw);
            }
            // `n[0]`, `d["k"]`: one level of the indexed receiver's declared type.
            ReceiverExpr::Element(inner) => {
                return self
                    .receiver_declared_type(at, inner)
                    .and_then(|raw| element_raw(&raw));
            }
            // `new List<Invoice> { inv }`: the type as written.
            ReceiverExpr::Constructed(t) if !t.starts_with('<') => return Some(t.clone()),
            _ => return None,
        };
        let sym = at.sym.and_then(|i| facts.symbols.get(i));
        let declared = |this: &Self, b: &LocalBinding| match &b.source {
            TypeSource::Explicit(tr) | TypeSource::Promoted(tr) => Some(tr.raw.clone()),
            TypeSource::Constructed(t) => Some(t.clone()),
            // `var u = n[0]`; the declaration offset keeps the lookup finite.
            TypeSource::Receiver(r) => this.receiver_declared_type(
                Scope {
                    byte: b.decl_byte,
                    ..at
                },
                r,
            ),
            // `var p = GetSutProvider()`: an own method's declared return type.
            TypeSource::CallReturn {
                receiver: receiver @ (None | Some(ReceiverExpr::This)),
                method,
                ..
            } => facts
                .symbols
                .iter()
                .find(|s| {
                    // Rust and Go: a free function of the file too (`let l = two()`).
                    let free = facts.lang.is_rust_go()
                        && s.owner_type.is_none()
                        && receiver.is_none()
                        && s.kind != SymbolKind::Test;
                    eq_name(&s.name, method, ci)
                        && (s.owner_type.is_some() || free)
                        && (s.owner_type.as_deref() == at.owner || free)
                })
                .and_then(|s| s.return_type.as_ref())
                .map(|tr| tr.raw.clone()),
            // `var s = provider.Sut`: the member's type, the receiver's type arguments filled in.
            TypeSource::FieldAccess { receiver, field } => this
                .receiver_declared_type(
                    Scope {
                        byte: b.decl_byte,
                        ..at
                    },
                    receiver,
                )
                .and_then(|raw| this.member_raw(facts, &raw, field)),
            _ => None,
        };
        if let Some((b, branches)) =
            sym.and_then(|s| local_with_branches(&s.locals, name, at.byte, ci))
        {
            return b
                .filter(|_| branches.is_empty())
                .and_then(|b| declared(self, b));
        }
        if let Some(sym) = sym
            && let Some(p) = sym.params.iter().find(|p| eq_name(&p.name, name, ci))
        {
            return p.type_ref.as_ref().map(|tr| tr.raw.clone());
        }
        if !facts.lang.fields_need_receiver()
            && let Some(raw) = field_raw(at.owner.unwrap_or_default(), name)
                .or_else(|| self.member_raw(facts, at.owner?, name))
        {
            return Some(raw);
        }
        let mut outer = at.sym.and_then(|i| enclosing_function(facts, i));
        while let Some(o) = outer {
            let sym = &facts.symbols[o];
            if find_visible_local(&sym.locals, name, at.byte, ci).is_some() {
                return self.receiver_declared_type(
                    Scope::new(facts, Some(o), sym.owner_type.as_deref(), at.byte),
                    recv,
                );
            }
            if let Some(p) = sym.params.iter().find(|p| eq_name(&p.name, name, ci)) {
                return p.type_ref.as_ref().map(|tr| tr.raw.clone());
            }
            outer = enclosing_function(facts, o);
        }
        if !facts.lang.fields_need_receiver()
            && let Some(raw) = lexical_outers(facts, at.owner.unwrap_or_default())
                .iter()
                .find_map(|o| field_raw(o, name))
        {
            return Some(raw);
        }
        if let Some(b) = facts.top_local(name, at.byte, ci) {
            return declared(self, b);
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_declared_return_type(
        &mut self,
        at: Scope<'_>,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        // `Some((arg, param))`: the type of a callback's parameter (`param` `None`: of the `out`
        // argument itself) instead of the return type.
        callback: Option<(usize, Option<usize>)>,
        depth: u8,
    ) -> Option<String> {
        let facts = at.facts;
        if self.too_deep(depth) {
            return None;
        }
        let mut module = None;
        // The twin a pinned receiver type means: only its declarations answer.
        let mut owner_pin: Option<String> = None;
        let target_owner = if let Some(recv) = receiver {
            let dummy = CallSite::new(method, at.owner, at.sym, 0, at.byte);
            let resolved = self
                .resolve_receiver_type(facts, &dummy, recv, depth + 1)
                .map(|(ty, _)| ty);
            // A library's class: no method of the repo's same-named one runs.
            if resolved.as_deref().and_then(pin_of) == Some(LIBRARY) {
                return None;
            }
            owner_pin = resolved
                .as_deref()
                .and_then(pin_of)
                .filter(|p| !is_marker(p))
                .map(str::to_string);
            let ty = resolved.map(|ty| normalize_type_name(&ty));
            let lowercase = |n: &str| n.starts_with(|c: char| c.is_lowercase());
            // A lowercase import (`storage.New()`) or Rust/C/C++ path (`storage::open()`) names
            // a module: only that module's free functions qualify, never a same-named one
            // elsewhere.
            module = match (&ty, recv) {
                // `ship.New()` of `import ship ".../shipping"` resolved through its alias.
                (Some(t), _) if lowercase(t) => facts
                    .imports
                    .iter()
                    .find(|i| {
                        i.local_name == *t
                            || matches!(recv, ReceiverExpr::Ident(n) if i.local_name == *n)
                    })
                    .map(module_dir_name),
                (None, ReceiverExpr::Ident(n))
                    if lowercase(n)
                        && matches!(facts.lang, LangId::Rust | LangId::C | LangId::Cpp) =>
                {
                    Some(n.clone())
                }
                _ => None,
            };
            ty.filter(|_| module.is_none())
        } else {
            None
        };
        // A callback type is never borrowed by name alone: `u.each(s => ...)` on an unknown `u`
        // must not take the type of some repo `each(cb: (s: Storage) => void)`.
        if callback.is_some() && receiver.is_some() && target_owner.is_none() && module.is_none() {
            return None;
        }
        let lookup = |this: &Self, f: &FileFacts| match module.as_deref() {
            Some(m) if !in_module(&f.path, m) => None,
            _ if owner_pin
                .as_deref()
                .zip(target_owner.as_deref())
                .is_some_and(|(p, o)| !this.may_declare(f, o, p)) =>
            {
                None
            }
            m => find_return_type_in_facts(
                this,
                f,
                target_owner.as_deref(),
                m.is_some(),
                method,
                arg_count,
                callback,
                &[],
                false,
            ),
        };

        // A receiver of unknown type: any same-named method may be meant, so its return type
        // counts only when every loaded definition agrees on it.
        let blind = receiver.is_some() && target_owner.is_none() && module.is_none();
        if blind && facts.lang == LangId::Python {
            return None;
        }
        // Check current file first to avoid unnecessary ripgrep when helper is local.
        if !blind && let Some(ret) = lookup(self, facts) {
            return Some(ret);
        }

        let owner_key = target_owner
            .as_deref()
            .map(|o| {
                owner_pin
                    .as_ref()
                    .map_or_else(|| o.to_string(), |p| format!("{p}.{o}"))
            })
            .or_else(|| module.as_ref().map(|m| format!("mod {m}")))
            .or_else(|| blind.then(|| "?".to_string()));
        let cache_key = (
            owner_key,
            callback.map_or_else(
                || method.to_string(),
                |(a, p)| format!("{method} cb{a}.{p:?}"),
            ),
            arg_count,
        );
        if let Some(cached) = self.return_type_cache.get(&cache_key) {
            self.blind_hits += usize::from(blind && cached.is_some());
            return cached.clone();
        }
        if blind {
            let mut found: Option<String> = None;
            for f in std::iter::once(facts).chain(self.files.values()) {
                let Some(ret) = lookup(self, f) else {
                    continue;
                };
                let ci = f.lang.is_case_insensitive();
                let base = normalize_type_name(&ret);
                // Same-named methods of several types in one file must agree as well.
                let differs = found
                    .as_ref()
                    .is_some_and(|prev| normalize_type_name(prev) != base)
                    || f.symbols
                        .iter()
                        .filter(|s| eq_name(&s.name, method, ci) && s.params.len() == arg_count)
                        .filter_map(|s| s.return_type.as_ref())
                        .map(|tr| normalize_type_name(&qualified_type(f, tr)))
                        .any(|t| !t.is_empty() && t != "void" && t != base);
                if differs {
                    self.return_type_cache.insert(cache_key, None);
                    return None;
                }
                found.get_or_insert(ret);
            }
            if found.is_some() {
                self.blind_hits += 1;
                self.return_type_cache.insert(cache_key, found.clone());
                return found;
            }
        }

        // Check all already-loaded files in memory before touching the filesystem.
        for f in self.files.values() {
            if let Some(ret) = lookup(self, f) {
                self.return_type_cache.insert(cache_key, Some(ret.clone()));
                return Some(ret);
            }
        }

        let candidates = match target_owner.as_deref() {
            Some(owner) if !self.files_by_name.is_empty() => self.files_for_type(owner, facts),
            // `use crate::flags::parse::parse_low_raw`: an imported free function's module file.
            None if receiver.is_none()
                && !self.files_by_name.is_empty()
                && facts.imports.iter().any(|i| i.local_name == method) =>
            {
                self.files_for_type(method, facts)
            }
            _ if self.extra_walks_remaining > 0 => {
                self.extra_walks_remaining -= 1;
                self.search_ident(method, MAX_HELPER_FILES).ok()?.files
            }
            _ => Vec::new(),
        };
        self.load_files_parallel(&candidates);
        for p in &candidates {
            if let Some(f) = self.files.get(p)
                && let Some(ret) = lookup(self, f)
            {
                self.return_type_cache.insert(cache_key, Some(ret.clone()));
                return Some(ret);
            }
        }
        // Not declared on the type itself: an inherited method (`users.find(1)` declared by
        // `BaseService<T, ID>`), its `T` read through the `extends` clause.
        let mut found = match target_owner.as_deref() {
            Some(owner) if callback.is_none() && module.is_none() => {
                self.inherited_return_type(owner, method, arg_count, facts)
            }
            _ => None,
        };
        // A field holding a callable whose call signature is its type's own-named member.
        if found.is_none()
            && let Some(owner) = target_owner.as_deref()
            && let Some(ty) = self.resolve_field_type(owner, method, &facts.path)
            && let ty = normalize_type_name(&ty)
            && ty != method
        {
            found = self.resolve_declared_return_type(
                at,
                Some(&ReceiverExpr::Cast(ty.clone())),
                &ty,
                arg_count,
                callback,
                depth + 1,
            );
        }
        self.return_type_cache.insert(cache_key, found.clone());
        found
    }

    /// Position of `t` among the type parameters a method named `method` declares itself
    /// (`T Get<T>()`), in any loaded definition of it.
    pub(super) fn method_type_param(
        &self,
        facts: &FileFacts,
        method: &str,
        t: &str,
    ) -> Option<usize> {
        let ci = facts.lang.is_case_insensitive();
        std::iter::once(facts)
            .chain(self.files.values())
            .flat_map(|f| &f.symbols)
            .filter(|s| eq_name(&s.name, method, ci))
            .find_map(|s| own_type_params(s).iter().position(|p| *p == t))
    }

    /// Type parameters of the generic type `raw` names paired with its arguments
    /// (`SutProvider<Cipher>` -> `[(TSut, Cipher)]`); empty when the type is not loaded.
    pub(super) fn generic_subst(&self, facts: &FileFacts, raw: &str) -> Vec<(String, String)> {
        let parts = split_top_level(raw.trim(), '.');
        // `Outer<X>.Inner<Y>`: each part binds its own parameters; the last hides outer ones.
        if parts.len() > 1 && parts[..parts.len() - 1].iter().any(|p| p.contains('<')) {
            let mut out: Vec<(String, String)> = Vec::new();
            for part in parts.iter().rev() {
                for (k, v) in self.generic_subst_part(facts, part) {
                    if !out.iter().any(|(o, _)| *o == k) {
                        out.push((k, v));
                    }
                }
            }
            return out;
        }
        self.generic_subst_part(facts, raw)
    }

    fn generic_subst_part(&self, facts: &FileFacts, raw: &str) -> Vec<(String, String)> {
        let args = generic_args(raw);
        if args.is_empty() {
            return Vec::new();
        }
        let name = normalize_type_name(raw);
        std::iter::once(facts)
            .chain(self.files.values())
            .flat_map(|f| &f.generics.params)
            .find(|(t, ps)| *t == name && ps.len() == args.len())
            .map(|(_, ps)| {
                ps.iter()
                    .cloned()
                    .zip(args.iter().map(|a| a.to_string()))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// The argument `raw` (`Repo<Storage, Long>`) gives type parameter `t`: by position when the
    /// generic type is loaded, else guessed from the parameter's name.
    pub(super) fn type_arg_of(&self, facts: &FileFacts, raw: &str, t: &str) -> Option<String> {
        let subst = self.generic_subst(facts, raw);
        match subst.iter().find(|(p, _)| p == t) {
            Some((_, a)) => Some(self.pinned_type(facts, &TypeRef::from_raw(a), None))
                .filter(|ty| !ty.is_empty() && !is_type_param(ty)),
            None if subst.is_empty() => pick_generic_arg(raw, t),
            None => None,
        }
    }

    /// Declared type of member `member` of the type `owner_raw` (`SutProvider<Cipher>`), inherited
    /// ones too, with the type parameters along the way replaced by their arguments.
    pub(super) fn member_raw(
        &self,
        facts: &FileFacts,
        owner_raw: &str,
        member: &str,
    ) -> Option<String> {
        self.member_raw_in(facts, owner_raw, member, None)
    }

    /// `member_raw`, or with `args` the return type of a method taking that many arguments.
    pub(super) fn member_raw_in(
        &self,
        facts: &FileFacts,
        owner_raw: &str,
        member: &str,
        args: Option<usize>,
    ) -> Option<String> {
        let ci = facts.lang.is_case_insensitive();
        let mut queue = vec![owner_raw.to_string()];
        let mut seen = HashSet::new();
        let mut steps = 0;
        while let Some(raw) = queue.pop() {
            steps += 1;
            let name = normalize_type_name(&raw);
            if steps > 12 || !seen.insert(name.clone()) {
                continue;
            }
            let subst = self.generic_subst(facts, &raw);
            let files = || std::iter::once(facts).chain(self.files.values());
            let found = match args {
                None => files()
                    .flat_map(|f| &f.types)
                    .filter(|t| eq_name(&t.name, &name, ci))
                    .flat_map(|t| &t.fields)
                    .find(|f| eq_name(&f.name, member, ci))
                    .and_then(|f| match (&f.type_ref, &f.init) {
                        (Some(tr), _) => Some(tr.raw.as_str()),
                        // `private s = new Svc<Logger>()`: the created type, arguments included.
                        (None, Some(TypeSource::Constructed(raw))) => Some(raw.as_str()),
                        _ => None,
                    }),
                Some(n) => files()
                    .flat_map(|f| &f.symbols)
                    .filter(|s| {
                        s.owner_type
                            .as_deref()
                            .is_some_and(|o| eq_name(o, &name, ci))
                    })
                    .find(|s| eq_name(&s.name, member, ci) && arity_fits(s, n))
                    .and_then(|s| s.return_type.as_ref())
                    .map(|tr| tr.raw.as_str()),
            };
            if let Some(tr) = found {
                return Some(apply_subst(tr, &subst));
            }
            queue.extend(
                files()
                    .flat_map(|f| &f.generics.supers)
                    .filter(|(t, _, _)| *t == name)
                    .map(|(_, sup, args)| {
                        if args.is_empty() {
                            sup.clone()
                        } else {
                            let args: Vec<String> =
                                args.iter().map(|a| apply_subst(a, &subst)).collect();
                            format!("{sup}<{}>", args.join(", "))
                        }
                    }),
            );
        }
        None
    }

    pub(super) fn resolve_field_type(
        &mut self,
        owner_type: &str,
        field_name: &str,
        hint_file: &Path,
    ) -> Option<String> {
        if owner_type.starts_with('{') {
            return inline_member_type(owner_type, field_name);
        }
        if owner_type.contains(UNION) {
            return None;
        }
        if let Some(inner) = owner_type
            .strip_prefix("KeyValuePair<")
            .and_then(|r| r.strip_suffix('>'))
            && let [k, v] = split_top_level(inner, ',')[..]
        {
            let part = match field_name {
                "Key" => k,
                "Value" => v,
                _ => return None,
            };
            return Some(TypeRef::from_raw(part).effective_type().to_string());
        }
        let owner = normalize_type_name(owner_type);
        let pin = pin_of(owner_type).filter(|p| !is_marker(p));
        self.resolve_field_type_rec(&owner, pin, field_name, hint_file, 0)
    }

    pub(super) fn resolve_field_type_rec(
        &mut self,
        owner_type: &str,
        // The twin of `owner_type` meant: other same-named types' fields do not answer.
        pin: Option<&str>,
        field_name: &str,
        hint_file: &Path,
        depth: u8,
    ) -> Option<String> {
        if depth > 3 {
            return None;
        }
        let skip =
            |this: &Self, f: &FileFacts| pin.is_some_and(|p| !this.may_declare(f, owner_type, p));
        let cache_key = match pin {
            Some(p) => (format!("{p}.{owner_type}"), field_name.to_string()),
            None => (owner_type.to_string(), field_name.to_string()),
        };
        if let Some(facts) = self.files.get(hint_file)
            && !skip(self, facts)
            && let Some(hit) = lookup_field_in_facts(self, facts, owner_type, field_name)
        {
            return match hit {
                FieldHit::Typed(t) => Some(t),
                init => self.field_hit(init, hint_file.to_path_buf(), owner_type, cache_key, depth),
            };
        }

        if let Some(cached) = self.field_type_cache.get(&cache_key) {
            return cached.clone();
        }

        // Search already-loaded files in memory first.
        let mut supertypes = Vec::new();
        let mut hit = None;
        for facts in self.files.values() {
            if skip(self, facts) {
                continue;
            }
            let ci = facts.lang.is_case_insensitive();
            if let Some(found) = lookup_field_in_facts(self, facts, owner_type, field_name) {
                hit = Some((found, facts.path.clone()));
                break;
            }
            for td in &facts.types {
                if eq_name(&td.name, owner_type, ci) {
                    for sup in &td.supertypes {
                        let sup = self.pinned_name(facts, sup);
                        if !supertypes.contains(&sup) {
                            supertypes.push(sup);
                        }
                    }
                }
            }
        }
        if let Some((found, path)) = hit {
            return self.field_hit(found, path, owner_type, cache_key, depth);
        }

        let candidates = if !supertypes.is_empty() {
            Vec::new()
        } else if !self.files_by_name.is_empty() {
            match self.files.get(hint_file) {
                Some(from) => self.files_for_type(owner_type, from),
                None => self.files_named(owner_type),
            }
        } else if self.extra_walks_remaining > 0 {
            self.extra_walks_remaining -= 1;
            self.search_ident(owner_type, MAX_HELPER_FILES)
                .map(|s| s.files)
                .unwrap_or_default()
        } else {
            Vec::new()
        };
        self.load_files_parallel(&candidates);
        for p in &candidates {
            let Some(facts) = self.files.get(p).filter(|f| !skip(self, f)) else {
                continue;
            };
            let ci = facts.lang.is_case_insensitive();
            if let Some(found) = lookup_field_in_facts(self, facts, owner_type, field_name) {
                return self.field_hit(found, p.clone(), owner_type, cache_key, depth);
            }
            for td in &facts.types {
                if eq_name(&td.name, owner_type, ci) {
                    for sup in &td.supertypes {
                        let sup = self.pinned_name(facts, sup);
                        if !supertypes.contains(&sup) {
                            supertypes.push(sup);
                        }
                    }
                }
            }
        }

        let found = self.supertype_field(&supertypes, field_name, hint_file, depth);
        self.field_type_cache.insert(cache_key, found.clone());
        found
    }

    /// The type of `field_name` as the first of `supertypes` (pinned names) declaring it has it.
    pub(super) fn supertype_field(
        &mut self,
        supertypes: &[String],
        field_name: &str,
        hint_file: &Path,
        depth: u8,
    ) -> Option<String> {
        supertypes.iter().find_map(|sup| {
            let pin = pin_of(sup).filter(|p| !is_marker(p));
            let owner = normalize_type_name(sup);
            self.resolve_field_type_rec(&owner, pin, field_name, hint_file, depth + 1)
        })
    }

    /// The type of a found field: declared, or read from its initializer in the declaring class
    /// (once per field; a field initialized from itself, directly or not, stays unknown).
    pub(super) fn field_hit(
        &mut self,
        hit: FieldHit,
        path: PathBuf,
        owner_type: &str,
        cache_key: (String, String),
        depth: u8,
    ) -> Option<String> {
        let (source, at) = match hit {
            FieldHit::Typed(t) => {
                self.field_type_cache.insert(cache_key, Some(t.clone()));
                return Some(t);
            }
            FieldHit::Init(source, at) => (source, at),
        };
        if let Some(cached) = self.field_type_cache.get(&cache_key) {
            return cached.clone();
        }
        self.field_type_cache.insert(cache_key.clone(), None);
        let facts = self.files.get(&path)?.clone();
        let mut found = self
            .resolve_type_source(Scope::new(&facts, None, Some(owner_type), at), &source, 1)
            .map(|(t, _)| t);
        if found.is_none() {
            // `this.router = options.router` in a subclass assigns the field a supertype declares.
            let ci = facts.lang.is_case_insensitive();
            let sups: Vec<String> = (facts.types.iter())
                .filter(|t| eq_name(&t.name, owner_type, ci))
                .flat_map(|t| t.supertypes.iter().map(|s| self.pinned_name(&facts, s)))
                .collect();
            found = self.supertype_field(&sups, &cache_key.1, &path, depth);
        }
        self.field_type_cache.insert(cache_key, found.clone());
        found
    }
}

pub(super) fn find_visible_local<'a>(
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
                && b.scope_span.start_byte <= byte_offset
                && byte_offset <= b.scope_span.end_byte
        })
        .max_by_key(|b| b.decl_byte)
}

/// The binding of `name` visible at `byte_offset` and the conditional reassignments after it
/// (`if (c) x = new B()`, their block closed before the use) that may have replaced its value.
/// `None` when neither exists.
// shortcut: a reassignment later in an enclosing loop also reaches an earlier use; it is not
// collected.
pub(super) fn local_with_branches<'a>(
    locals: &'a [LocalBinding],
    name: &str,
    byte_offset: usize,
    ci: bool,
) -> Option<(Option<&'a LocalBinding>, Vec<&'a LocalBinding>)> {
    let chosen = find_visible_local(locals, name, byte_offset, ci);
    let after = chosen.map_or(0, |c| c.decl_byte + 1);
    let closed = |b: &LocalBinding| {
        eq_name(&b.name, name, ci) && b.decl_byte >= after && b.scope_span.end_byte < byte_offset
    };
    let branches: Vec<&LocalBinding> = locals
        .iter()
        .filter(|b| matches!(b.source, TypeSource::Branch(_)) && closed(b))
        // One of a variable declared in a block that closed since is another variable's.
        .filter(|b| {
            !locals.iter().any(|d| {
                !matches!(d.source, TypeSource::Branch(_))
                    && closed(d)
                    && d.decl_byte < b.decl_byte
                    && b.decl_byte <= d.scope_span.end_byte
            })
        })
        .collect();
    (chosen.is_some() || !branches.is_empty()).then_some((chosen, branches))
}

/// `callback_param_type`, following aliases of aliases and unions of them:
/// `type H = Handler<E> | Middleware<E>` where each is `(c: Context) => R`.
// shortcut: aliases are looked up in the callee's own file only, to depth 4.
pub(super) fn callback_param_via_aliases(
    facts: &FileFacts,
    raw: &str,
    idx: usize,
    ci: bool,
    depth: u8,
) -> Option<TypeRef> {
    if let Some(t) = callback_param_type(raw, idx) {
        return Some(t);
    }
    if depth >= 4 {
        return None;
    }
    split_top_level(raw, '|').into_iter().find_map(|part| {
        let name = normalize_type_name(part.trim());
        let (_, value) = facts
            .fn_aliases
            .iter()
            .find(|(n, _)| eq_name(n, &name, ci))?;
        callback_param_via_aliases(facts, value, idx, ci, depth + 1)
    })
}

/// Scala: the objects whose member `name` the imports of `src` bring in, each with the import's
/// place and whether it names the member: `Dir` of `import a.Dir._`, `import a.Dir.{name, x}`.
pub(super) fn scala_import_objects<'s>(src: &'s str, name: &str) -> Vec<(usize, bool, &'s str)> {
    let found = src.match_indices("import ").filter_map(|(at, kw)| {
        let line_start = src[..at].rfind('\n').map_or(0, |i| i + 1);
        if !src[line_start..at]
            .trim_end_matches([' ', '\t', '{', ';'])
            .is_empty()
        {
            return None;
        }
        let text = &src[at + kw.len()..];
        let line = text.split(['\n', ';']).next()?.trim();
        let (path, picks) = match line.split_once(".{") {
            Some((path, _)) => (path, text.split_once('{')?.1.split('}').next()?),
            None => line
                .split_once("//")
                .map_or(line, |(l, _)| l)
                .trim()
                .rsplit_once('.')?,
        };
        let picks = || picks.split(',').map(str::trim);
        // `{path => _, _}`, `{path => p}`: the name is gone.
        let renamed = |p: &str| {
            p.strip_prefix(name)
                .is_some_and(|r| r.starts_with([' ', '=']))
        };
        let named = picks().any(|p| p == name);
        let whole = picks().any(|p| matches!(p, "_" | "*")) && !picks().any(renamed);
        (named || whole).then(|| (at, named, path.rsplit('.').next().unwrap_or(path)))
    });
    found.collect()
}

impl QuerySession {
    /// Scala: the object whose member the bare `path` of `call` is after `import Dir._` or
    /// `import Dir.path`; `None` when something nearer has the name: a local, a type around the
    /// call or a supertype of one.
    fn scala_opened(&self, facts: &FileFacts, call: &CallSite) -> Option<String> {
        let (name, at) = (call.callee_name.as_str(), call.byte_offset);
        let src = (self.sources.get(&facts.path)).filter(|_| facts.lang == LangId::Scala)?;
        let (before, text) = src.split_at_checked(at)?;
        if !text.starts_with(name) || before.ends_with('.') {
            return None;
        }
        let holds = |s: &Span, at: usize| s.start_byte <= at && at < s.end_byte;
        let owners: Vec<&str> = (self.named_members(name))
            .filter_map(|(_, s)| s.owner_type.as_deref())
            .collect();
        let has = |t: &str| owners.iter().any(|o| *o == t || self.is_subtype_of(t, o));
        let around = || facts.types.iter().filter(|t| holds(&t.span, at));
        let anonymous = || facts.anonymous.iter().filter(|(s, _)| holds(s, at));
        let bound = |s: &SymbolDef| {
            s.params.iter().any(|p| p.name == name)
                || find_visible_local(&s.locals, name, at, false).is_some()
        };
        if around().any(|t| has(&t.name) || t.fields.iter().any(|f| f.name == name))
            || anonymous().any(|(_, t)| has(t))
            || (facts.symbols.iter()).any(|s| holds(&s.span, at) && bound(s))
        {
            return None;
        }
        // An import counts in the innermost block that holds it; the nearest one wins.
        let block = |import: usize| {
            let types = facts.types.iter().map(|t| &t.span);
            (types.chain(facts.symbols.iter().map(|s| &s.span)))
                .filter(|s| holds(s, import))
                .min_by_key(|s| s.end_byte - s.start_byte)
        };
        let (.., object) = scala_import_objects(src, name)
            .into_iter()
            .filter(|(import, _, object)| {
                *import < at && has(object) && block(*import).is_none_or(|b| holds(b, at))
            })
            .max_by_key(|(import, named, _)| (block(*import).map(|b| b.start_byte), *named))?;
        // An inherited member wins, and a supertype may be a library's.
        match around().any(|t| !t.supertypes.is_empty() || !t.self_types.is_empty())
            || anonymous().next().is_some()
        {
            true => Some(format!("{UNDECIDED}.{object}")),
            false => Some(object.to_string()),
        }
    }
}

/// C#: a bare `Helper()` inside a nested class that does not declare `Helper` calls the one the
/// enclosing class declares.
// shortcut: a supertype of the inner class that also declares it would win, and an
// explicit `this.helper()` is read like the bare call; neither is checked.
pub(super) fn outer_declaring(facts: &FileFacts, inner: &str, method: &str) -> Option<String> {
    let owns = |t: &str| {
        facts.symbols.iter().any(|s| {
            eq_name(&s.name, method, false) && s.owner_type.as_deref().is_some_and(|o| o == t)
        })
    };
    if owns(inner) {
        return None;
    }
    lexical_outers(facts, inner).into_iter().find(|t| owns(t))
}

/// The function whose body declares symbol `idx` (a method of an anonymous or local class, a
/// nested function): its locals and parameters are in scope there.
pub(super) fn enclosing_function(facts: &FileFacts, idx: usize) -> Option<usize> {
    let span = facts.symbols.get(idx)?.span;
    facts
        .symbols
        .iter()
        .enumerate()
        .filter(|(i, s)| {
            *i != idx
                && s.kind != SymbolKind::Variable
                && s.span != span
                && s.span.start_byte <= span.start_byte
                && span.end_byte <= s.span.end_byte
        })
        .min_by_key(|(_, s)| s.span.end_byte - s.span.start_byte)
        .map(|(i, _)| i)
}

/// Java, C#: the classes lexically enclosing `inner` in this file, innermost first.
// shortcut: `inner` is found by name: of two same-named nested types in one file the first
// one's outers are read.
pub(super) fn lexical_outers(facts: &FileFacts, inner: &str) -> Vec<String> {
    if !matches!(facts.lang, LangId::Java | LangId::CSharp) {
        return Vec::new();
    }
    let Some(span) = facts.types.iter().find(|t| t.name == inner).map(|t| t.span) else {
        return Vec::new();
    };
    let mut outers: Vec<&TypeDef> = facts
        .types
        .iter()
        .filter(|t| {
            t.name != inner
                && t.span.start_byte <= span.start_byte
                && span.end_byte <= t.span.end_byte
        })
        .collect();
    outers.sort_by_key(|t| std::cmp::Reverse(t.span.start_byte));
    outers.into_iter().map(|t| t.name.clone()).collect()
}

/// Return type of a library generic's method with its parameters read as `args`.
pub(super) fn library_return_type(
    sup: &str,
    args: &[String],
    method: &str,
    outer: &[(String, String)],
) -> Option<String> {
    let (_, params, methods) = LIBRARY_GENERICS
        .iter()
        .find(|(names, _, _)| names.contains(&sup))?;
    let ret = methods.iter().find(|(m, _)| *m == method)?.1;
    let sub: Vec<(String, String)> = params
        .iter()
        .zip(args)
        .map(|(p, a)| ((*p).to_string(), apply_subst(a, outer)))
        .collect();
    Some(apply_subst(ret, &sub))
}

/// Top-level type arguments of `raw` (`Map<K, List<V>>` -> `[K, List<V>]`).
pub(super) fn generic_args(raw: &str) -> Vec<&str> {
    let raw = raw.trim().trim_end_matches('?');
    match (raw.find('<'), raw.rfind('>')) {
        (Some(a), Some(b)) if a < b => split_top_level(&raw[a + 1..b], ',')
            .into_iter()
            .map(str::trim)
            .collect(),
        _ => Vec::new(),
    }
}

/// C# §8.3.11: the elements of a tuple type as written, as (type, name): `(Cart Front, Wheel)`
/// gives `Cart`/`Front` and `Wheel`/no name. A nullable one and a `Task<..>`/`ValueTask<..>` of
/// one too: code that reads its elements has unwrapped or awaited it. `None`: no tuple type.
pub(super) fn cs_tuple_elems(raw: &str) -> Option<Vec<(&str, Option<&str>)>> {
    let mut s = raw.trim().trim_end_matches('?').trim_end();
    if let Some(inner) = ["Task<", "ValueTask<"]
        .iter()
        .find_map(|w| s.strip_prefix(*w))
        .and_then(|r| r.strip_suffix('>'))
    {
        s = inner.trim().trim_end_matches('?').trim_end();
    }
    let parts = split_top_level(s.strip_prefix('(')?.strip_suffix(')')?, ',');
    (parts.len() >= 2).then(|| {
        parts
            .into_iter()
            .map(|p| {
                let p = p.trim();
                match p.rsplit_once(' ') {
                    // `Cart Front`; `Dictionary<int, Cart>` has a space and no name.
                    Some((ty, name)) if name.chars().all(|c| c.is_alphanumeric() || c == '_') => {
                        (ty.trim_end(), Some(name))
                    }
                    _ => (p, None),
                }
            })
            .collect()
    })
}

/// Type parameters a method declares itself, read from its signature: `T Get<T>(..)` (C#, TS),
/// `<T> T get(..)` (Java), `fun <T> get(..)` (Kotlin), `Get(Of T)(..)` (VB).
pub(super) fn own_type_params(sym: &SymbolDef) -> Vec<String> {
    if !sym.decl.type_params.is_empty() {
        return sym.decl.type_params.iter().map(|t| t.0.clone()).collect();
    }
    let sig = sym.signature.as_str();
    let name = sym.name.as_str();
    let Some(at) = sig
        .match_indices(name)
        .map(|(i, _)| i)
        .find(|&i| !sig[..i].ends_with(is_ident) && sig[i + name.len()..].starts_with(['<', '(']))
    else {
        return Vec::new();
    };
    // The text after an opening bracket up to its match.
    let inside = |s: &str, open: char, close: char| -> Option<String> {
        let mut depth = 1;
        for (i, c) in s.char_indices() {
            if c == open {
                depth += 1;
            } else if c == close {
                depth -= 1;
                if depth == 0 {
                    return Some(s[..i].to_string());
                }
            }
        }
        None
    };
    let after = &sig[at + name.len()..];
    let head = &sig[..at];
    let list = if let Some(rest) = after.strip_prefix('<') {
        inside(rest, '<', '>')
    } else if let Some(rest) = after
        .get(..4)
        .filter(|p| p.eq_ignore_ascii_case("(Of "))
        .and_then(|_| after.get(4..))
    {
        inside(rest, '(', ')')
    } else {
        head.char_indices()
            .find(|&(i, c)| c == '<' && (i == 0 || head[..i].ends_with(char::is_whitespace)))
            .and_then(|(i, _)| inside(&head[i + 1..], '<', '>'))
    };
    let Some(list) = list else {
        return Vec::new();
    };
    split_top_level(&list, ',')
        .into_iter()
        .filter_map(|p| {
            let p = p.trim();
            let p = ["in ", "out ", "reified ", "const "]
                .iter()
                .fold(p, |p, k| p.strip_prefix(k).unwrap_or(p));
            let end = p.find(|c: char| !is_ident(c)).unwrap_or(p.len());
            (end > 0).then(|| p[..end].to_string())
        })
        .collect()
}

/// The type parameter `T` a Java method fixes through a `Class<T>` parameter.
pub(super) fn class_param(sym: &SymbolDef) -> Option<String> {
    own_type_params(sym).into_iter().find(|t| {
        let (plain, bound) = (format!("Class<{t}>"), format!("Class<?extends{t}>"));
        (sym.decl.written_params.iter()).any(|w| *w == plain || *w == bound)
    })
}

/// `List<T>` with `T` -> `User` gives `List<User>`: whole identifiers only.
pub(super) fn apply_subst(raw: &str, subst: &[(String, String)]) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        if !word.is_empty() {
            out.push_str(
                subst
                    .iter()
                    .find(|(p, _)| p == word)
                    .map_or(word.as_str(), |(_, a)| a.as_str()),
            );
            word.clear();
        }
    };
    for c in raw.chars() {
        if is_ident(c) {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out.push(c);
        }
    }
    flush(&mut word, &mut out);
    out
}

pub(super) fn resolve_import_alias(facts: &FileFacts, name: &str) -> String {
    let norm = normalize_type_name(name);
    // PHP `\V\Suit`: an import names only a bare `Suit`.
    if facts.lang == LangId::Php && name.contains('\\') {
        return norm;
    }
    let ci = facts.lang.is_case_insensitive();
    for imp in &facts.imports {
        // A whole-module import (Sass `@use 'x' as ns`) keeps its local name.
        if eq_name(&imp.local_name, &norm, ci) && imp.original_name != "*" {
            return imp.original_name.clone();
        }
    }
    norm
}

/// The type of member `name` of an inline object type (`{ app: App; scene?: Scene }`): an inline
/// type again as is, any other one normalized. Methods and index signatures are skipped.
pub(super) fn inline_member_type(object: &str, name: &str) -> Option<String> {
    let body = object.trim().strip_prefix('{')?.strip_suffix('}')?;
    let mut depth = 0i32;
    let mut start = 0;
    let mut members = Vec::new();
    for (i, c) in body.char_indices() {
        match c {
            '{' | '(' | '[' | '<' => depth += 1,
            '}' | ')' | ']' => depth -= 1,
            // `=>` closes nothing.
            '>' if !body[..i].ends_with('=') => depth -= 1,
            ';' | ',' | '\n' if depth == 0 => {
                members.push(&body[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    members.push(&body[start..]);
    members.into_iter().find_map(|m| {
        let (key, ty) = m.split_once(':')?;
        let key = key
            .trim()
            .trim_start_matches("readonly ")
            .trim_end_matches('?');
        (key == name).then(|| {
            let ty = ty.trim();
            if ty.starts_with('{') {
                ty.to_string()
            } else {
                TypeRef::from_raw(ty).effective_type().to_string()
            }
        })
    })
}

/// A field found by name: its declared type, or its initializer and where that is read.
pub(super) enum FieldHit {
    Typed(String),
    Init(TypeSource, usize),
}

pub(super) fn lookup_field_in_facts(
    sess: &QuerySession,
    facts: &FileFacts,
    owner_type: &str,
    field_name: &str,
) -> Option<FieldHit> {
    let ci = facts.lang.is_case_insensitive();
    for td in &facts.types {
        if !eq_name(&td.name, owner_type, ci) {
            continue;
        }
        for f in &td.fields {
            if !eq_name(&f.name, field_name, ci) {
                continue;
            }
            // TS `h: { app: App }`: the inline type itself, its members read by name.
            if let Some(tr) = f.type_ref.as_ref().filter(|t| t.raw.starts_with('{')) {
                return Some(FieldHit::Typed(tr.raw.clone()));
            }
            if let Some(tr) = &f.type_ref {
                return Some(FieldHit::Typed(sess.pinned_type(
                    facts,
                    tr,
                    Some(f.span.start_byte),
                )));
            }
            if let Some(init) = &f.init {
                return Some(FieldHit::Init(init.clone(), f.span.start_byte));
            }
        }
    }
    None
}

/// Bound on nested type resolution (receiver -> local -> call chain -> ...); stream chains like
/// `all.stream().filter(..).forEach(s -> ..)` need about six levels, and each call of a fluent
/// builder chain (`X.builder().a(..).b(..)...build()`) about three.
pub(super) const MAX_RESOLVE_DEPTH: u8 = 32;

/// The inner receivers of a chain, outermost first, each with the context the resolver asks for
/// it in (a call link names its method as the callee).
pub(super) fn receiver_spine<'r>(
    call: &CallSite,
    recv: &'r ReceiverExpr,
) -> Vec<(CallSite, &'r ReceiverExpr)> {
    let mut ctx = CallSite {
        callee_name: call.callee_name.clone(),
        enclosing_symbol: call.enclosing_symbol,
        enclosing_type: call.enclosing_type.clone(),
        line: 0,
        byte_offset: call.byte_offset,
        ..Default::default()
    };
    let mut out = Vec::new();
    let mut cur = recv;
    loop {
        cur = match cur {
            ReceiverExpr::CallChain {
                receiver: Some(r),
                method,
                ..
            }
            | ReceiverExpr::Lookup {
                receiver: Some(r),
                method,
                ..
            } => {
                ctx.callee_name.clone_from(method);
                r
            }
            ReceiverExpr::Field(r, _) | ReceiverExpr::Element(r) => r,
            _ => return out,
        };
        out.push((ctx.clone(), cur));
    }
}

/// Receiver resolutions one query may run; a safety net under the memo for inputs it does not
/// cover, far above what real code needs.
pub(super) const MAX_RESOLVE_STEPS: usize = 200_000;

/// A plain collection type (`List<Cart>`, `Vec<Cart>`, `list[Cart]`), not a wrapper such as
/// `Optional<Cart>` or `Task<Cart>` whose members are the element's.
pub(super) fn is_plain_collection(raw: &str) -> bool {
    let tr = TypeRef::from_raw(raw);
    tr.unwrapped.is_some()
        && matches!(
            tr.base.as_str(),
            "List"
                | "IList"
                | "ICollection"
                | "IEnumerable"
                | "HashSet"
                | "ISet"
                | "Set"
                | "Collection"
                | "ArrayList"
                | "LinkedList"
                | "Queue"
                | "Stack"
                | "Deque"
                | "Vec"
                | "VecDeque"
                | "list"
                | "set"
                | "frozenset"
                | "IReadOnlyList"
                | "IReadOnlyCollection"
        )
}

/// The extended type of a C# extension method that every type has: `this object o`, `this T x`.
pub(super) fn extends_any(t: &str) -> bool {
    is_type_param(t) || matches!(t, "object" | "Object")
}

/// `T`, `E`, `TEntity`: a generic parameter rather than a concrete type.
pub(super) fn is_type_param(t: &str) -> bool {
    let mut chars = t.chars();
    match (chars.next(), chars.next()) {
        (Some(c), None) => c.is_ascii_uppercase(),
        (Some('T'), Some(c)) => {
            c.is_ascii_uppercase() && t.chars().all(|c| c.is_ascii_alphanumeric())
        }
        _ => false,
    }
}

/// Whether a type as written holds elements: `List<Order>`, `Order[]`, a map.
pub(super) fn is_collection(raw: &str) -> bool {
    let tr = TypeRef::from_raw(raw);
    tr.unwrapped.is_some() || raw.trim_end().ends_with("[]") || map_value(raw).is_some()
}

/// The value type of a map that is no .NET dictionary: TS `Map<K, V>`, Java `HashMap<K, V>`.
pub(super) fn map_value(raw: &str) -> Option<&str> {
    let raw = raw.trim().trim_end_matches('?');
    let (base, args) = raw.split_once('<')?;
    let map = matches!(
        normalize_type_name(base).as_str(),
        "Map"
            | "ReadonlyMap"
            | "WeakMap"
            | "HashMap"
            | "LinkedHashMap"
            | "TreeMap"
            | "SortedMap"
            | "ConcurrentHashMap"
            | "ConcurrentMap"
            | "MutableMap"
    );
    match split_top_level(args.strip_suffix('>')?, ',').as_slice() {
        [_, v] if map => Some(v.trim()),
        _ => None,
    }
}

/// Whether Swift's `raw` is a dictionary.
fn swift_pairs(raw: &str) -> bool {
    let raw = raw.trim_end_matches(['?', '!']);
    raw.starts_with("Dictionary<")
        || (raw.strip_prefix('[')).is_some_and(|l| split_top_level(l, ':').len() > 1)
}

/// One indexing step: a dictionary's value, a collection's first type argument or an array's
/// element (`Dictionary<K, List<V>>` -> `List<V>`, `List<List<V>>` -> `List<V>`, `V[]` -> `V`).
pub(super) fn element_raw(raw: &str) -> Option<String> {
    if let Some((_, v)) = dictionary_args(raw) {
        return Some(v.to_string());
    }
    let raw = raw.trim();
    // Swift `[T]`, `[K: V]`
    let swift = raw.trim_end_matches(['?', '!']).strip_prefix('[');
    if let Some(inner) = swift.and_then(|r| r.strip_suffix(']'))
        && let [.., of] = split_top_level(inner, ':')[..]
        && !of.is_empty()
        && !of.contains([',', ';'])
    {
        return Some(of.trim().to_string());
    }
    // Zig `[]T`, `[4]const T`
    if let Some((_, of)) = raw.strip_prefix('[').and_then(|r| r.split_once(']'))
        && !of.is_empty()
        && !raw.ends_with(']')
    {
        let of = of.trim_start_matches('*').trim_start_matches("const ");
        return Some(of.to_string());
    }
    // `T[]`, C# `T[,]`: one access with all the indices yields the element.
    if let Some((elem, rank)) = raw.strip_suffix(']').and_then(|r| r.rsplit_once('['))
        && rank.chars().all(|c| c == ',')
    {
        return Some(elem.to_string());
    }
    TypeRef::from_raw(raw).unwrapped.as_ref()?;
    let inner = raw.get(raw.find('<')? + 1..raw.rfind('>')?)?;
    split_top_level(inner, ',')
        .first()
        .map(|a| a.trim().to_string())
}

/// The generic argument a type parameter stands for in `raw` (`Repo<Storage, Long>`): values
/// (`V`, `TValue`) are last, everything else (`T`, `K`, `TEntity`) first.
pub(super) fn pick_generic_arg(raw: &str, param: &str) -> Option<String> {
    let start = raw.find('<')?;
    let end = raw.rfind('>')?;
    let args = split_top_level(raw.get(start + 1..end)?, ',');
    let arg = if matches!(param, "V" | "TValue") {
        args.last()
    } else {
        args.first()
    }?;
    let ty = normalize_type_name(arg);
    (!ty.is_empty() && !is_type_param(&ty)).then_some(ty)
}

/// Go `progress.Model` (an imported package's type) stays qualified as `<package dir>.Model`,
/// so it is not mistaken for a local `Model`; other types resolve to their bare name.
pub(super) fn qualified_type(facts: &FileFacts, tr: &TypeRef) -> String {
    // A type this file defines under a wrapper's name (`class Result<T>`) is that type itself,
    // not its type argument. shortcut: same file only, a definition elsewhere still unwraps.
    let ci = facts.lang.is_case_insensitive();
    // `Page` / `ResponseEntity` wrap their argument only as Spring's: the project may have its
    // own `Page<T>`, and Spring's is always imported by name.
    let own_wrapper = ["Page", "Slice", "ResponseEntity", "HttpEntity"].contains(&tr.base.as_str())
        && !facts
            .imports
            .iter()
            .any(|i| i.local_name == tr.base && i.module_path.starts_with("org.springframework"));
    let defined_here = tr.unwrapped.is_some()
        && (own_wrapper || facts.types.iter().any(|t| eq_name(&t.name, &tr.base, ci)));
    let effective = if defined_here {
        tr.base.as_str()
    } else {
        tr.effective_type()
    };
    let base = resolve_import_alias(facts, effective);
    if facts.lang != LangId::Go {
        return base;
    }
    let suffix = format!(".{effective}");
    tr.raw
        .split(|c: char| !(is_ident(c) || c == '.'))
        .find_map(|tok| tok.strip_suffix(suffix.as_str()))
        .and_then(|q| facts.imports.iter().find(|i| i.local_name == q))
        .map_or(base, |imp| format!("{}.{effective}", module_dir_name(imp)))
}

/// TypeScript namespaces are symbols, not types, so their members carry no owner.
pub(super) fn ts_namespace_at<'a>(facts: &'a FileFacts, span: &Span) -> Option<&'a str> {
    if names::code_lang(facts.lang) != LangId::TypeScript {
        return None;
    }
    facts
        .symbols
        .iter()
        .filter(|s| {
            s.owner_type.is_none()
                && s.decl.has(MOD_NAMESPACE)
                && s.span.start_byte <= span.start_byte
                && span.end_byte <= s.span.end_byte
                && (s.span.start_byte, s.span.end_byte) != (span.start_byte, span.end_byte)
        })
        .min_by_key(|s| s.span.end_byte.saturating_sub(s.span.start_byte))
        .map(|s| s.name.as_str())
}

#[expect(
    clippy::too_many_arguments,
    reason = "one lookup shared by the callers, each flag a distinct mode"
)]
pub(super) fn find_return_type_in_facts(
    sess: &QuerySession,
    facts: &FileFacts,
    owner_type: Option<&str>,
    free_only: bool,
    method: &str,
    arg_count: usize,
    callback: Option<(usize, Option<usize>)>,
    // Type parameters of the owner read as the arguments of an inheriting type (`T` -> `User`).
    subst: &[(String, String)],
    // Only a method taking exactly `arg_count` arguments counts (no other-arity fallback).
    strict: bool,
) -> Option<String> {
    let ci = facts.lang.is_case_insensitive();
    // (rank, type): an owner match beats a loose extension match, then the exact arity wins.
    let mut fallback: Option<(u8, String)> = None;
    let mut exact: Option<String> = None;
    for sym in &facts.symbols {
        if !eq_name(&sym.name, method, ci) || (free_only && sym.owner_type.is_some()) {
            continue;
        }
        // C# extension `M(this Ext x, ...)` called as `recv.M(...)` (not `Exts.M(recv, ...)`):
        // the receiver fills `x`, so arguments shift by one.
        let ext = facts.lang == LangId::CSharp
            && sym
                .trait_name
                .as_deref()
                .is_some_and(|t| owner_type.is_none_or(|o| !eq_name(t, o, ci)));
        let this_t = ext && sym.owner_type.as_deref().is_some_and(extends_any);
        let mut loose = false;
        let in_ts_ns = owner_type.is_some_and(|owner| {
            sym.owner_type.is_none()
                && ts_namespace_at(facts, &sym.span).is_some_and(|ns| eq_name(ns, owner, ci))
        });
        if let Some(owner) = owner_type
            && !sym
                .owner_type
                .as_deref()
                .is_some_and(|o| eq_name(o, owner, ci))
            && !in_ts_ns
        {
            // `this T` extends every type; a delegate parameter's type may come from an
            // extension of the receiver's interface (`ServiceCollection` -> `IServiceCollection`).
            // Any other extended type must not lend its callback (Moq `mock.Setup(x => ..)`).
            // shortcut: only the `I`-prefixed name is tried, not the receiver's real hierarchy;
            // walk it if extensions of other supertypes matter.
            let of_interface = sym
                .owner_type
                .as_deref()
                .and_then(|o| o.strip_prefix('I'))
                .is_some_and(|o| eq_name(o, owner, ci));
            if !(this_t || (ext && callback.is_some() && of_interface)) {
                continue;
            }
            loose = true;
        }
        let shift = usize::from(ext);
        let ty = match callback {
            None => sym.return_type.clone(),
            Some((a, p)) => arg_param_type(&sym.params, a + shift)
                .as_ref()
                .and_then(|t| match p {
                    Some(p) => {
                        // `h: Handler` with `type Handler = (c: Context) => void` in this file.
                        let raw = facts
                            .fn_aliases
                            .iter()
                            .find(|(n, _)| eq_name(n, &t.base, ci))
                            .map_or(t.raw.as_str(), |(_, v)| v.as_str());
                        callback_param_via_aliases(facts, raw, p, ci, 0)
                    }
                    None => Some(t.clone()),
                }),
        };
        let Some(ret) = ty else {
            continue;
        };
        let ret = if subst.is_empty() {
            ret
        } else {
            TypeRef::from_raw(&apply_subst(&ret.raw, subst))
        };
        // `static T Received<T>(this T x)` returns the receiver's own type.
        let resolved = match owner_type {
            Some(owner) if this_t && sym.owner_type.as_deref() == Some(ret.base.as_str()) => {
                owner.to_string()
            }
            // A fluent `rule(..): this` returns its receiver.
            _ if callback.is_none()
                && matches!(ret.base.as_str(), "this" | "Self" | "static" | "self") =>
            {
                match owner_type.or(sym.owner_type.as_deref()) {
                    Some(o) => o.to_string(),
                    None => continue,
                }
            }
            _ => sess.pinned_type(facts, &ret, Some(sym.span.start_byte)),
        };
        if resolved.is_empty()
            || resolved == "void"
            || ((callback.is_some() || this_t) && is_type_param(&resolved))
        {
            continue;
        }
        let rank = 2 * u8::from(loose) + u8::from(sym.params.len() != arg_count + shift);
        if rank == 0 {
            // shortcut: no argument-type match, so same-arity overloads that disagree on a callback
            // or `out` type (`Pick(int, out Baz)` / `Pick(string, out Foo)`) leave it untyped;
            // return types keep the first match.
            if callback.is_none() {
                return Some(resolved);
            }
            if exact.as_ref().is_some_and(|e| *e != resolved) {
                return None;
            }
            exact = Some(resolved);
        } else if fallback.as_ref().is_none_or(|(r, _)| rank < *r) {
            fallback = Some((rank, resolved));
        }
    }
    exact.or(fallback.filter(|_| !strict).map(|(_, t)| t))
}
