//! Supertypes and subtypes: inherited methods' return types and subtype checks.

use crate::ir::{MOD_PRIVATE, MOD_STATIC};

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
                let mut out: Vec<(String, Vec<String>)> = this
                    .files
                    .values()
                    .chain(std::iter::once(hint))
                    .flat_map(|f| f.generics.supers.iter())
                    .filter(|(t, _, _)| *t == ty)
                    .map(|(_, s, a)| (s.clone(), a.clone()))
                    .collect();
                // TypeScript populates `types[].supertypes` rather than `generics.supers`.
                if names::code_lang(&hint.path, hint.lang) == LangId::TypeScript {
                    for f in this.files.values().chain(std::iter::once(hint)) {
                        for t in f.types.iter().filter(|t| t.name == ty) {
                            for s in &t.supertypes {
                                if !out.iter().any(|(existing, _)| existing == s) {
                                    out.push((s.clone(), Vec::new()));
                                }
                            }
                        }
                    }
                }
                out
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
                let mut sub: Vec<(String, String)> = params
                    .into_iter()
                    .zip(args.iter().map(|a| apply_subst(a, &subst)))
                    .collect();
                // TS Handbook "Classes > `this` Types": an inherited `this` return is the receiver.
                if names::code_lang(&hint.path, hint.lang) == LangId::TypeScript {
                    sub.push(("this".to_string(), owner.to_string()));
                }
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

    /// The kinds of the loaded types named `name` in files `fam` admits (index read).
    pub(super) fn type_kinds(&self, fam: &dyn Fn(&FileFacts) -> bool, name: &str) -> Vec<TypeKind> {
        (self.named_type_defs(name).into_iter())
            .filter(|(f, t)| fam(f) && t.name == name)
            .map(|(_, t)| t.kind)
            .collect()
    }

    /// The types from `recv` up its supertypes (normalized), `owner` excluded, that `keep`
    /// admits; a type `keep` rejects is not expanded. Walk order, no duplicates.
    pub(super) fn types_between(
        &self,
        fam: &dyn Fn(&FileFacts) -> bool,
        recv: &str,
        owner: &str,
        keep: &dyn Fn(&str) -> bool,
    ) -> Vec<String> {
        let mut between: Vec<String> = Vec::new();
        let mut stack = vec![recv.to_string()];
        while let Some(t) = stack.pop() {
            if t == owner || between.contains(&t) || !keep(&t) {
                continue;
            }
            for (f, td) in self.named_type_defs(&t) {
                if fam(f) && td.name == t {
                    stack.extend(td.supertypes.iter().map(|s| normalize_type_name(s)));
                }
            }
            between.push(t);
        }
        between
    }

    /// The class `X` when `recv` is a name declared `const n: T = new X(..)`.
    // shortcut: `let` never reassigned and destructured declarators are not read.
    fn ts_const_new_type(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
    ) -> Option<String> {
        let ReceiverExpr::Ident(n) = recv else {
            return None;
        };
        let binding = call
            .enclosing_symbol
            .and_then(|i| facts.symbols.get(i))
            .and_then(|s| find_visible_local(&s.locals, n, call.byte_offset, false))
            .or_else(|| facts.top_local(n, call.byte_offset, false))?;
        if !matches!(binding.source, TypeSource::Explicit(_)) {
            return None;
        }
        facts
            .generics
            .ts_const_new
            .iter()
            .find(|(b, _)| *b == binding.decl_byte)
            .map(|(_, c)| c.clone())
    }

    /// TS member lookup (Handbook "Classes > Inheritance"; ECMA-262 [[Get]] on the prototype
    /// chain): a receiver of static type `recv_ty` below `owner` reaches `owner`'s member only
    /// when no type in between declares the name again. `Some(true)` reached for sure,
    /// `Some(false)` not reached, `None` undecided (dispatch: keep `hierarchy`).
    pub(super) fn ts_inherited_binding(
        &mut self,
        _path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        recv_ty: &str,
        owner: &str,
    ) -> Option<bool> {
        if recv_ty == owner {
            return None;
        }
        let ts = |f: &FileFacts| names::code_lang(&f.path, f.lang) == LangId::TypeScript;
        let (rk, ok) = (self.type_kinds(&ts, recv_ty), self.type_kinds(&ts, owner));
        let all = |ks: &[TypeKind], k: TypeKind| !ks.is_empty() && ks.iter().all(|x| *x == k);
        if !self.is_subtype_of(recv_ty, owner) {
            if self.is_subtype_of(owner, recv_ty)
                && let Some(x) = self.ts_const_new_type(facts, call, recv)
                && x != owner
                && !self.is_subtype_of(&x, owner)
                && !self.is_subtype_of(owner, &x)
            {
                return Some(false);
            }
            // Dispatch to a subclass override: not decided here.
            return None;
        }
        let alike = (all(&rk, TypeKind::Class) && all(&ok, TypeKind::Class))
            || (all(&rk, TypeKind::Interface) && all(&ok, TypeKind::Interface));
        if !alike {
            return None;
        }
        let between = self.types_between(&ts, recv_ty, owner, &|t| self.is_subtype_of(t, owner));
        // shortcut: a static and an instance member of one name are treated as one; upgrade if
        // a repo mixes them.
        let hidden = self.named_members(&call.callee_name).any(|(f, s)| {
            ts(f)
                && s.name == call.callee_name
                && s.owner_type
                    .as_deref()
                    .is_some_and(|o| between.iter().any(|b| b == o))
        });
        Some(!hidden)
    }

    /// Java (JLS 8.4.8, 8.4.8.2, 8.4.8.4, 6.6.1, 15.12.4.1, 15.12.4.4): a call on `recv` binds to
    /// `owner`'s method (`Some(true)`), to another declaration (`Some(false)`), or may run either
    /// (`None`).
    pub(super) fn java_inherited_binding(
        &self,
        call: &CallSite,
        recv: &str,
        owner: &str,
        own: &[&SymbolDef],
        how: &str,
    ) -> Option<bool> {
        if own.is_empty() || recv == owner {
            return None;
        }
        let java = |f: &FileFacts| f.lang == LangId::Java;
        let private = |s: &SymbolDef| s.decl.has(MOD_PRIVATE);
        let stat = |s: &SymbolDef| s.decl.has(MOD_STATIC);
        let nonvirtual = how == "super";
        let declared = |ty: &str| -> Vec<&SymbolDef> {
            self.named_members(&call.callee_name)
                .filter(|(f, s)| {
                    java(f)
                        && s.kind == SymbolKind::Method
                        && s.name == call.callee_name
                        && s.owner_type.as_deref() == Some(ty)
                })
                .map(|(_, s)| s)
                .collect()
        };
        // Up: a static method is never reached from a supertype (8.4.8.2, 15.12.4.1); a private
        // method is not inherited, so nothing below overrides it (6.6.1).
        if self.is_subtype_of(owner, recv) {
            if own.iter().all(|s| stat(s)) {
                return Some(false);
            }
            let mine = declared(recv);
            return (!mine.is_empty() && mine.iter().all(|s| private(s))).then_some(false);
        }
        if !self.is_subtype_of(recv, owner) {
            return None;
        }
        if own.iter().all(|s| private(s)) {
            return Some(false);
        }
        let owner_iface = self.type_kinds(&java, owner).first() == Some(&TypeKind::Interface);
        // Every supertype of `recv` that is not `owner` or above it, in walk order.
        let mut beaten = false;
        for t in self.types_between(&java, recv, owner, &|t| !self.is_subtype_of(owner, t)) {
            let Some(k) = self.type_kinds(&java, &t).first().copied() else {
                // A library class above `recv` may declare the method and beat a default.
                if owner_iface && t != "Object" {
                    return None;
                }
                continue;
            };
            let mine: Vec<&SymbolDef> = declared(&t).into_iter().filter(|s| !private(s)).collect();
            if !mine.is_empty() {
                // Declared again below the owner: an override or an overload, either may run.
                if self.is_subtype_of(&t, owner) {
                    let same = mine
                        .iter()
                        .any(|m| own.iter().any(|o| o.params.len() == m.params.len()));
                    let hides = own.iter().all(|s| stat(s)) && mine.iter().all(|m| stat(m));
                    // 8.4.8.2: a static of the same arity below hides it; 15.12.4.4: `super` never dispatches.
                    return (same && (hides || nonvirtual)).then_some(false);
                }
                // 8.4.8.4: a class method of the same arity wins over the interface's default.
                beaten |= owner_iface
                    && k != TypeKind::Interface
                    && mine
                        .iter()
                        .any(|m| own.iter().any(|o| o.params.len() == m.params.len()));
            }
        }
        Some(!beaten)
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
