//! Type inference: the type of a call's receiver, of a local, a field or a call's result.

use super::*;

impl QuerySession {
    pub(super) fn resolve_receiver_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        depth: u8,
    ) -> Option<(String, String)> {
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
                    self.resolve_receiver_type(file_path, facts, ctx, inner, depth);
                }
                self.warming = false;
            }
        }
        let (cutoffs, blind_hits) = (self.depth_cutoffs, self.blind_hits);
        let found = self
            .resolve_receiver_type_uncached(file_path, facts, call, recv, depth)
            // C# §8.3.11: a member chain through a tuple's element, which that walk (it reads
            // fields of named types) gives up on.
            .or_else(|| self.cs_tuple_chain(facts, call, recv));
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
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        depth: u8,
    ) -> Option<(String, String)> {
        match recv {
            // `*w` of an owned value is what its `deref` gives, not `w`'s type.
            ReceiverExpr::Star(_, at) if facts.generics.rust_star.contains(&(*at, true)) => None,
            ReceiverExpr::RustCall { call: inner, .. } | ReceiverExpr::Star(inner, _) => {
                self.resolve_receiver_type_uncached(file_path, facts, call, inner, depth)
            }
            ReceiverExpr::This => {
                // TS Handbook "Declaring `this` in a Function": the declared `this` type wins.
                if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                    && let Some(sym) = call.enclosing_symbol.and_then(|i| facts.symbols.get(i))
                    && let Some(first) = sym.params.first()
                    && first.name == "this"
                    && let Some(tr) = &first.type_ref
                {
                    return Some((self.pinned_type(facts, tr, None), "this param".to_string()));
                }
                let inner = call.enclosing_type.as_ref()?;
                let mut owner = outer_declaring(facts, inner, &call.callee_name)
                    .unwrap_or_else(|| inner.clone());
                // C#, Java (JLS 15.12.1): an inherited method, or a `using static` /
                // `import static` class's (`Helpers.Make()` as `Make()`), when the class itself
                // declares none of that name.
                if matches!(facts.lang, LangId::CSharp | LangId::Java)
                    && !call.callee_name.is_empty()
                {
                    // C# §12.8.4, Java JLS 15.12.1: the type's own and inherited members come
                    // before those of the class around it.
                    // shortcut: a base class that is not loaded is not seen; the containing
                    // class's method is then taken as exact.
                    let mut inherited = self.nearest_declaring(inner, &call.callee_name, facts);
                    // Java: when two nested classes in this file share a simple name,
                    // `nearest_declaring` sees the first one; pick the enclosing `TypeDef`.
                    if facts.lang == LangId::Java
                        && !self.declares_method(facts, &inherited, &call.callee_name)
                        && let Some(sup) = facts
                            .types
                            .iter()
                            .filter(|t| {
                                t.name == *inner
                                    && t.kind == TypeKind::Class
                                    && t.span.start_byte <= call.byte_offset
                                    && call.byte_offset <= t.span.end_byte
                            })
                            .min_by_key(|t| t.span.end_byte - t.span.start_byte)
                            .and_then(|t| t.supertypes.first())
                            .filter(|b| {
                                !std::iter::once(facts)
                                    .flat_map(|f| &f.types)
                                    .chain(self.named_type_defs(b).into_iter().map(|(_, t)| t))
                                    .any(|t| {
                                        eq_name(&t.name, b, false) && t.kind == TypeKind::Interface
                                    })
                            })
                            .cloned()
                    {
                        let found = self.nearest_declaring(&sup, &call.callee_name, facts);
                        if self.declares_method(facts, &found, &call.callee_name) {
                            inherited = found;
                        }
                    }
                    owner = if self.declares_method(facts, &inherited, &call.callee_name)
                        || owner == *inner
                    {
                        inherited
                    } else {
                        self.nearest_declaring(&owner, &call.callee_name, facts)
                    };
                    if !self.declares_method(facts, &owner, &call.callee_name)
                        && let Some(class) = facts
                            .imports
                            .iter()
                            .filter(|i| i.module_path.starts_with(STATIC_USING))
                            .map(|i| i.original_name.clone())
                            .find(|c| {
                                let files = self.files_for_type(c, facts);
                                self.load_files_parallel(&files);
                                self.declares_method(facts, c, &call.callee_name)
                            })
                    {
                        owner = class;
                    }
                }
                let owner = self.pin(facts, &owner.clone(), owner, Some(call.byte_offset));
                Some((owner, "this/self".to_string()))
            }
            // `<app-child [item]>`: the class whose selector def (loaded as a producer of the
            // queried owner) names the tag.
            // `<UserCard :title>`: the `.vue`/`.svelte` file def, loaded with the prop it declares.
            ReceiverExpr::Constructed(t) if t.starts_with('<') => {
                let tag = t.trim_matches(['<', '>']);
                std::iter::once(facts)
                    .chain(self.files.values())
                    .flat_map(|f| &f.symbols)
                    .filter(|s| s.name == tag && s.owner_type.is_none())
                    .find_map(|s| s.return_type.as_ref())
                    .map(|r| (r.base.clone(), t.clone()))
            }
            ReceiverExpr::Constructed(t) => {
                // TS: a re-exported or renamed class is the declaration the import binds to.
                // shortcut: `Cast` and static receivers of such a class keep the one-import
                // path; upgrade when needed.
                if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript {
                    if let Some(imp) = facts
                        .imports
                        .iter()
                        .find(|i| i.local_name == *t && i.original_name != "*")
                        .cloned()
                        && let Some((file, name)) = self.ts_import_origin(file_path, &imp)
                        && (name != *t
                            || !self
                                .imported_files(file_path, LangId::TypeScript, &imp)
                                .contains(&file))
                    {
                        return Some((self.ts_pinned(&file, &name, facts), "new".to_string()));
                    }
                    let has_type = facts.types.iter().any(|td| td.name == *t)
                        || self.named_type_defs(t).iter().any(|(_, td)| td.name == *t);
                    if !has_type
                        && let Some(raw) = self.receiver_declared_type(
                            facts,
                            call.enclosing_symbol,
                            call.enclosing_type.as_deref(),
                            call.byte_offset,
                            &ReceiverExpr::Ident(t.clone()),
                        )
                    {
                        let base = normalize_type_name(&raw);
                        let fn_raw = facts
                            .fn_aliases
                            .iter()
                            .find(|(n, _)| n == &base)
                            .map_or(raw.as_str(), |(_, v)| v.as_str());
                        let found = if fn_raw.trim_start().starts_with("new")
                            && fn_raw.trim_start().get(3..).is_some_and(|r| {
                                r.starts_with(|c: char| c.is_whitespace() || c == '(' || c == '<')
                            }) {
                            ts_fn_result(fn_raw)
                                .map(|r| self.pinned_type(facts, &TypeRef::from_raw(&r), None))
                        } else if !base.is_empty() {
                            self.resolve_declared_return_type(
                                file_path,
                                facts,
                                call.enclosing_symbol,
                                call.enclosing_type.as_deref(),
                                call.byte_offset,
                                Some(&ReceiverExpr::Cast(base)),
                                "new",
                                0,
                                None,
                                depth + 1,
                            )
                        } else {
                            None
                        };
                        if let Some(res) = found
                            && !res.is_empty()
                        {
                            return Some((res, "construct signature".to_string()));
                        }
                    }
                }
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
                    resolve_import_alias(facts, t),
                    written_at(facts, call.byte_offset),
                );
                Some((resolved, "cast".to_string()))
            }
            // TS/JS digit subscript (`xs[0]`): try tuple element type; fallback keeps arrays and JS
            // as they were (reading `xs[0]` as `xs`).
            ReceiverExpr::Field(base, field)
                if names::code_lang(&facts.path, facts.lang).is_ts_js()
                    && !field.is_empty()
                    && field.bytes().all(|b| b.is_ascii_digit()) =>
            {
                if let Some(raw) = self.receiver_declared_type(
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    recv,
                ) {
                    return Some((
                        self.pinned_type(facts, &TypeRef::from_raw(&raw), None),
                        "tuple element".to_string(),
                    ));
                }
                self.resolve_receiver_type(file_path, facts, call, base, depth + 1)
            }
            // TS/JS string-literal subscript (`rec["k"]`): try index signature, else property `k`;
            // fallback keeps JS and unresolved lookups reading `x["k"]` as `x`.
            ReceiverExpr::Field(base, field)
                if names::code_lang(&facts.path, facts.lang).is_ts_js()
                    && (field.starts_with('"') || field.starts_with('\'')) =>
            {
                if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript {
                    if let Some(raw) = self.receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        base,
                    ) && let Some(v) = ts_index_value(&raw)
                    {
                        return Some((
                            self.pinned_type(facts, &TypeRef::from_raw(&v), None),
                            "index signature".to_string(),
                        ));
                    }
                    let key = field
                        .strip_prefix('"')
                        .and_then(|s| s.strip_suffix('"'))
                        .or_else(|| field.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')))
                        .unwrap_or(field);
                    if let Some((ty, _)) =
                        self.resolve_receiver_type(file_path, facts, call, base, depth + 1)
                        && let Some(ft) = self.resolve_field_type(&ty, key, file_path)
                    {
                        return Some((ft, format!("field .{key}")));
                    }
                }
                self.resolve_receiver_type(file_path, facts, call, base, depth + 1)
            }
            ReceiverExpr::Field(base, field) => {
                let (ty, _) =
                    self.resolve_receiver_type(file_path, facts, call, base, depth + 1)?;
                let mut ty = self.resolve_field_type(&ty, field, file_path)?;
                // `duo.Swap().First` of a `Duo<TRight, TLeft>`: the type argument, as the name
                // and field-chain arms do.
                if facts.lang == LangId::CSharp
                    && is_type_param(&ty)
                    && let Some(raw) = self.receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        recv,
                    )
                {
                    ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                }
                Some((ty, format!("field .{field}")))
            }
            ReceiverExpr::Element(inner) => {
                let declared = |this: &Self, r: &ReceiverExpr| {
                    this.receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        r,
                    )
                };
                // A dictionary yields its value type, a collection its element.
                if let Some(raw) = declared(self, recv) {
                    return Some((
                        self.pinned_type(facts, &TypeRef::from_raw(&raw), None),
                        "element".to_string(),
                    ));
                }
                // A declared non-collection type may have its own indexer (`Cell this[int]`);
                // shortcut: the argument count is assumed to be 1. An undeclared receiver is
                // skipped: its resolved type may be a collection's element, not the collection.
                if declared(self, inner).is_some()
                    && let Some(ret) = self.resolve_call_return_type(
                        file_path,
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        Some(inner),
                        "this",
                        1,
                        depth + 1,
                    )
                {
                    // C# §12.8.12.4: of several indexers the subscript's types pick one.
                    // Undecided, or the picked one declares a type parameter (not substituted
                    // here): the first indexer's type, but not sure (listed as probable).
                    if facts.lang == LangId::CSharp
                        && let Some((owner, _)) =
                            self.resolve_receiver_type(file_path, facts, call, inner, depth + 1)
                        && let Some(picked) =
                            self.cs_indexer(facts, call, inner, &normalize_type_name(&owner))
                    {
                        let ty = match picked.filter(|raw| !is_type_param(raw)) {
                            Some(raw) => self.pinned_type(facts, &TypeRef::from_raw(&raw), None),
                            None => {
                                self.blind_hits += 1;
                                ret
                            }
                        };
                        return Some((ty, "indexer".to_string()));
                    }
                    return Some((ret, "indexer".to_string()));
                }
                self.resolve_receiver_type(file_path, facts, call, inner, depth + 1)
            }
            // C# §12.20, §12.17: the operand type the other one converts to. Read as: the same
            // type, or the base of the two (no user conversion exists between a class and its
            // base, §15.10.4). One operand without a known type: the other's, not sure (probable).
            // shortcut: only the two types' own files are loaded; a base further up in a file
            // that is not loaded leaves unrelated-looking types without an answer.
            ReceiverExpr::Either(x, y) => {
                // An operand is a value: a type name (`Uri.Http` read as a nested type) is not.
                let mut operand = |r: &ReceiverExpr| {
                    self.resolve_receiver_type(file_path, facts, call, r, depth + 1)
                        .filter(|(_, how)| how != "static")
                };
                let a = operand(x);
                let b = operand(y);
                let (ty, _) = match (a, b) {
                    (Some(a), Some(b)) => {
                        let (na, nb) = (normalize_type_name(&a.0), normalize_type_name(&b.0));
                        if na == nb {
                            // Same-named twins disagree, as in `resolve_local`.
                            if pin_of(&a.0).zip(pin_of(&b.0)).is_some_and(|(p, q)| p != q) {
                                return None;
                            }
                            a
                        } else {
                            for t in [&na, &nb] {
                                let files = self.files_for_type(t, facts);
                                self.load_files_parallel(&files);
                            }
                            if self.cs_subtype(&na, &nb) == Some(true) {
                                b
                            } else if self.cs_subtype(&nb, &na) == Some(true) {
                                a
                            } else {
                                return None;
                            }
                        }
                    }
                    (Some(t), None) | (None, Some(t)) => {
                        self.blind_hits += 1;
                        t
                    }
                    (None, None) => return None,
                };
                Some((ty, "either operand".to_string()))
            }
            ReceiverExpr::Implicit | ReceiverExpr::Sql | ReceiverExpr::Unknown => None,
            ReceiverExpr::Lookup {
                receiver,
                method,
                arg_count,
                class,
            } => {
                // Java JLS 15.12.2.1: written type arguments `<C2>`.
                if facts.lang == LangId::Java
                    && let Some(w) = class.strip_prefix('<').and_then(|c| c.strip_suffix('>'))
                {
                    if let Some(raw) = self.call_raw(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        receiver.as_deref(),
                        method,
                        *arg_count,
                        Some(w),
                    ) && let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None)
                        && !ty.is_empty()
                        && !is_type_param(&ty)
                    {
                        return Some((ty, format!("lookup {method}<>()")));
                    }
                    return self.resolve_receiver_type(
                        file_path,
                        facts,
                        call,
                        &ReceiverExpr::CallChain {
                            receiver: receiver.clone(),
                            method: method.clone(),
                            arg_count: *arg_count,
                        },
                        depth + 1,
                    );
                }
                let dotnet = facts.lang.is_cs_vb();
                // C#/VB `Get<IRepo, int>`: the explicit type arguments.
                let type_arg = |i: usize| {
                    let arg = split_top_level(class, ',')
                        .get(i)
                        .map(|a| a.trim().to_string())?;
                    let ty = qualified_type(facts, &TypeRef::from_raw(&arg));
                    (!ty.is_empty()).then(|| (ty, format!("lookup {method}<>()")))
                };
                let factory = dotnet && GENERIC_FACTORY_METHODS.contains(&method.as_str());
                // Java's class-literal argument fixes only a repo method's `Class<T>` parameter;
                // a library's (`LoggerFactory.getLogger(Foo.class)`) says nothing.
                let java = facts.lang == LangId::Java;
                // The context `resolve_declared_return_type` gives the inner receiver, so the
                // memo answers its request and the inner chain is resolved once.
                let inner_call = CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: method.clone(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: call.enclosing_symbol,
                    enclosing_type: call.enclosing_type.clone(),
                    line: 0,
                    byte_offset: call.byte_offset,
                };
                if !java
                    && self.is_outside_callee(
                        file_path,
                        facts,
                        &inner_call,
                        receiver.as_deref(),
                        method,
                        depth,
                    )
                {
                    if factory {
                        return type_arg(0);
                    }
                    if !dotnet && let Some(class) = self.repo_class(class, facts) {
                        return Some((class, format!("lookup {method}()")));
                    }
                    // `useContext(CartContext)`: a context value, typed where it is created.
                    if method == "useContext" {
                        // An imported context is a value, not the class its capital suggests.
                        if let Some(imp) = facts.imports.iter().find(|i| i.local_name == *class)
                            && let Some(found) = self.imported_value_type(facts, imp, depth)
                        {
                            return Some(found);
                        }
                        let ctx = ReceiverExpr::Ident(class.clone());
                        return self.resolve_receiver_type(file_path, facts, call, &ctx, depth + 1);
                    }
                }
                // A repo method returning its own type parameter: `T GetDependency<T>()`.
                let declared = self.resolve_declared_return_type(
                    file_path,
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    receiver.as_deref(),
                    method,
                    *arg_count,
                    None,
                    depth + 1,
                );
                match &declared {
                    Some(t) if is_type_param(t) => {
                        if java {
                            if std::iter::once(facts)
                                .chain(self.files.values())
                                .flat_map(|f| &f.symbols)
                                .any(|s| s.name == *method && class_param(s).as_ref() == Some(t))
                            {
                                return Some((class.clone(), format!("lookup {method}()")));
                            }
                        } else if let Some(i) = self.method_type_param(facts, method, t) {
                            return type_arg(i);
                        }
                    }
                    None if factory => return type_arg(0),
                    // A library data client's `client.fetch(User.class, name)`, JPA's
                    // `em.find(User.class, id)`.
                    None if java
                        && *arg_count >= 2
                        && matches!(
                            method.as_str(),
                            "fetch" | "get" | "list" | "listAll" | "find" | "getReference"
                        ) =>
                    {
                        return Some((class.clone(), format!("lookup {method}()")));
                    }
                    // `AnnotatedElement.getAnnotation(Class<A>)` returns an `A`.
                    None if java
                        && *arg_count == 1
                        && matches!(method.as_str(), "getAnnotation" | "getDeclaredAnnotation") =>
                    {
                        return Some((class.clone(), format!("lookup {method}()")));
                    }
                    _ => {}
                }
                // C# `Build<Maker>()`: the written type arguments in the method's result type; a
                // constrained `T` (held as its bound) and `Shelf<T>` too.
                if facts.lang == LangId::CSharp
                    && let Some(raw) = self.call_raw(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        receiver.as_deref(),
                        method,
                        *arg_count,
                        Some(class),
                    )
                    && cs_tuple_elems(&raw).is_none()
                    && let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None)
                    && !ty.is_empty()
                {
                    return Some((ty, format!("lookup {method}<>()")));
                }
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
            ReceiverExpr::Ident(name) => {
                let (ty, how) = self.resolve_ident_type(
                    file_path,
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    name,
                    depth,
                )?;
                if how == "super" && !call.callee_name.is_empty() {
                    return Some((self.nearest_declaring(&ty, &call.callee_name, facts), how));
                }
                if matches!(facts.lang, LangId::CSharp | LangId::Java)
                    && matches!(how.as_str(), "param" | "static")
                    && !call.callee_name.is_empty()
                    && let Some(cons) = facts
                        .generics
                        .cs_constraints
                        .iter()
                        .find(|(i, n, _)| Some(*i) == call.enclosing_symbol && n == name)
                        .map(|(_, _, c)| c.clone())
                    && let Some(c) = self.cs_constraint_owner(facts, &cons, &call.callee_name)
                {
                    return Some((self.pinned_name(facts, &c), how));
                }
                // A field typed by a type parameter of a generic base (`T Sut` of `TestBase<T>`).
                if is_type_param(&ty)
                    && let Some(raw) = self.receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        recv,
                    )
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
                    && let Some(raw) = self.receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        recv,
                    )
                {
                    let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                    return Some((ty, format!("field .{}", parts[parts.len() - 1])));
                }
                if parts.is_empty() {
                    return None;
                }
                let mut start = 0;
                let (mut cur_type, mut how) = if parts[0] == "this" {
                    let t = call.enclosing_type.as_ref()?.clone();
                    (t, "this".to_string())
                } else if let Some(found) = self.resolve_ident_type(
                    file_path,
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    &parts[0],
                    depth,
                ) {
                    found
                } else if facts.lang == LangId::Java
                    && parts[0].starts_with(|c: char| c.is_lowercase())
                {
                    // JLS 6.5.2: an ambiguous name that is no variable or type in scope is a
                    // package; `pkg.Type` names the type of that package.
                    let k = parts.iter().skip(1).position(|p| starts_uppercase(p))? + 1;
                    let pkg = parts[..k].join(".");
                    let ty = &parts[k];
                    let files = self.files_for_type(ty, facts);
                    self.load_files_parallel(&files);
                    let in_pkg = self.named_type_defs(ty).into_iter().any(|(f, td)| {
                        f.lang == LangId::Java
                            && td.name == *ty
                            && self.home_at(&f.path, LangId::Java, td.span.start_byte) == pkg
                    });
                    if !in_pkg {
                        return None;
                    }
                    start = k;
                    (
                        self.pin(
                            facts,
                            &parts[..=k].join("."),
                            ty.clone(),
                            Some(call.byte_offset),
                        ),
                        "static".to_string(),
                    )
                } else {
                    return None;
                };
                let mut declared: Option<(usize, String)> = None;
                for (i, field) in parts.iter().enumerate().skip(start + 1) {
                    // §8.3.12: `.Value` of a `Gauge?` is the `Gauge`.
                    if facts.lang == LangId::CSharp
                        && field == "Value"
                        && self.cs_nullable_struct(facts, call, &parts[..i], &cur_type)
                    {
                        how = "field .Value".to_string();
                        continue;
                    }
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
                        None if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript => {
                            let prefix = if i == 1 {
                                ReceiverExpr::Ident(parts[0].clone())
                            } else {
                                ReceiverExpr::FieldChain(parts[..i].to_vec())
                            };
                            let raw = self.receiver_declared_type(
                                facts,
                                call.enclosing_symbol,
                                call.enclosing_type.as_deref(),
                                call.byte_offset,
                                &prefix,
                            )?;
                            let v = ts_index_value(&raw)?;
                            cur_type = self.pinned_type(facts, &TypeRef::from_raw(&v), None);
                            how = "index signature".to_string();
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
                            _ => self.receiver_declared_type(
                                facts,
                                call.enclosing_symbol,
                                call.enclosing_type.as_deref(),
                                call.byte_offset,
                                &ReceiverExpr::FieldChain(parts[..=i].to_vec()),
                            ),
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

    /// Whether `receiver.method` (or a bare `method`) is a library's, not the repo's: a bare name
    /// imported from a package, or a method of a receiver whose type the repo does not declare
    /// (`TestBed`, `ModuleRef`, an unresolved `app`), except built-ins and collections
    /// (`Map.get(Key)` yields a value, not the key).
    // shortcut: a bare callee imported through a path alias counts as a package's; resolve the
    // alias if a repo defines its own `inject` that way without a declared return type.
    pub(super) fn is_outside_callee(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        depth: u8,
    ) -> bool {
        let Some(recv) = receiver else {
            return !facts
                .symbols
                .iter()
                .any(|s| s.name == method && s.owner_type.is_none())
                && facts
                    .imports
                    .iter()
                    .any(|i| i.local_name == method && !is_local_import(&i.module_path));
        };
        if self.is_collection_receiver(
            facts,
            call.enclosing_symbol,
            call.enclosing_type.as_deref(),
            call.byte_offset,
            recv,
        ) {
            return false;
        }
        let Some((ty, _)) = self.resolve_receiver_type(file_path, facts, call, recv, depth + 1)
        else {
            return true;
        };
        let ty = normalize_type_name(&ty);
        if BUILTIN_RECEIVER_TYPES.contains(&ty.as_str()) {
            return false;
        }
        let declares = |f: &FileFacts| f.types.iter().any(|t| t.name == ty);
        if declares(facts) || self.files.values().any(declares) {
            return false;
        }
        let files = self.files_for_type(&ty, facts);
        self.load_files_parallel(&files);
        !files
            .iter()
            .any(|p| self.files.get(p).is_some_and(declares))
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
        let files =
            self.imported_files(&facts.path, names::code_lang(&facts.path, facts.lang), imp);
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
            let found = self.resolve_type_source(&p, &other, None, None, decl, &source, depth + 1);
            if let Some((ty, _)) = found {
                return Some((ty, "import".to_string()));
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_ident_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        name: &str,
        depth: u8,
    ) -> Option<(String, String)> {
        if self.too_deep(depth) {
            return None;
        }
        let ci = facts.lang.is_case_insensitive();
        if name.eq_ignore_ascii_case("this") || name.eq_ignore_ascii_case("self") {
            return enclosing_type.map(|t| (t.to_string(), "this/self".to_string()));
        }
        // `super.m()`, C# `base.M()`, VB `MyBase.M()`: the base class, the first supertype the
        // class names.
        if name == "super"
            || (facts.lang == LangId::CSharp && name == "base")
            || (facts.lang == LangId::VisualBasic && name.eq_ignore_ascii_case("MyBase"))
        {
            let sup = facts
                .types
                .iter()
                .find(|t| Some(t.name.as_str()) == enclosing_type)?
                .supertypes
                .first()?;
            return Some((self.pinned_name(facts, sup), "super".to_string()));
        }
        // Java `T.super.m()` (15.12.1): T is an interface, or a lexically enclosing class whose
        // superclass is meant.
        if facts.lang == LangId::Java
            && let Some(t) = name.strip_suffix(".super")
        {
            let class = facts
                .types
                .iter()
                .find(|td| td.name == t && td.kind == TypeKind::Class);
            return match class {
                Some(td) => Some((
                    self.pinned_name(facts, td.supertypes.first()?),
                    "super".into(),
                )),
                None => Some((self.pinned_name(facts, t), "super".into())),
            };
        }

        if let Some(sym_idx) = enclosing_sym
            && let Some(sym) = facts.symbols.get(sym_idx)
        {
            // 1. Local bindings (prefer latest visible binding before `byte_offset`).
            if let Some((chosen, branches)) =
                local_with_branches(&sym.locals, name, byte_offset, ci)
            {
                return self.resolve_local(
                    file_path,
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    chosen,
                    &branches,
                    depth,
                );
            }

            // 2. Method/function parameters.
            for param in &sym.params {
                if eq_name(&param.name, name, ci)
                    && let Some(tr) = &param.type_ref
                {
                    return Some((
                        self.pinned_type(facts, tr, written_at(facts, byte_offset)),
                        "param".to_string(),
                    ));
                }
            }
        }

        // 3. Fields on enclosing type (and supertypes).
        let bare_fields = !facts.lang.fields_need_receiver();
        if bare_fields
            && let Some(owner) = enclosing_type
            && let Some(field_ty) = self.resolve_field_type(owner, name, file_path)
        {
            return Some((field_ty, "field".to_string()));
        }
        // A local or parameter of an enclosing function, captured by a method of an anonymous
        // class (`new TypeAdapter<T>() { void write(..) { delegate.write(..); } }`).
        let mut outer = enclosing_sym.and_then(|i| enclosing_function(facts, i));
        while let Some(o) = outer {
            let sym = &facts.symbols[o];
            if let Some((chosen, branches)) =
                local_with_branches(&sym.locals, name, byte_offset, ci)
            {
                return self.resolve_local(
                    file_path,
                    facts,
                    Some(o),
                    sym.owner_type.as_deref(),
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
                    self.pinned_type(facts, tr, written_at(facts, byte_offset)),
                    "param".to_string(),
                ));
            }
            outer = enclosing_function(facts, o);
        }
        // A field of an enclosing class is in scope in a nested one (a JUnit `@Nested` class).
        if bare_fields && let Some(inner) = enclosing_type {
            for outer in lexical_outers(facts, inner) {
                if let Some(field_ty) = self.resolve_field_type(&outer, name, file_path) {
                    return Some((field_ty, "field".to_string()));
                }
            }
        }

        // Module-level variables are visible inside functions after their own locals, params
        // and fields; a same-named parameter hides them even when its type is unknown.
        let param_shadows = enclosing_sym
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
            && let Some(binding) = facts.top_local(name, byte_offset, ci)
            && let Some(found) = self.resolve_type_source(
                file_path,
                facts,
                enclosing_sym,
                enclosing_type,
                binding.decl_byte,
                &binding.source,
                depth + 1,
            )
        {
            return Some(found);
        }

        // An imported module-level value (`import { repo } from './repo'` of
        // `export const repo = new Repo()`): its type where it is declared.
        if matches!(
            names::code_lang(&facts.path, facts.lang),
            LangId::TypeScript | LangId::JavaScript | LangId::Python
        ) && name.starts_with(char::is_lowercase)
            && let Some(imp) = facts.imports.iter().find(|i| i.local_name == name)
            && let Some(found) = self.imported_value_type(facts, imp, depth)
        {
            return Some(found);
        }

        // C# `using static Util.Kind;` (§14.5.4): a bare `Red` is that type's member, unless the repo declares a type of the name.
        if facts.lang == LangId::CSharp
            && !std::iter::once(facts)
                .chain(self.files.values())
                .any(|f| f.types.iter().any(|t| t.name == name))
        {
            let classes: Vec<String> = facts
                .imports
                .iter()
                .filter(|i| i.module_path.starts_with(STATIC_USING))
                .map(|i| i.original_name.clone())
                .collect();
            for class in classes {
                if let Some(ty) = self.resolve_field_type(&class, name, file_path) {
                    return Some((ty, format!("field .{name}")));
                }
            }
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
            || (names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                && facts.symbols.iter().any(|s| {
                    s.owner_type.is_none()
                        && s.decl.has(MOD_NAMESPACE)
                        && eq_name(&s.name, name, ci)
                }))
        {
            let pinned = self.pin(facts, name, unaliased, Some(byte_offset));
            return Some((pinned, "static".to_string()));
        }
        // The browser's global `window` (its `interface Window` may be extended by the repo).
        if name == "window" && facts.lang.is_ts_js() {
            return Some(("Window".to_string(), "global".to_string()));
        }

        None
    }

    /// A local's type from its visible binding and the branch reassignments that may follow it
    /// (see [`local_with_branches`]): a type only when all of them agree. A `null` binding says
    /// nothing when values come after it (`let found = None; .. found = Some(it)`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_local(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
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
                file_path,
                facts,
                enclosing_sym,
                enclosing_type,
                b.decl_byte,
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
        file_path: &Path,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        source: &TypeSource,
        depth: u8,
    ) -> Option<(String, String)> {
        if self.too_deep(depth) {
            return None;
        }
        match source {
            TypeSource::Explicit(tr) | TypeSource::Promoted(tr) => Some((
                self.pinned_type(facts, tr, written_at(facts, byte_offset)),
                "local".to_string(),
            )),
            TypeSource::Constructed(t) => Some((
                self.pin(
                    facts,
                    t,
                    resolve_import_alias(facts, t),
                    written_at(facts, byte_offset),
                ),
                "inferred new".to_string(),
            )),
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
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: String::new(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                // C# §8.3.11: an element of a tuple, read from the tuple type as written when
                // the member is not found as a field of a named type.
                let element = |this: &Self| {
                    (facts.lang == LangId::CSharp).then_some(())?;
                    let raw = this.receiver_declared_type(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        receiver,
                    )?;
                    cs_tuple_elems(&raw)?;
                    let elem = this.member_raw(facts, &raw, field)?;
                    let ty = this.pinned_type(facts, &TypeRef::from_raw(&elem), None);
                    (!ty.is_empty() && !is_type_param(&ty))
                        .then(|| (ty, format!("inferred field .{field}")))
                };
                let Some((base_ty, _)) =
                    self.resolve_receiver_type(file_path, facts, &dummy_call, receiver, depth + 1)
                else {
                    return element(self);
                };
                let Some(mut field_ty) = self.resolve_field_type(&base_ty, field, file_path) else {
                    return element(self);
                };
                if is_type_param(&field_ty)
                    && let Some(raw) = self
                        .receiver_declared_type(
                            facts,
                            enclosing_sym,
                            enclosing_type,
                            byte_offset,
                            receiver,
                        )
                        .and_then(|raw| self.member_raw(facts, &raw, field))
                {
                    field_ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                }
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
            // Only Go's rules type a range key.
            TypeSource::Opaque | TypeSource::KeyOf(_) => None,
            TypeSource::Branch(inner) => self.resolve_type_source(
                file_path,
                facts,
                enclosing_sym,
                enclosing_type,
                byte_offset,
                inner,
                depth,
            ),
            TypeSource::OneOf(all) => {
                let mut found: Option<(String, String)> = None;
                for s in all.iter().filter(|s| !s.is_null()) {
                    let (ty, how) = self.resolve_type_source(
                        file_path,
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        s,
                        depth + 1,
                    )?;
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
                if facts.lang == LangId::Java {
                    let base = normalize_type_name(fn_type);
                    self.load_files_parallel(&self.files_for_type(&base, facts));
                    let raw = self.java_sam_param(facts, fn_type, *index, false)?;
                    Some((
                        self.pinned_type(facts, &TypeRef::from_raw(&raw), None),
                        "param".to_string(),
                    ))
                } else {
                    // shortcut: only aliases the file itself declares are followed.
                    let ci = facts.lang.is_case_insensitive();
                    let tr = callback_param_via_aliases(facts, fn_type, *index, ci, 0)?;
                    Some((self.pinned_type(facts, &tr, None), "param".to_string()))
                }
            }
            TypeSource::Receiver(receiver) => {
                let dummy_call = CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: String::new(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                self.resolve_receiver_type(file_path, facts, &dummy_call, receiver, depth + 1)
            }
            TypeSource::ElementOf(receiver) => {
                let bound = if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                    && let ReceiverExpr::CallChain {
                        receiver: None,
                        method,
                        ..
                    } = receiver
                {
                    self.ts_free_fn_bound(file_path, facts, method)
                } else {
                    false
                };
                if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                    && let ReceiverExpr::CallChain {
                        receiver: None,
                        method,
                        ..
                    } = receiver
                    && let Some(def) = self.ts_generic_def(facts, method)
                    && let Some(raw) = def.return_type.as_ref().map(|t| t.raw.as_str())
                    && let Some(elem) = ts_iter_elem(raw)
                    && !elem.is_empty()
                    && !def.decl.type_params.iter().any(|(tp, _)| tp == &elem)
                {
                    let ty = self.pinned_type(facts, &TypeRef::from_raw(&elem), None);
                    if !ty.is_empty() {
                        if !bound {
                            self.blind_hits += 1;
                        }
                        return Some((ty, "element".to_string()));
                    }
                }
                let dummy_call = CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: String::new(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                if let Some(raw) = self.receiver_declared_type(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    receiver,
                ) {
                    // `foreach (var kv in dict)`: a pair whose `.Key`/`.Value` `resolve_field_type`
                    // reads.
                    if let Some((k, v)) = dictionary_args(&raw) {
                        return Some((format!("KeyValuePair<{k}, {v}>"), "element".to_string()));
                    }
                    // `var l = new List<Foo>()` resolves to `List`; its element is `Foo`.
                    let tr = TypeRef::from_raw(&raw);
                    if tr.unwrapped.is_some() {
                        return Some((self.pinned_type(facts, &tr, None), "element".to_string()));
                    }
                    if facts.lang == LangId::CSharp
                        && let Some(el) = self.cs_query_element(facts, &raw)
                    {
                        return Some((el, "element".to_string()));
                    }
                }
                // Collections unwrap to their element (`List<Storage>` -> `Storage`).
                let (ty, _) =
                    self.resolve_receiver_type(file_path, facts, &dummy_call, receiver, depth + 1)?;
                Some((ty, "element".to_string()))
            }
            TypeSource::CallbackParam {
                receiver,
                method,
                arg_count,
                arg_index,
                param_index,
            } => {
                let declared = self.resolve_declared_return_type(
                    file_path,
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    receiver.as_ref(),
                    method,
                    *arg_count,
                    Some((*arg_index, *param_index)),
                    depth + 1,
                );
                // Fills the memo the `&self` lookups below read.
                let ts_bound = names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                    && receiver.is_none()
                    && param_index.is_some()
                    && self.ts_free_fn_bound(file_path, facts, method);
                // Moq `mock.Setup(r => r.Get(1))` on a `Mock<IRepo<Order>>`: the lambda gets
                // the mocked type, a library's generic the repo never declares.
                let moq = || {
                    let raw = self.receiver_declared_type(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        receiver.as_ref()?,
                    )?;
                    (facts.lang == LangId::CSharp
                        && *arg_index == 0
                        && *param_index == Some(0)
                        && MOQ_LAMBDA_METHODS.contains(&method.as_str()))
                    .then_some(())?;
                    let inner = raw.trim().strip_prefix("Mock<")?.strip_suffix('>')?;
                    Some(inner.trim().to_string())
                };
                // C# §12.7: `var (a, b) = e` takes a tuple apart by its elements (no method
                // runs, §8.3.11) and any other value by `e.Deconstruct(out a, out b)`, which a
                // positional record declares without writing it. `written`: the type of `e` as
                // the source writes it; `declared` above has loaded the files it is read from.
                let written = receiver
                    .as_ref()
                    .filter(|_| {
                        facts.lang == LangId::CSharp
                            && method == "Deconstruct"
                            && param_index.is_none()
                    })
                    .and_then(|r| {
                        self.receiver_declared_type(
                            facts,
                            enclosing_sym,
                            enclosing_type,
                            byte_offset,
                            r,
                        )
                    });
                if let Some(raw) = &written
                    && let Some(elems) = cs_tuple_elems(raw)
                {
                    let (elem, _) = elems
                        .get(*arg_index)
                        .filter(|_| elems.len() == *arg_count)?;
                    let ty = self.pinned_type(facts, &TypeRef::from_raw(elem), None);
                    return (*elem != "var" && !ty.is_empty() && !is_type_param(&ty))
                        .then(|| (ty, "tuple element".to_string()));
                }
                // C# §12.6.3.7: a lambda's parameter typed by a type parameter that the other
                // arguments of the call, or the receiver's type arguments, fix. `declared` above
                // has loaded the file the method is read from; `byte_offset` is the binding's
                // declaration, the lambda's start, which the call is found by.
                let lambda = || {
                    let p = (*param_index)
                        .filter(|_| matches!(facts.lang, LangId::CSharp | LangId::Java))?;
                    let raw = self.lambda_param_raw(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        receiver.as_ref(),
                        method,
                        *arg_count,
                        *arg_index,
                        p,
                    )?;
                    let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                    (!ty.is_empty()).then_some(ty)
                };
                let ts = names::code_lang(&facts.path, facts.lang) == LangId::TypeScript;
                let mut declared = declared;
                if ts && let Some(p) = *param_index {
                    let is_coll = receiver.as_ref().is_some_and(|r| {
                        self.is_collection_receiver(
                            facts,
                            enclosing_sym,
                            enclosing_type,
                            byte_offset,
                            r,
                        )
                    });
                    // A repo generic whose name collides with a stdlib wrapper (e.g. `Box<T>`)
                    // keeps its own method's callback signature over element unwrapping.
                    let own_declared = declared.is_some()
                        && receiver.as_ref().is_some_and(|r| {
                            self.receiver_declared_type(
                                facts,
                                enclosing_sym,
                                enclosing_type,
                                byte_offset,
                                r,
                            )
                            .is_some_and(|raw| {
                                let base = normalize_type_name(&raw);
                                std::iter::once(facts).chain(self.files.values()).any(|f| {
                                    f.symbols.iter().any(|s| {
                                        s.owner_type.as_deref() == Some(base.as_str())
                                            && s.name == *method
                                    })
                                })
                            })
                        });
                    if (is_coll && !own_declared) || declared.is_none() {
                        let take = if crate::lang::COMPARATOR_METHODS.contains(&method.as_str()) {
                            2
                        } else {
                            1
                        };
                        if p < take
                            && crate::lang::ELEMENT_LAMBDA_METHODS.contains(&method.as_str())
                            && let Some(r) = receiver.as_ref()
                        {
                            return self.resolve_type_source(
                                file_path,
                                facts,
                                enclosing_sym,
                                enclosing_type,
                                byte_offset,
                                &TypeSource::ElementOf(r.clone()),
                                depth + 1,
                            );
                        }
                    } else if let Some(decl_t) = declared.as_deref()
                        && is_type_param(decl_t)
                        && let Some(r) = receiver.as_ref()
                        && let Some(raw) = self.receiver_declared_type(
                            facts,
                            enclosing_sym,
                            enclosing_type,
                            byte_offset,
                            r,
                        )
                        && let Some(sub) = self.type_arg_of(facts, &raw, decl_t)
                    {
                        declared = Some(sub);
                    }
                }
                let declared = declared.filter(|t| !ts || !is_type_param(t));
                let by_name = std::cell::Cell::new(false);
                let ts_lambda = || {
                    let p = (*param_index).filter(|_| ts)?;
                    let raw = self.ts_lambda_param_raw(
                        facts,
                        enclosing_sym,
                        byte_offset,
                        receiver.as_ref(),
                        method,
                        *arg_count,
                        *arg_index,
                        p,
                    )?;
                    let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None);
                    let ty = (!ty.is_empty()).then_some(ty)?;
                    by_name.set(true);
                    Some(ty)
                };
                let ty = match declared.or_else(moq).or_else(lambda).or_else(ts_lambda) {
                    Some(ty) => ty,
                    // No `Deconstruct` method: a positional record's own. Only for a type the
                    // source writes: a resolved name may stand for something else.
                    None => self.cs_record_position(facts, &written?, *arg_count, *arg_index)?,
                };
                if by_name.get() && receiver.is_none() && !ts_bound {
                    self.blind_hits += 1;
                }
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
        // JLS 8.9.3: an enum's implicit `values()` and `valueOf(String)` return the enum.
        if facts.lang == LangId::Java
            && matches!((method, arg_count), ("valueOf", 1) | ("values", 0))
            && let Some(r) = receiver
        {
            let dummy = CallSite {
                type_args: Vec::new(),
                ref_args: 0,
                callee_name: String::new(),
                receiver: None,
                args: Vec::new(),
                enclosing_symbol: enclosing_sym,
                enclosing_type: enclosing_type.map(str::to_string),
                line: 0,
                byte_offset,
            };
            if let Some((ty, _)) =
                self.resolve_receiver_type(file_path, facts, &dummy, r, depth + 1)
                && self.named_type_defs(&ty).iter().any(|(f, t)| {
                    f.lang == LangId::Java && t.name == ty && t.kind == TypeKind::Enum
                })
                && !self.named_members(method).any(|(f, s)| {
                    f.lang == LangId::Java
                        && s.name == method
                        && s.owner_type.as_deref() == Some(ty.as_str())
                })
            {
                return Some(ty);
            }
        }
        // C# `Get(1)`, `this.Get(1)`, `base.Get(1)` in a `Repo<Customer>`: the own or inherited
        // method, the base's type arguments filled in, not a same-named one of another class.
        if matches!(
            facts.lang,
            LangId::CSharp | LangId::VisualBasic | LangId::Java
        ) && let Some(own) = enclosing_type
            && match receiver {
                None | Some(ReceiverExpr::This) => true,
                Some(ReceiverExpr::Ident(b)) => {
                    matches!(b.to_ascii_lowercase().as_str(), "base" | "mybase" | "super")
                }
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
        let ret = self.resolve_declared_return_type(
            file_path,
            facts,
            enclosing_sym,
            enclosing_type,
            byte_offset,
            receiver,
            method,
            arg_count,
            None,
            depth,
        );
        if facts.lang == LangId::CSharp {
            self.cs_load_values(
                file_path,
                facts,
                enclosing_sym,
                enclosing_type,
                byte_offset,
                receiver,
                method,
                arg_count,
                depth,
            );
        }
        // C# §8.4.2, §12.6.3; Java JLS 15.12.2.6: a result type naming a type parameter, of the
        // receiver's type or of the method itself (inferred from the arguments). No name test for
        // C#: a class may be called `A`.
        if matches!(facts.lang, LangId::CSharp | LangId::Java)
            && let Some(raw) = self.call_raw(
                facts,
                enclosing_sym,
                enclosing_type,
                byte_offset,
                receiver,
                method,
                arg_count,
                None,
            )
            && cs_tuple_elems(&raw).is_none()
            && let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None)
            && !ty.is_empty()
            && (facts.lang != LangId::Java || !is_type_param(&ty))
        {
            return Some(ty);
        }
        // TS: an overloaded free function's first matching signature, or a free generic function
        // call's result with type parameters bound from written type arguments or inferred from
        // call arguments. No `is_type_param` filter: a class may be `A` or `B`.
        if receiver.is_none() && names::code_lang(&facts.path, facts.lang) == LangId::TypeScript {
            let bound = self.ts_free_fn_bound(file_path, facts, method);
            let overload =
                self.ts_overload_raw(facts, enclosing_sym, byte_offset, method, arg_count);
            // An undecided overload (`A | B`): the union receiver handling lists each part.
            if overload
                .as_deref()
                .is_some_and(|r| split_top_level(r, '|').len() > 1)
            {
                return None;
            }
            if let Some(raw) = overload
                && let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None)
                && !ty.is_empty()
            {
                if !bound {
                    self.blind_hits += 1;
                }
                return Some(ty);
            }
            if let Some(raw) =
                self.ts_call_raw(facts, enclosing_sym, byte_offset, method, arg_count)
                && let ty = self.pinned_type(facts, &TypeRef::from_raw(&raw), None)
                && !ty.is_empty()
            {
                if !bound {
                    self.blind_hits += 1;
                }
                return Some(ty);
            }
        }
        let Some(recv) = receiver else {
            if ret.is_some() {
                return ret;
            }
            if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                && let Some(raw) = self.receiver_declared_type(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    &ReceiverExpr::Ident(method.to_string()),
                )
            {
                let base = normalize_type_name(&raw);
                let fn_raw = facts
                    .fn_aliases
                    .iter()
                    .find(|(n, _)| n == &base)
                    .map_or(raw.as_str(), |(_, v)| v.as_str());
                if let Some(r) = ts_fn_result(fn_raw) {
                    let ty = self.pinned_type(facts, &TypeRef::from_raw(&r), None);
                    if !ty.is_empty() {
                        return Some(ty);
                    }
                } else if !base.is_empty()
                    && let Some(ty) = self.resolve_declared_return_type(
                        file_path,
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        Some(&ReceiverExpr::Cast(base.clone())),
                        &base,
                        arg_count,
                        None,
                        depth + 1,
                    )
                {
                    return Some(ty);
                }
            }
            // `const make = () => new Repo(); make().save()`: a local arrow's return.
            let factory = enclosing_sym
                .and_then(|i| facts.symbols.get(i))
                .and_then(|s| {
                    let name = format!("{method}()");
                    find_visible_local(&s.locals, &name, byte_offset, false)
                })
                .map(|b| (b.decl_byte, b.source.clone()));
            if let Some((decl, source)) = factory {
                return self
                    .resolve_type_source(
                        file_path,
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        decl,
                        &source,
                        depth + 1,
                    )
                    .map(|(t, _)| t);
            }
            return self.inferred_return(file_path, facts, None, method, depth);
        };
        match ret {
            // A method's own `T` (`T Get<T>(..)`) is not the receiver's type argument.
            Some(t) if is_type_param(&t) && self.method_type_param(facts, method, &t).is_none() => {
                Some(
                    self.receiver_declared_type(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        recv,
                    )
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
                    && self.is_collection_receiver(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        recv,
                    )) =>
            {
                let dummy = CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: method.to_string(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                // `var l = new List<Foo>(); l.ToList()`: the element comes from the declared type.
                self.receiver_declared_type(facts, enclosing_sym, enclosing_type, byte_offset, recv)
                    .map(|raw| match map_value(&raw).filter(|_| method == "get") {
                        // `handlers.get(key)` on a `Map<K, V>`: the value.
                        Some(v) => TypeRef::from_raw(&format!("List<{v}>")),
                        None => TypeRef::from_raw(&raw),
                    })
                    .filter(|tr| tr.unwrapped.is_some())
                    .map(|tr| self.pinned_type(facts, &tr, None))
                    .or_else(|| {
                        self.resolve_receiver_type(file_path, facts, &dummy, recv, depth + 1)
                            .map(|(t, _)| t)
                    })
            }
            None => {
                let dummy = CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: method.to_string(),
                    receiver: None,
                    args: Vec::new(),
                    enclosing_symbol: enclosing_sym,
                    enclosing_type: enclosing_type.map(str::to_string),
                    line: 0,
                    byte_offset,
                };
                let owner = self
                    .resolve_receiver_type(file_path, facts, &dummy, recv, depth + 1)
                    .map(|(t, _)| normalize_type_name(&t))?;
                self.inferred_return(file_path, facts, Some(&owner), method, depth)
            }
        }
    }

    /// The return type of an unannotated TS/JS function (`function useCart() { return
    /// useContext(Cart); }`): its returned expression, resolved where it is returned. The calling
    /// file is searched first, then the loaded ones.
    pub(super) fn inferred_return(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        owner: Option<&str>,
        method: &str,
        depth: u8,
    ) -> Option<String> {
        if self.too_deep(depth) {
            return None;
        }
        let script = |f: &FileFacts| names::code_lang(&f.path, f.lang).is_ts_js();
        if !script(facts) {
            return None;
        }
        let key = (
            file_path.to_path_buf(),
            owner.map(str::to_string),
            method.to_string(),
        );
        if let Some(hit) = self.inferred_returns.get(&key) {
            return hit.clone();
        }
        // Set first: a function returning its own call stays unknown.
        self.inferred_returns.insert(key.clone(), None);
        let cutoffs = self.depth_cutoffs;
        let found = self.inferred_return_uncached(file_path, facts, owner, method, depth);
        if self.depth_cutoffs == cutoffs {
            self.inferred_returns.insert(key, found.clone());
        } else {
            // Cut off by depth here: a shallower call may still resolve it.
            self.inferred_returns.remove(&key);
        }
        found
    }

    pub(super) fn inferred_return_uncached(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        owner: Option<&str>,
        method: &str,
        depth: u8,
    ) -> Option<String> {
        let script = |f: &FileFacts| names::code_lang(&f.path, f.lang).is_ts_js();
        let find = |f: &FileFacts| {
            f.symbols.iter().enumerate().find_map(|(idx, s)| {
                (s.name == method && s.return_type.is_none() && s.owner_type.as_deref() == owner)
                    .then(|| s.locals.iter().find(|l| l.name == RETURN_LOCAL))?
                    .map(|l| (idx, s.owner_type.clone(), l.decl_byte, l.source.clone()))
            })
        };
        let (path, other, (idx, ty, decl, source)) = match find(facts) {
            Some(hit) => (file_path.to_path_buf(), facts.clone(), hit),
            None => {
                let mut paths: Vec<&PathBuf> = self.files.keys().collect();
                paths.sort();
                let (p, hit) = paths.into_iter().find_map(|p| {
                    let f = self.files.get(p).filter(|f| script(f))?;
                    Some((p.clone(), find(f)?))
                })?;
                let f = self.files.get(&p)?.clone();
                (p, f, hit)
            }
        };
        self.resolve_type_source(
            &path,
            &other,
            Some(idx),
            ty.as_deref(),
            decl,
            &source,
            depth + 1,
        )
        .map(|(t, _)| t)
    }

    /// Whether `recv` is known to be a collection, stream, Optional or task (`List<Storage>`,
    /// `Storage[]`, or a chain of element-keeping calls on one), so an element-keeping method
    /// without a definition may pass its element type on. A repo type whose method is merely
    /// not loaded must not.
    pub(super) fn is_collection_receiver(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        recv: &ReceiverExpr,
    ) -> bool {
        let is_collection = |raw: &str| {
            let tr = TypeRef::from_raw(raw);
            tr.unwrapped.is_some() || raw.trim_end().ends_with("[]") || map_value(raw).is_some()
        };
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
                    // `repo.findById(1).get()` on a library repository: not declared in the repo.
                    || (facts.lang == LangId::Java
                        && LIBRARY_GENERICS
                        .iter()
                        .flat_map(|(_, _, ms)| ms.iter())
                        .any(|(m, ret)| m == method && is_collection(ret)))
            }
            // `xs.Select(x => x.Child)`, read as `xs.Child` (`project_element`): still a
            // collection, of children.
            ReceiverExpr::Field(inner, _)
                if self.is_collection_receiver(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    inner,
                ) =>
            {
                true
            }
            _ => self
                .receiver_declared_type(facts, enclosing_sym, enclosing_type, byte_offset, recv)
                .is_some_and(|raw| is_collection(&raw)),
        }
    }

    /// Declared, unnormalized type of a variable or field receiver (`Repo<Storage>`), for its
    /// generic arguments.
    pub(super) fn receiver_declared_type(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        recv: &ReceiverExpr,
    ) -> Option<String> {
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
                let mut raw = if first == "this" {
                    enclosing_type?.to_string()
                } else {
                    self.receiver_declared_type(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        &ReceiverExpr::Ident(first.clone()),
                    )?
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
                    .receiver_declared_type(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        inner,
                    )
                    .and_then(|raw| element_raw(&raw));
            }
            // `new List<Invoice> { inv }`: the type as written.
            ReceiverExpr::Constructed(t) if !t.starts_with('<') => return Some(t.clone()),
            // Java JLS 15.12.2.1: written type arguments `<C2>`, passed to `call_raw`.
            ReceiverExpr::Lookup {
                receiver,
                method,
                arg_count,
                class,
            } if facts.lang == LangId::Java
                && let Some(w) = class.strip_prefix('<').and_then(|c| c.strip_suffix('>')) =>
            {
                return self.call_raw(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    receiver.as_deref(),
                    method,
                    *arg_count,
                    Some(w),
                );
            }
            // `client.fetch(Foo.class, n)` of `<T> Optional<T> fetch(Class<T>, String)`.
            ReceiverExpr::Lookup { method, class, .. }
                if facts.lang == LangId::Java && !class.starts_with('<') =>
            {
                return std::iter::once(facts)
                    .chain(self.files.values())
                    .flat_map(|f| &f.symbols)
                    .filter(|s| s.name == *method)
                    .find_map(|s| {
                        let t = class_param(s)?;
                        Some(apply_subst(
                            &s.return_type.as_ref()?.raw,
                            &[(t, class.clone())],
                        ))
                    });
            }
            // TS: an undecided overload call's candidate results, `A | B`.
            ReceiverExpr::CallChain {
                receiver: None,
                method,
                arg_count,
            } if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                && let Some(raw) = self
                    .ts_overload_raw(facts, enclosing_sym, byte_offset, method, *arg_count)
                    .filter(|r| split_top_level(r, '|').len() > 1) =>
            {
                return Some(raw);
            }
            // Java JLS 15.12.2.6: a call's result, its type parameters filled in.
            ReceiverExpr::CallChain {
                receiver,
                method,
                arg_count,
            } if facts.lang == LangId::Java
                && let Some(raw) = self.call_raw(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    receiver.as_deref(),
                    method,
                    *arg_count,
                    None,
                ) =>
            {
                return Some(raw);
            }
            // C# `duo.Swap()`, `Inf.Id(a)`, `Build<Maker>()`: a call's result, its type
            // parameters filled in.
            ReceiverExpr::CallChain {
                receiver,
                method,
                arg_count,
            } if facts.lang == LangId::CSharp => {
                return self.call_raw(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    receiver.as_deref(),
                    method,
                    *arg_count,
                    None,
                );
            }
            ReceiverExpr::Lookup {
                receiver,
                method,
                arg_count,
                class,
            } if facts.lang == LangId::CSharp => {
                return self.call_raw(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    receiver.as_deref(),
                    method,
                    *arg_count,
                    Some(class),
                );
            }
            // C# `duo.Swap().First`: a member of such a result.
            ReceiverExpr::Field(base, field) if facts.lang == LangId::CSharp => {
                return self
                    .receiver_declared_type(facts, enclosing_sym, enclosing_type, byte_offset, base)
                    .and_then(|raw| self.member_raw(facts, &raw, field));
            }
            // TS `tup[0]` or destructured element from a tuple / iterated `Map` entry.
            ReceiverExpr::Field(base, i)
                if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                    && !i.is_empty()
                    && i.bytes().all(|b| b.is_ascii_digit()) =>
            {
                let idx = i.parse::<usize>().ok()?;
                let raw = match base.as_ref() {
                    ReceiverExpr::Element(inner) => self
                        .receiver_declared_type(
                            facts,
                            enclosing_sym,
                            enclosing_type,
                            byte_offset,
                            inner,
                        )
                        .and_then(|r| ts_iterated_raw(&r))?,
                    _ => self.receiver_declared_type(
                        facts,
                        enclosing_sym,
                        enclosing_type,
                        byte_offset,
                        base,
                    )?,
                };
                let raw = self.ts_expand_alias(facts, &raw).unwrap_or(raw);
                return ts_tuple_element(&raw, idx);
            }
            _ => return None,
        };
        let sym = enclosing_sym.and_then(|i| facts.symbols.get(i));
        let declared = |this: &Self, b: &LocalBinding| match &b.source {
            TypeSource::Explicit(tr) | TypeSource::Promoted(tr) => Some(tr.raw.clone()),
            TypeSource::Constructed(t) => Some(t.clone()),
            // `var u = n[0]`; the declaration offset keeps the lookup finite.
            TypeSource::Receiver(r) => {
                this.receiver_declared_type(facts, enclosing_sym, enclosing_type, b.decl_byte, r)
            }
            // `var sw = duo.Swap()`, `var w = Inf.Id(x)`: a generic call's result.
            TypeSource::CallReturn {
                receiver,
                method,
                arg_count,
            } if facts.lang == LangId::CSharp
                && let Some(raw) = this.call_raw(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    b.decl_byte,
                    receiver.as_ref(),
                    method,
                    *arg_count,
                    None,
                ) =>
            {
                Some(raw)
            }
            // C# `Inf.Map(a, x => x.Make())`: a lambda's parameter, as the callee's delegate
            // parameter declares it (§12.6.3.7).
            TypeSource::CallbackParam {
                receiver,
                method,
                arg_count,
                arg_index,
                param_index: Some(p),
            } if facts.lang == LangId::CSharp => this.lambda_param_raw(
                facts,
                enclosing_sym,
                enclosing_type,
                b.decl_byte,
                receiver.as_ref(),
                method,
                *arg_count,
                *arg_index,
                *p,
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
                        && (s.owner_type.as_deref() == enclosing_type || free)
                })
                .and_then(|s| s.return_type.as_ref())
                .map(|tr| tr.raw.clone()),
            // `var s = provider.Sut`: the member's type, the receiver's type arguments filled in.
            TypeSource::FieldAccess { receiver, field } => this
                .receiver_declared_type(facts, enclosing_sym, enclosing_type, b.decl_byte, receiver)
                .and_then(|raw| this.member_raw(facts, &raw, field)),
            _ => None,
        };
        if let Some((b, branches)) =
            sym.and_then(|s| local_with_branches(&s.locals, name, byte_offset, ci))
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
            && let Some(raw) = field_raw(enclosing_type.unwrap_or_default(), name)
                .or_else(|| self.member_raw(facts, enclosing_type?, name))
        {
            return Some(raw);
        }
        let mut outer = enclosing_sym.and_then(|i| enclosing_function(facts, i));
        while let Some(o) = outer {
            let sym = &facts.symbols[o];
            if find_visible_local(&sym.locals, name, byte_offset, ci).is_some() {
                return self.receiver_declared_type(
                    facts,
                    Some(o),
                    sym.owner_type.as_deref(),
                    byte_offset,
                    recv,
                );
            }
            if let Some(p) = sym.params.iter().find(|p| eq_name(&p.name, name, ci)) {
                return p.type_ref.as_ref().map(|tr| tr.raw.clone());
            }
            outer = enclosing_function(facts, o);
        }
        if !facts.lang.fields_need_receiver()
            && let Some(raw) = lexical_outers(facts, enclosing_type.unwrap_or_default())
                .iter()
                .find_map(|o| field_raw(o, name))
        {
            return Some(raw);
        }
        if let Some(b) = facts.top_local(name, byte_offset, ci) {
            return declared(self, b);
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn resolve_declared_return_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        // `Some((arg, param))`: the type of a callback's parameter (`param` `None`: of the `out`
        // argument itself) instead of the return type.
        callback: Option<(usize, Option<usize>)>,
        depth: u8,
    ) -> Option<String> {
        if self.too_deep(depth) {
            return None;
        }
        let mut module = None;
        // The twin a pinned receiver type means: only its declarations answer.
        let mut owner_pin: Option<String> = None;
        let target_owner = if let Some(recv) = receiver {
            let dummy = CallSite {
                type_args: Vec::new(),
                ref_args: 0,
                callee_name: method.to_string(),
                receiver: None,
                args: Vec::new(),
                enclosing_symbol: enclosing_sym,
                enclosing_type: enclosing_type.map(str::to_string),
                line: 0,
                byte_offset,
            };
            let resolved = self
                .resolve_receiver_type(file_path, facts, &dummy, recv, depth + 1)
                .map(|(ty, _)| ty);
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
                // In TS only namespace imports (`original_name == "*"`) name a module; named value
                // imports (e.g. an imported `const` object literal) keep `target_owner`.
                (Some(t), _) if lowercase(t) => facts
                    .imports
                    .iter()
                    .find(|i| {
                        (names::code_lang(&facts.path, facts.lang) != LangId::TypeScript
                            || i.original_name == "*")
                            && (i.local_name == *t
                                || matches!(recv, ReceiverExpr::Ident(n) if i.local_name == *n))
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
        // Nor is a C# operator's: `a + b` of an unknown `a` is not any loaded `op_Addition`'s.
        if facts.lang == LangId::CSharp
            && receiver.is_some()
            && target_owner.is_none()
            && module.is_none()
            && crate::lang::csharp::is_operator_name(method)
        {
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
        // A field holding a callable: TS `get!: HandlerInterface<E>`, whose call signatures are
        // the interface's own-named members.
        if found.is_none()
            && let Some(owner) = target_owner.as_deref()
        {
            if names::code_lang(&facts.path, facts.lang) == LangId::TypeScript
                && let Some(raw) = self.member_raw(facts, owner, method)
                && let Some(r) = ts_fn_result(&raw)
            {
                let res = self.pinned_type(facts, &TypeRef::from_raw(&r), None);
                found = (!res.is_empty()).then_some(res);
            }
            if found.is_none()
                && let Some(ty) = self.resolve_field_type(owner, method, file_path)
                && let ty = normalize_type_name(&ty)
                && ty != method
            {
                found = self.resolve_declared_return_type(
                    file_path,
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    Some(&ReceiverExpr::Cast(ty.clone())),
                    &ty,
                    arg_count,
                    callback,
                    depth + 1,
                );
            }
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
        let ts = names::code_lang(&facts.path, facts.lang) == LangId::TypeScript;
        if !ts && args.is_empty() {
            return Vec::new();
        }
        let name = normalize_type_name(raw);
        if !ts {
            return std::iter::once(facts)
                .chain(self.files.values())
                .flat_map(|f| &f.generics.params)
                .find(|(t, ps)| *t == name && ps.len() == args.len())
                .map(|(_, ps)| {
                    ps.iter()
                        .cloned()
                        .zip(args.iter().map(|a| a.to_string()))
                        .collect()
                })
                .unwrap_or_default();
        }
        let all_files = || std::iter::once(facts).chain(self.files.values());
        let Some((_, ps)) = all_files()
            .flat_map(|f| &f.generics.params)
            .find(|(t, ps)| *t == name && args.len() <= ps.len())
        else {
            return Vec::new();
        };
        let mut out = Vec::with_capacity(ps.len());
        for (i, p) in ps.iter().enumerate() {
            if let Some(a) = args.get(i) {
                out.push((p.clone(), (*a).to_string()));
            } else if let Some((_, _, def)) = all_files()
                .flat_map(|f| &f.generics.ts_defaults)
                .find(|(t, tp, _)| *t == name && tp == p)
            {
                out.push((p.clone(), def.clone()));
            } else {
                return Vec::new();
            }
        }
        out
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
        // C# §8.3.11: an element of a tuple, by its name or as `ItemN`; a tuple has no other
        // member read here, and `var` is an element whose type is not written.
        if facts.lang == LangId::CSharp
            && let Some(elems) = cs_tuple_elems(owner_raw)
        {
            let nth = member
                .strip_prefix("Item")
                .and_then(|n| n.parse::<usize>().ok());
            return elems
                .iter()
                .enumerate()
                .find(|(i, (_, name))| *name == Some(member) || nth == Some(i + 1))
                .map(|(_, (ty, _))| ty.to_string())
                .filter(|ty| args.is_none() && ty != "var");
        }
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
                let qualified = (facts.lang == LangId::CSharp)
                    .then(|| self.cs_qualified_nested(&name, tr))
                    .flatten();
                return Some(apply_subst(qualified.as_deref().unwrap_or(tr), &subst));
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

    /// Whether the prefix is declared `T?` and `ty` is a loaded C# struct (`Nullable<T>`).
    fn cs_nullable_struct(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        prefix: &[String],
        ty: &str,
    ) -> bool {
        let recv = match prefix {
            [one] => ReceiverExpr::Ident(one.clone()),
            _ => ReceiverExpr::FieldChain(prefix.to_vec()),
        };
        self.receiver_declared_type(
            facts,
            call.enclosing_symbol,
            call.enclosing_type.as_deref(),
            call.byte_offset,
            &recv,
        )
        .is_some_and(|raw| raw.trim().ends_with('?'))
            && std::iter::once(facts)
                .flat_map(|f| &f.types)
                .chain(
                    (self.named_type_defs(ty).into_iter())
                        .filter(|(f, _)| f.lang == LangId::CSharp)
                        .map(|(_, t)| t),
                )
                .any(|t| t.name == ty && t.kind == TypeKind::Struct)
    }

    /// C# §8.3.11: the type of a member chain that reads an element of a tuple (`tp.Front`,
    /// `Pair().Item2.Inner`), from the types as written. `None`: no link of the chain is a tuple.
    fn cs_tuple_chain(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
    ) -> Option<(String, String)> {
        if facts.lang != LangId::CSharp {
            return None;
        }
        let declared = |r: &ReceiverExpr| {
            self.receiver_declared_type(
                facts,
                call.enclosing_symbol,
                call.enclosing_type.as_deref(),
                call.byte_offset,
                r,
            )
        };
        // The values whose members the chain reads: every proper prefix of it.
        let (prefixes, last): (Vec<ReceiverExpr>, &String) = match recv {
            ReceiverExpr::FieldChain(parts) if parts.len() >= 2 => (
                (1..parts.len())
                    .map(|k| match k {
                        1 => ReceiverExpr::Ident(parts[0].clone()),
                        _ => ReceiverExpr::FieldChain(parts[..k].to_vec()),
                    })
                    .collect(),
                parts.last()?,
            ),
            ReceiverExpr::Field(base, name) => (
                std::iter::successors(Some(base.as_ref()), |b| match b {
                    ReceiverExpr::Field(inner, _) => Some(inner.as_ref()),
                    _ => None,
                })
                .cloned()
                .collect(),
                name,
            ),
            _ => return None,
        };
        prefixes
            .iter()
            .any(|p| declared(p).is_some_and(|raw| cs_tuple_elems(&raw).is_some()))
            .then_some(())?;
        let ty = self.pinned_type(facts, &TypeRef::from_raw(&declared(recv)?), None);
        (!ty.is_empty() && !is_type_param(&ty)).then(|| (ty, format!("field .{last}")))
    }

    /// C# §12.7: the type of parameter `index` of the `Deconstruct` a positional record declares
    /// without writing it, for a value of the written type `raw` taken apart into `count`
    /// variables. `None`: the type has no `count` positional parameters, same-named types
    /// disagree, or the parameter is typed by a type parameter.
    // shortcut: a positional parameter is a leading field of the type, all of them carrying the
    // parameter list's span (csharp.rs 147-155), so a class with a primary constructor answers
    // as a record does (it has no such method, but then the code compiles only through an
    // extension `Deconstruct`, which is asked first); a base record's shorter `Deconstruct`
    // (`var (a, b) = emp` with `record Emp(x, y, z) : Person(..)`) is not followed.
    fn cs_record_position(
        &self,
        facts: &FileFacts,
        raw: &str,
        count: usize,
        index: usize,
    ) -> Option<String> {
        let name = normalize_type_name(raw);
        let found: Vec<&str> = std::iter::once(facts)
            .flat_map(|f| &f.types)
            .chain(
                (self.named_type_defs(&name).into_iter())
                    .filter(|(f, _)| f.lang == LangId::CSharp)
                    .map(|(_, t)| t),
            )
            .filter(|t| t.name == name)
            .filter_map(|t| {
                let span = t.fields.first()?.span;
                let positional: Vec<&crate::ir::FieldDef> =
                    t.fields.iter().take_while(|f| f.span == span).collect();
                (positional.len() == count)
                    .then(|| positional.get(index)?.type_ref.as_ref())
                    .flatten()
                    .map(|tr| tr.raw.as_str())
            })
            .collect();
        let first = found.first()?;
        if found.iter().any(|r| r != first) {
            return None;
        }
        let ty = self.pinned_type(facts, &TypeRef::from_raw(first), None);
        (!ty.is_empty() && !is_type_param(&ty)).then_some(ty)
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
            .resolve_type_source(&path, &facts, None, Some(owner_type), at, &source, 1)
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

    /// TS type alias, `typeof v`, and indexed access lookup (Handbook "Everyday Types > Type
    /// Aliases", "Typeof Type Operator", "Indexed Access Types").
    // shortcut: aliases in files not loaded yet and generic aliases (`type Box<T> = Foo<T>`,
    // arguments not substituted) are not followed; upgrade by loading `files_for_type`.
    pub(super) fn ts_expand_alias(&self, facts: &FileFacts, raw: &str) -> Option<String> {
        self.ts_expand_alias_at(facts, raw, 0)
    }

    fn ts_expand_alias_at(&self, facts: &FileFacts, raw: &str, depth: u8) -> Option<String> {
        let orig = raw.trim();
        let mut cur = orig.to_string();
        let mut changed = false;
        let mut d = depth;
        while d < 8 {
            d += 1;
            let t = cur.trim();
            if let Some(inner) = strip_outer_parens(t) {
                cur = inner.to_string();
                changed = true;
                continue;
            }
            if !t.is_empty() && t.chars().all(is_ident_dollar) && normalize_type_name(t) == t {
                let alias = facts
                    .fn_aliases
                    .iter()
                    .chain(
                        (self.fn_alias_files.get(t).into_iter().flatten())
                            .filter_map(|p| self.files.get(p).map(|f| (p, f)))
                            .filter(|(p, f)| names::code_lang(p, f.lang) == LangId::TypeScript)
                            .flat_map(|(_, f)| f.fn_aliases.iter()),
                    )
                    .find(|(n, _)| n == t)
                    .map(|(_, v)| v.clone());
                if let Some(v) = alias {
                    if v.trim() == t {
                        break;
                    }
                    cur = v;
                    changed = true;
                    continue;
                }
                break;
            }
            if let Some(v) = t.strip_prefix("typeof ").map(str::trim)
                && !v.is_empty()
                && v.chars().all(is_ident_dollar)
            {
                let next = facts
                    .top_locals
                    .iter()
                    .filter(|b| b.name == v)
                    .max_by_key(|b| b.decl_byte)
                    .and_then(|b| match &b.source {
                        TypeSource::Constructed(c) => Some(c.clone()),
                        TypeSource::Explicit(tr) => Some(tr.raw.clone()),
                        _ => None,
                    });
                match next {
                    Some(val) => {
                        cur = val;
                        changed = true;
                        continue;
                    }
                    None => break,
                }
            }
            if let Some(base) = t.strip_suffix("[number]").map(str::trim) {
                let expanded = self
                    .ts_expand_alias_at(facts, base, d)
                    .unwrap_or_else(|| base.to_string());
                let eb = expanded.trim();
                let elem = eb.strip_suffix("[]").or_else(|| {
                    eb.strip_prefix("ReadonlyArray<")
                        .or_else(|| eb.strip_prefix("Array<"))
                        .and_then(|s| s.strip_suffix('>'))
                });
                match elem {
                    Some(e) if !e.trim().is_empty() => {
                        cur = e.trim().to_string();
                        changed = true;
                        continue;
                    }
                    _ => break,
                }
            }
            if let Some((base, raw_key)) = t.strip_suffix(']').and_then(|s| s.rsplit_once('['))
                && let Some(key) = raw_key
                    .trim()
                    .strip_prefix('"')
                    .and_then(|k| k.strip_suffix('"'))
                    .or_else(|| {
                        raw_key
                            .trim()
                            .strip_prefix('\'')
                            .and_then(|k| k.strip_suffix('\''))
                    })
                && !key.is_empty()
                && !key.contains(['"', '\''])
            {
                let expanded = self
                    .ts_expand_alias_at(facts, base.trim(), d)
                    .unwrap_or_else(|| base.trim().to_string());
                let owner = normalize_type_name(&expanded);
                let field_ty = facts
                    .types
                    .iter()
                    .chain(
                        self.files
                            .iter()
                            .filter(|(p, f)| names::code_lang(p, f.lang) == LangId::TypeScript)
                            .flat_map(|(_, f)| f.types.iter()),
                    )
                    .filter(|td| td.name == owner)
                    .find_map(|td| {
                        td.fields
                            .iter()
                            .find(|f| f.name == key)
                            .and_then(|f| f.type_ref.as_ref())
                    })
                    .map(|tr| tr.raw.clone());
                match field_ty {
                    Some(ft) => {
                        cur = ft;
                        changed = true;
                        continue;
                    }
                    None => break,
                }
            }
            break;
        }
        (changed && cur.trim() != orig).then(|| cur.trim().to_string())
    }
}

/// Result type of a TS function/constructor type expression: `(..) => R`, `<T>(..) => R`,
/// `new (..) => R`, optionally wrapped in parentheses.
fn ts_fn_result(raw: &str) -> Option<String> {
    let mut s = raw.trim();
    while let Some(inner) = strip_outer_parens(s) {
        s = inner.trim();
    }
    if let Some(rest) = s
        .strip_prefix("new")
        .filter(|r| r.starts_with(|c: char| c.is_whitespace() || c == '(' || c == '<'))
    {
        s = rest.trim_start();
    }
    let bytes = s.as_bytes();
    let mut i = 0;
    let skip_balanced = |i: &mut usize, open: u8, close: u8| -> bool {
        if bytes.get(*i) != Some(&open) {
            return false;
        }
        let mut depth: usize = 0;
        let mut angle: usize = 0;
        let mut bracket: usize = 0;
        let mut brace: usize = 0;
        while *i < bytes.len() {
            let b = bytes[*i];
            match b {
                b'(' => depth += 1,
                b')' => depth = depth.saturating_sub(1),
                b'<' => angle += 1,
                b'>' if *i == 0 || bytes[*i - 1] != b'=' => angle = angle.saturating_sub(1),
                b'[' => bracket += 1,
                b']' => bracket = bracket.saturating_sub(1),
                b'{' => brace += 1,
                b'}' => brace = brace.saturating_sub(1),
                _ => {}
            }
            *i += 1;
            if b == close && depth == 0 && angle == 0 && bracket == 0 && brace == 0 {
                return true;
            }
        }
        false
    };
    if bytes.get(i) == Some(&b'<') {
        if !skip_balanced(&mut i, b'<', b'>') {
            return None;
        }
        while bytes.get(i).is_some_and(u8::is_ascii_whitespace) {
            i += 1;
        }
    }
    if !skip_balanced(&mut i, b'(', b')') {
        return None;
    }
    while bytes.get(i).is_some_and(u8::is_ascii_whitespace) {
        i += 1;
    }
    let ret = s.get(i..)?.strip_prefix("=>")?.trim();
    (!ret.is_empty()).then(|| ret.to_string())
}

fn strip_outer_parens(s: &str) -> Option<&str> {
    let inner = s.strip_prefix('(')?.strip_suffix(')')?;
    let mut depth = 1i32;
    for (i, ch) in s.char_indices().skip(1) {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return (i == s.len() - 1).then_some(inner.trim());
                }
            }
            _ => {}
        }
    }
    None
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

/// Java: a bare `helper()` inside a nested or inner class (`@Nested class XTest`) that does not
/// declare `helper` calls the one the enclosing class declares.
// shortcut: a supertype of the inner class that also declares it would win in Java, and an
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
        type_args: Vec::new(),
        ref_args: 0,
        callee_name: call.callee_name.clone(),
        receiver: None,
        args: Vec::new(),
        enclosing_symbol: call.enclosing_symbol,
        enclosing_type: call.enclosing_type.clone(),
        line: 0,
        byte_offset: call.byte_offset,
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

/// One indexing step: a dictionary's value, a collection's first type argument or an array's
/// element (`Dictionary<K, List<V>>` -> `List<V>`, `List<List<V>>` -> `List<V>`, `V[]` -> `V`).
pub(super) fn element_raw(raw: &str) -> Option<String> {
    if let Some((_, v)) = dictionary_args(raw) {
        return Some(v.to_string());
    }
    let raw = raw.trim();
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

/// Value type of a TypeScript `Record<K, V>` or single-index-signature object type literal
/// (`{ [key: string]: V }`, optionally `readonly`).
pub(super) fn ts_index_value(raw: &str) -> Option<String> {
    let s = raw.trim();
    if normalize_type_name(s) == "Record" {
        let inner = s.get(s.find('<')? + 1..s.rfind('>')?)?;
        let args = split_top_level(inner, ',');
        if args.len() == 2 {
            let v = args[1].trim();
            return (!v.is_empty()).then(|| v.to_string());
        }
        return None;
    }
    let body = s.strip_prefix('{')?.strip_suffix('}')?.trim();
    let body = body
        .strip_suffix(';')
        .or_else(|| body.strip_suffix(','))
        .unwrap_or(body)
        .trim();
    let body = body.strip_prefix("readonly ").map_or(body, str::trim_start);
    let rest = body.strip_prefix('[')?;
    let (head, val) = rest.split_once(']')?;
    if !head.contains(':') {
        return None;
    }
    let val = val.trim_start().strip_prefix(':')?.trim();
    if val.is_empty()
        || split_top_level(val, ';').len() != 1
        || split_top_level(val, ',').len() != 1
    {
        return None;
    }
    Some(val.to_string())
}

/// Element type yielded by iterating a TypeScript iterable or generator annotation.
pub(super) fn ts_iter_elem(raw: &str) -> Option<String> {
    let s = raw.trim();
    if let Some(elem) = s.strip_suffix("[]") {
        let elem = elem.trim();
        let elem = elem.strip_prefix("readonly ").map_or(elem, str::trim_start);
        return (!elem.is_empty()).then(|| elem.to_string());
    }
    let base = normalize_type_name(s);
    if !matches!(
        base.as_str(),
        "Generator"
            | "AsyncGenerator"
            | "Iterator"
            | "AsyncIterator"
            | "IterableIterator"
            | "AsyncIterableIterator"
            | "Iterable"
            | "AsyncIterable"
            | "Set"
            | "ReadonlySet"
            | "Array"
            | "ReadonlyArray"
    ) {
        return None;
    }
    let inner = s.get(s.find('<')? + 1..s.rfind('>')?)?;
    split_top_level(inner, ',')
        .first()
        .map(|a| a.trim().to_string())
        .filter(|a| !a.is_empty())
}

/// Type yielded by iterating `raw` with `for ... of`: a `Map<K, V>` yields `[K, V]` entries;
/// arrays and other collections yield their element type (ECMA-262 §14.7.5).
pub(super) fn ts_iterated_raw(raw: &str) -> Option<String> {
    if map_value(raw).is_some() {
        let trimmed = raw.trim().trim_end_matches('?');
        let (_, args) = trimmed.split_once('<')?;
        let inner = args.strip_suffix('>')?;
        if let [k, v] = split_top_level(inner, ',').as_slice() {
            return Some(format!("[{}, {}]", k.trim(), v.trim()));
        }
    }
    element_raw(raw)
}

/// Element type at position `i` of a TypeScript tuple (Handbook "Object Types > Tuple Types").
pub(super) fn ts_tuple_element(raw: &str, i: usize) -> Option<String> {
    let s = raw.trim();
    let s = s.strip_prefix("readonly ").map_or(s, str::trim_start);
    let inner = s.strip_prefix('[')?.strip_suffix(']')?;
    let part = split_top_level(inner, ',').into_iter().nth(i)?;
    let part = part.trim();
    if part.is_empty() || part.starts_with("...") {
        return None;
    }
    // Strip optional label `first: A` or `first?: A`.
    let ty = match part.split_once(':') {
        Some((label, ty))
            if {
                let l = label.trim().strip_suffix('?').unwrap_or(label.trim());
                !l.is_empty()
                    && l.bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$')
            } =>
        {
            ty.trim()
        }
        _ => part,
    };
    Some(ty.to_string())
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
    if names::code_lang(&facts.path, facts.lang) != LangId::TypeScript {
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
        let ts_cb =
            callback.is_some() && names::code_lang(&facts.path, facts.lang) == LangId::TypeScript;
        if resolved.is_empty()
            || resolved == "void"
            || (((callback.is_some() && !ts_cb) || this_t) && is_type_param(&resolved))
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
