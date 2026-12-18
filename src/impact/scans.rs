//! Text scans for uses no lookup reports: implementors, overriders, literals and other mentions
//! of a changed member.

use super::*;

/// The owner of `sym` when `sym` is a method without a body that its owner's implementors must
/// define: one in a Java/C#/TypeScript/Kotlin/Go interface, a Rust trait, or one marked `abstract`.
pub(super) fn abstract_owner(
    sym: &SymbolDef,
    facts: &crate::ir::FileFacts,
    src: &str,
) -> Option<String> {
    let owner = sym.owner_type.as_deref()?;
    let lang = facts.lang;
    if sym.kind != SymbolKind::Method
        || !matches!(
            lang,
            LangId::Java
                | LangId::CSharp
                | LangId::TypeScript
                | LangId::Rust
                | LangId::Kotlin
                | LangId::Cpp
                | LangId::C
                | LangId::Go
        )
        // `perim?(): number` is optional.
        || sym.signature.contains(&format!("{}?", sym.name))
    {
        return None;
    }
    let text = src.get(sym.span.start_byte..sym.span.end_byte)?;
    let has_body = body_opener(text, false, false, true)
        .and_then(|i| text.get(i..))
        .is_some_and(|t| !t.starts_with(';'));
    let interface = facts.types.iter().any(|t| {
        t.name == owner
            && matches!(t.kind, TypeKind::Interface | TypeKind::Trait)
            && t.span.start_line <= sym.span.start_line
            && sym.span.end_line <= t.span.end_line
    });
    // C++'s pure virtual: `virtual size_t size() const = 0;`.
    let pure = text
        .trim_end()
        .trim_end_matches(';')
        .trim_end()
        .ends_with("= 0");
    let is_abstract = sym.signature.split_whitespace().any(|w| w == "abstract");
    (pure || !has_body && (interface || is_abstract)).then(|| owner.to_string())
}

/// The types implementing `owner` (defined in `rel`) that define no `method`, or with `stale` (its
/// changed signature) still define it in its old form. Direct implementors only, and none when a
/// lookup was capped: a subclass of an abstract implementor, an anonymous class or a lambda is not
/// followed.
pub(super) fn implementors_missing(
    root: &Path,
    rel: &str,
    owner: &str,
    method: &str,
    judged: &Judged,
) -> (Vec<ImplementorRef>, Vec<CallResult>) {
    let (Ok(types), Ok(defs)) = (
        run_lookup(&format!("{rel} {owner}"), root),
        run_lookup(&format!("{rel} {owner}.{method}"), root),
    ) else {
        return Default::default();
    };
    if defs.total_defs > defs.defs.len() {
        return Default::default();
    }
    if path_lang(rel) == Some(LangId::Go) {
        return go_implementors(root, owner, method, judged, &types);
    }
    let langs: Vec<LangId> = path_lang(rel).into_iter().collect();
    let mut out: Vec<ImplementorRef> = Vec::new();
    for c in types.calls.iter().chain(&types.test_calls) {
        let declared_abstract = c
            .snippet
            .split(|ch: char| !ch.is_alphanumeric())
            .any(|w| matches!(w, "abstract" | "interface" | "trait"));
        if c.reason != "implements"
            || declared_abstract
            || !caller_lang_compatible(&c.path, &langs)
            || out
                .iter()
                .any(|i| i.name == c.enclosing && i.path == c.path)
        {
            continue;
        }
        let decls: Vec<String> = (defs.defs.iter())
            .filter(|d| d.owner_type.as_deref() == Some(&c.enclosing))
            .map(|d| d.signature.clone())
            .collect();
        if verdict::breaks(judged, &Use::Implementor { decls: &decls }) {
            out.push(ImplementorRef {
                path: c.path.clone(),
                line: c.line,
                name: c.enclosing.clone(),
            });
        }
    }
    (out, Vec::new())
}

/// Go types satisfy an interface by their methods alone: the types declaring every method
/// `owner` had (by name) that now lack `method` or define it in its old form. Each breaks where
/// the code converts one it builds to the interface (`iface` its lookup): a variable declared as
/// it, an argument of a function taking it, a return of one returning it, a field holding it;
/// with no such line, its declaration stands for it. Also the uses that may convert one (a value
/// built elsewhere, a call of a function taking the interface): listed, not proven.
pub(super) fn go_implementors(
    root: &Path,
    owner: &str,
    method: &str,
    judged: &Judged,
    iface: &ExploreResult,
) -> (Vec<ImplementorRef>, Vec<CallResult>) {
    let dir = |p: &str| Path::new(p).parent().map(Path::to_path_buf);
    // The concrete methods named `name`, by their type and package.
    let methods = |name: &str| -> Vec<DefResult> {
        let Ok(found) = run_lookup(name, root) else {
            return Vec::new();
        };
        (found.defs.into_iter())
            .filter(|d| d.signature.starts_with("func") && d.path.ends_with(".go"))
            .filter(|d| d.owner_type.as_deref().is_some_and(|o| o != owner))
            .collect()
    };
    let key = |d: &DefResult| (d.owner_type.clone().unwrap_or_default(), dir(&d.path));
    let mut slots: Vec<CallResult> = (iface.calls.iter().chain(&iface.test_calls))
        .cloned()
        .collect();
    // An interface embedding `owner` (`Store` of `Reader`) takes its implementors as well.
    for u in (iface.calls.iter()).filter(|u| u.reason == "implements") {
        if let Ok(sub) = run_lookup(&format!("{} {}", u.path, u.enclosing), root)
            && (sub.types.iter()).any(|t| t.name == u.enclosing && t.kind == "interface")
        {
            slots.extend(sub.calls.into_iter().chain(sub.test_calls));
        }
    }
    let mut maybe: Vec<CallResult> = Vec::new();
    // Calls of the functions taking the interface may pass an implementor that broke.
    if judged.change != Some(Change::Body) {
        let takers: BTreeSet<(String, String)> = (slots.iter())
            .filter(|u| u.reason.contains("param"))
            .map(|u| (u.path.clone(), u.enclosing.clone()))
            .collect();
        for (path, f) in takers.into_iter().take(MAX_IFACE_TAKERS) {
            if let Ok(c) = run_lookup(&format!("{path} {f}"), root) {
                maybe.extend(c.calls.into_iter().chain(c.test_calls));
            }
        }
    }
    // Each type with a file declaring one of its methods.
    let mut types: Option<BTreeMap<(String, Option<PathBuf>), String>> = None;
    for m in (iface.defs.iter()).filter(|d| d.owner_type.as_deref() == Some(owner)) {
        if judged.change == Some(Change::Added) && m.name == method {
            continue;
        }
        let have: BTreeMap<_, _> = (methods(&m.name).iter())
            .map(|d| (key(d), d.path.clone()))
            .collect();
        let kept = match types.take() {
            Some(mut t) => {
                t.retain(|k, _| have.contains_key(k));
                t
            }
            None => have,
        };
        if kept.is_empty() {
            return (Vec::new(), maybe);
        }
        types = Some(kept);
    }
    let own = methods(method);
    let last = |e: &str| e.rsplit('.').next().unwrap_or(e).to_string();
    let mut out = Vec::new();
    for ((ty, at), file) in types.unwrap_or_default() {
        let decls: Vec<String> = (own.iter())
            .filter(|d| key(d) == (ty.clone(), at.clone()))
            .map(|d| d.signature.clone())
            .collect();
        if !verdict::breaks(judged, &Use::Implementor { decls: &decls }) {
            continue;
        }
        let Ok(built) = run_lookup(&format!("{file} {ty}"), root) else {
            continue;
        };
        let converted = |b: &CallResult| {
            slots.iter().any(|u| {
                let f = last(&u.enclosing);
                let field = u.snippet.split_whitespace().next().unwrap_or("");
                u.reason.contains("local") && (&u.path, u.line) == (&b.path, b.line)
                    || u.reason.contains("param") && b.snippet.contains(&format!("{f}("))
                    || u.reason.contains("return")
                        && u.enclosing == b.enclosing
                        && b.snippet.trim_start().starts_with("return")
                    || u.reason == "field"
                        && (b.snippet.contains(&format!("{field}:"))
                            || b.snippet.contains(&format!(".{field} =")))
            })
        };
        let mut builds: Vec<CallResult> = (built.calls.iter().chain(&built.test_calls))
            .filter(|b| b.reason == "new")
            .cloned()
            .collect();
        // `func NewMem() *Mem`: its callers build one too.
        let ctors: Vec<&CallResult> = (built.calls.iter())
            .filter(|b| b.reason == "return" && !b.enclosing.contains('.'))
            .collect();
        for f in &ctors {
            if let Ok(c) = run_lookup(&format!("{} {}", f.path, f.enclosing), root) {
                builds.extend(c.calls.into_iter().chain(c.test_calls));
            }
        }
        builds.retain(|b| !(ctors.iter()).any(|f| f.enclosing == b.enclosing && f.path == b.path));
        let (sites, rest): (Vec<CallResult>, Vec<CallResult>) =
            builds.into_iter().partition(|b| converted(b));
        maybe.extend(rest);
        let sites: Vec<ImplementorRef> = (sites.iter())
            .map(|b| ImplementorRef {
                path: b.path.clone(),
                line: b.line,
                name: ty.clone(),
            })
            .collect();
        match (sites.is_empty(), built.types.iter().find(|t| t.name == ty)) {
            (false, _) => out.extend(sites),
            (true, Some(t)) => out.push(ImplementorRef {
                path: t.path.clone(),
                line: t.start_line,
                name: ty.clone(),
            }),
            (true, None) => {}
        }
    }
    (out, maybe)
}

/// The lines building a C++ `name` (`User u(..)`, `Repo r;`, `make_unique<User>(..)`), read as
/// text with no enclosing function. shortcut: lookups miss such declarations; drop this once
/// the resolver reports them.
pub(super) fn cpp_builds(root: &Path, name: &str) -> Vec<CallResult> {
    let pat = ident_boundary_pattern(name);
    let Ok(scan) = find_candidate_files(root, &pat, &all_extensions(), PER_LOOKUP_MAX_RESULTS)
    else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for file in scan.files {
        let path = rel_path_slash(root, &file);
        if !path_lang(&path).is_some_and(|l| l.is_c_cpp()) {
            continue;
        }
        let Some(src) = crate::lang::read_source_utf8_or_cp1250(&file) else {
            continue;
        };
        let is_test = is_non_prod_path(Path::new(&path));
        out.extend(
            (src.lines().enumerate())
                .filter(|(_, row)| constructs(row, name))
                .map(|(i, row)| CallResult {
                    path: path.clone(),
                    line: i + 1,
                    enclosing: String::new(),
                    confidence: "possible",
                    reason: "new".to_string(),
                    snippet: format::trim_snippet(row),
                    is_test,
                    arity: None,
                }),
        );
    }
    out
}

/// Whether type `owner` in `f` declares a field `name`.
pub(super) fn kept_field(f: &crate::ir::FileFacts, owner: &str, name: &str) -> bool {
    (f.types.iter())
        .filter(|t| t.name.rsplit('.').next() == Some(owner))
        .any(|t| t.fields.iter().any(|d| d.name == name))
}

/// Whether `row` calls `needle` (`self.store(`, `self.get::<T>(`), not only reads it.
pub(super) fn called(row: &str, needle: &str) -> bool {
    row.match_indices(needle).any(|(i, _)| {
        let after = &row[i + needle.len()..];
        !row[..i].ends_with(is_ident) && after.trim_start().starts_with(['(', ':'])
    })
}

/// The lines of a Rust or Go struct's own file that may build it by a literal (`User { .. }`,
/// `Self { .. }` in its `impl`), whose members changed: lookups leave a type's own file out.
pub(super) fn own_literals(seed: &TargetSeed, root: &Path, lang: Option<LangId>) -> Vec<CallerRef> {
    let (Some(rel), Some(shape), Some(lang)) = (&seed.rel_path, &seed.shape, lang) else {
        return Vec::new();
    };
    let rust = lang == LangId::Rust;
    // A literal breaks on its own line only by a member it must now name or a new order; one
    // naming a lost member breaks on that member's line, which this line scan cannot tell.
    let fresh = !shape.fresh.is_empty() || shape.reordered;
    if seed.kind != "struct" || !lang.is_rust_go() || !fresh {
        return Vec::new();
    }
    let Some(src) = crate::lang::read_source_utf8_or_cp1250(&root.join(rel)) else {
        return Vec::new();
    };
    let name = seed.query_name.as_str();
    (literal_lines(&src, name, rust).into_iter())
        .filter(|&(line, _)| !is_inside_seed(seed, rel, line))
        .map(|(line, l)| CallerRef {
            path: rel.clone(),
            line,
            enclosing: String::new(),
            depth: 1,
            via: None,
            confidence: "exact",
            reason: "new".to_string(),
            snippet: format::trim_snippet(l),
            outside_diff: false,
            breaking: false,
        })
        .collect()
}

/// The lines of `src`, a Rust or Go struct `name`'s own file, that may open a literal of it
/// (`Self { .. }` in its own `impl` too), with their text.
pub(super) fn literal_lines<'s>(src: &'s str, name: &str, rust: bool) -> Vec<(usize, &'s str)> {
    let decl = [
        "impl", "pub", "struct", "enum", "trait", "type", "fn", "func",
    ];
    (src.lines().enumerate())
        .filter(|&(i, l)| {
            let first = l.split_whitespace().next().unwrap_or("");
            let named = has_word(l, name)
                || rust && has_word(l, "Self") && {
                    // `Self` is this type only inside its own `impl`.
                    let header = src.lines().take(i).filter(|h| h.starts_with("impl")).last();
                    header.is_some_and(|h| {
                        let h = h.split_once('{').map_or(h, |(h, _)| h);
                        has_word(h.rsplit(" for ").next().unwrap_or(h), name)
                    })
                };
            named && l.contains('{') && !decl.contains(&first)
        })
        .map(|(i, l)| (i + 1, l))
        .collect()
}

/// The `use` lines of Rust files importing removed definition `name` (`pub use model::Book;`,
/// `use crate::{Book, Member};`): one no longer resolves, a re-export's too.
pub(super) fn use_lines(
    seed: &TargetSeed,
    root: &Path,
    changed: &HashSet<String>,
) -> Vec<CallerRef> {
    let name = seed.query_name.as_str();
    let rust = (seed.old.as_ref()).is_some_and(|o| path_lang(&o.key) == Some(LangId::Rust));
    if seed.change != Some(Change::Removed) || name.contains('.') || !rust {
        return Vec::new();
    }
    let pat = ident_boundary_pattern(name);
    let Ok(scan) = find_candidate_files(root, &pat, &["rs"], PER_LOOKUP_MAX_RESULTS) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for file in scan.files {
        let Some(src) = crate::lang::read_source_utf8_or_cp1250(&file) else {
            continue;
        };
        let imported = parse_file(&file, src.as_bytes())
            .is_some_and(|f| f.imports.iter().any(|i| i.original_name == name));
        if !imported {
            continue;
        }
        let path = rel_path_slash(root, &file);
        let mut within = false;
        for (i, l) in src.lines().enumerate() {
            let t = l.trim_start();
            let t = t.strip_prefix("pub").map_or(t, |r| {
                let r = r.trim_start();
                r.strip_prefix('(')
                    .and_then(|r| Some(r[r.find(')')? + 1..].trim_start()))
                    .unwrap_or(r)
            });
            within |= t.starts_with("use ");
            if within && has_word(l, name) {
                out.push(CallerRef {
                    path: path.clone(),
                    line: i + 1,
                    enclosing: String::new(),
                    depth: 1,
                    via: None,
                    confidence: "exact",
                    reason: "import".to_string(),
                    snippet: format::trim_snippet(l),
                    outside_diff: !changed.is_empty() && !changed.contains(&path),
                    breaking: false,
                });
            }
            within &= !l.contains(';');
        }
    }
    out
}

/// The lines naming changed member `m` of a Rust or Go struct as a key of a literal of it (`Book
/// { pages: 10, .. }`, `Self { genre }`, Go's `Book{Pages: 10}`): in its own file and where its
/// lookup builds one. A removed member breaks each; a retyped one only a literal value of a kind
/// its old type took and its new one does not.
pub(super) fn member_literals(
    seed: &TargetSeed,
    root: &Path,
    changed: &HashSet<String>,
) -> Vec<CallerRef> {
    let rel = (seed.rel_path.as_ref()).or(seed.old.as_ref().map(|o| &o.key));
    let (Some(rel), Some((owner, member))) = (rel, seed.query_name.rsplit_once('.')) else {
        return Vec::new();
    };
    let lang = path_lang(rel);
    let rust = lang == Some(LangId::Rust);
    if !matches!(lang, Some(LangId::Rust | LangId::Go))
        || !matches!(seed.change, Some(Change::Removed))
            && !(seed.change == Some(Change::Signature) && seed.retyped.is_some())
    {
        return Vec::new();
    }
    let mut sources: HashMap<String, Option<String>> = HashMap::new();
    let mut read = |p: &str| {
        (sources.entry(p.to_string()))
            .or_insert_with(|| crate::lang::read_source_utf8_or_cp1250(&root.join(p)))
            .clone()
    };
    let mut sites: Vec<(String, usize, String, &str)> = Vec::new();
    let src = read(rel);
    // A removed method beside a kept field of its name: the literal keys set the field.
    let owner_name = owner.rsplit('.').next().unwrap_or(owner);
    if seed.change == Some(Change::Removed)
        && let Some(src) = &src
        && parse_file(&root.join(rel), src.as_bytes())
            .is_some_and(|f| kept_field(&f, owner_name, member))
    {
        return Vec::new();
    }
    if let Some(src) = src {
        sites.extend(
            (literal_lines(&src, owner, rust).into_iter()).flat_map(|(n, _)| {
                [
                    (rel.clone(), n, String::new(), owner),
                    (rel.clone(), n, String::new(), "Self"),
                ]
            }),
        );
    }
    if let Ok(found) = run_lookup(&format!("{rel} {owner}"), root) {
        sites.extend(
            (found.calls.iter().chain(&found.test_calls))
                .filter(|c| c.reason == "new" && c.path != *rel)
                .map(|c| (c.path.clone(), c.line, c.enclosing.clone(), owner)),
        );
    }
    let mut out: Vec<CallerRef> = Vec::new();
    for (path, line, enclosing, name) in sites {
        let Some(src) = read(&path) else {
            continue;
        };
        for (_, at, value) in verdict::literal_keys(&src, line, name)
            .into_iter()
            .filter(|k| k.0 == member)
        {
            if out.iter().any(|c| (&c.path, c.line) == (&path, at)) {
                continue;
            }
            let fits = (seed.retyped.as_ref()).is_none_or(|(old, new)| {
                verdict::retyped_literal(&value, old, new, lang.unwrap_or(LangId::Rust))
            });
            out.push(CallerRef {
                path: path.clone(),
                line: at,
                enclosing: enclosing.clone(),
                depth: 1,
                via: None,
                confidence: "exact",
                reason: (if fits { "literal key" } else { VALUE_UNREAD }).to_string(),
                snippet: format::trim_snippet(src.lines().nth(at - 1).unwrap_or("")),
                outside_diff: !changed.is_empty() && !changed.contains(&path),
                breaking: false,
            });
        }
    }
    out
}

/// The methods of `owner`'s direct subtypes that override its `method` (defined in `rel`) by
/// mark (`@Override`, `override`, a Rust `impl Trait for`) and that its removal or new
/// parameters leave overriding nothing: a compile error. An unmarked namesake still compiles.
pub(super) fn overriders(
    root: &Path,
    rel: &str,
    owner: &str,
    method: &str,
    subs: &[(String, String)],
    judged: &Judged,
    source: &mut dyn FnMut(&str) -> Option<Rc<str>>,
) -> Vec<ImplementorRef> {
    if subs.is_empty() {
        return Vec::new();
    }
    let Ok(defs) = run_lookup(&format!("{rel} {owner}.{method}"), root) else {
        return Vec::new();
    };
    let mut out: Vec<ImplementorRef> = Vec::new();
    for (path, sub) in subs {
        for d in (defs.defs.iter())
            .filter(|d| &d.path == path && d.owner_type.as_deref() == Some(sub.as_str()))
        {
            let marked = source(&d.path).is_some_and(|src| overrides(&src, d.start_line, owner));
            let decls = [d.signature.clone()];
            if marked && verdict::breaks(judged, &Use::Implementor { decls: &decls }) {
                out.push(ImplementorRef {
                    path: d.path.clone(),
                    line: d.start_line,
                    name: sub.clone(),
                });
            }
        }
    }
    // Still declared above `owner`, it is still overridden.
    if !out.is_empty() && inherited(root, rel, owner, method, source) {
        out.clear();
    }
    out
}

/// Whether a type above `owner` (defined in `rel`), as the code is now, declares `method`, or may:
/// one outside the repository cannot be told, and a Java class extends `Object`.
pub(super) fn inherited(
    root: &Path,
    rel: &str,
    owner: &str,
    method: &str,
    source: &mut dyn FnMut(&str) -> Option<Rc<str>>,
) -> bool {
    let object = ["equals", "hashCode", "toString", "clone", "finalize"];
    if path_lang(rel) == Some(LangId::Java) && object.contains(&method) {
        return true;
    }
    let base = |t: &str| {
        let t = t.split('<').next().unwrap_or(t).trim();
        t.rsplit(['.', ':']).next().unwrap_or(t).to_string()
    };
    let owner = base(owner);
    let mut queue = vec![(rel.to_string(), owner.clone())];
    let mut seen: HashSet<String> = HashSet::new();
    while let Some((path, ty)) = queue.pop() {
        if !seen.insert(ty.clone()) {
            continue;
        }
        let Ok(found) = run_lookup(&format!("{path} {ty}"), root) else {
            return true;
        };
        let Some(t) = found.types.iter().find(|t| base(&t.name) == ty) else {
            return true;
        };
        if ty != owner {
            let file = source(&t.path).and_then(|s| parse_file(Path::new(&t.path), s.as_bytes()));
            let Some(file) = file else {
                return true;
            };
            let owned = |s: &&SymbolDef| s.owner_type.as_deref().map(base) == Some(ty.clone());
            if file.symbols.iter().filter(owned).any(|s| s.name == method) {
                return true;
            }
        }
        queue.extend(t.supertypes.iter().map(|s| (t.path.clone(), base(s))));
    }
    false
}

/// The types that extend or implement `owner` (defined in `rel`): (path, name).
pub(super) fn direct_subtypes(root: &Path, rel: &str, owner: &str) -> Vec<(String, String)> {
    let Ok(types) = run_lookup(&format!("{rel} {owner}"), root) else {
        return Vec::new();
    };
    (types.calls.into_iter().chain(types.test_calls))
        .filter(|c| c.reason == "implements")
        .map(|c| (c.path, c.enclosing))
        .collect()
}

/// Whether the method declared on `line` of `src` says it overrides: `@Override` or `override`
/// on the line or the one above, or a Rust `impl` block for trait `owner` holding it.
pub(super) fn overrides(src: &str, line: usize, owner: &str) -> bool {
    let lines: Vec<&str> = src.lines().collect();
    let at = line.saturating_sub(1);
    let near = lines.get(at.saturating_sub(1)..=at).unwrap_or_default();
    let marked = near
        .iter()
        .any(|l| l.contains("@Override") || has_word(l, "override"));
    let rust_impl = (lines.get(..at).unwrap_or_default().iter().rev())
        .find(|l| l.trim_start().starts_with("impl"))
        .is_some_and(|l| l.contains(" for ") && has_word(l, owner));
    marked || rust_impl && line > 0
}
