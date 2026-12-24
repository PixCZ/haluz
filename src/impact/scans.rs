//! Text scans for uses no lookup reports: implementors, overriders, imports, struct literals
//! of a changed member.

use super::*;
use crate::text::{line_of, row};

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

/// The types implementing `owner` (defined in `rel`), whose `method` was added or changed. Direct
/// implementors only: a subclass of an abstract implementor, an anonymous class or a lambda is not
/// followed.
pub(super) fn implementors(
    root: &Path,
    rel: &str,
    owner: &str,
    method: &str,
    change: Option<Change>,
) -> (Vec<ImplementorRef>, Vec<CallResult>) {
    let Ok(types) = run_lookup(&format!("{rel} {owner}"), root) else {
        return Default::default();
    };
    if path_lang(rel) == Some(LangId::Go) {
        return go_implementors(root, rel, owner, method, change, &types);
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
        out.push(ImplementorRef {
            path: c.path.clone(),
            line: c.line,
            name: c.enclosing.clone(),
            constructor: false,
            built: false,
        });
    }
    (out, Vec::new())
}

/// Go types satisfy an interface by their methods alone: the types declaring every other method
/// `owner` has (by name), and `method` too unless it was added. Each is listed where the code
/// converts one it builds to the interface (`iface` its lookup): a variable declared as it, an
/// argument of a function taking it, a return of one returning it, a field holding it; with no
/// such line, at its declaration. Also the uses that may convert one (a value built elsewhere, a
/// call of a function taking the interface).
pub(super) fn go_implementors(
    root: &Path,
    rel: &str,
    owner: &str,
    method: &str,
    change: Option<Change>,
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
            .filter(|d| d.owner_type.is_some())
            .filter(|d| d.owner_type.as_deref() != Some(owner) || dir(&d.path) != dir(rel))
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
    // Calls of the functions taking the interface may pass an implementor.
    if change != Some(Change::Body) {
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
    let added = change == Some(Change::Added);
    if !added {
        types = Some(
            (direct_subtypes(root, rel, owner).into_iter())
                .map(|(path, name)| ((name, dir(&path)), path))
                .collect(),
        );
    }
    // The lookup knows no type that lacks the added method: matched by the others' names.
    let specs = iface.defs.iter().filter(|_| added);
    for m in specs.filter(|d| d.owner_type.as_deref() == Some(owner)) {
        if m.name == method {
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
    let last = |e: &str| e.rsplit('.').next().unwrap_or(e).to_string();
    let mut out = Vec::new();
    for ((ty, _), file) in types.unwrap_or_default() {
        let Ok(built) = run_lookup(&format!("{file} {ty}"), root) else {
            continue;
        };
        let converted = |b: &CallResult| {
            slots.iter().any(|u| {
                let f = last(&u.enclosing);
                let field = u.snippet.split_whitespace().next().unwrap_or("");
                matches!(u.reason.as_str(), "local" | "variable")
                    && (&u.path, u.line) == (&b.path, b.line)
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
            .filter(|b| matches!(b.reason.as_str(), "new" | "variable"))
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
                constructor: false,
                built: false,
            })
            .collect();
        match (sites.is_empty(), built.types.iter().find(|t| t.name == ty)) {
            (false, _) => out.extend(sites),
            // A changed signature is listed at the type's own method, by `overriders`.
            (true, Some(_)) if change == Some(Change::Signature) => {}
            (true, Some(t)) => out.push(ImplementorRef {
                path: t.path.clone(),
                line: t.start_line,
                name: ty.clone(),
                constructor: false,
                built: false,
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
                    asked: String::new(),
                }),
        );
    }
    out
}

/// The lines where `rel` defines constructors: a row `cpp_builds` finds there is the constructor
/// itself, not a place that builds its type.
pub(super) fn ctor_lines(root: &Path, rel: &str) -> HashSet<usize> {
    let file = root.join(rel);
    let facts = crate::lang::read_source_utf8_or_cp1250(&file)
        .and_then(|src| crate::lang::parse_file(&file, src.as_bytes()));
    (facts.iter().flat_map(|f| &f.symbols))
        .filter(|s| s.kind == SymbolKind::Constructor)
        .map(|s| s.span.start_line)
        .collect()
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
    let (Some(rel), Some(lang)) = (&seed.rel_path, lang) else {
        return Vec::new();
    };
    let rust = lang == LangId::Rust;
    // A struct is labeled signature-changed when its members were added, dropped or reordered.
    if seed.kind != "struct" || !lang.is_rust_go() || seed.change != Some(Change::Signature) {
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
        })
        .collect()
}

/// The lines of `src`, a Rust or Go struct `name`'s own file, that may open a literal of it
/// (`Self { .. }` in its own `impl` too), with their text.
fn literal_lines<'s>(src: &'s str, name: &str, rust: bool) -> Vec<(usize, &'s str)> {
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

/// The lines naming removed or changed member `m` of a Rust or Go struct as a key of a literal of
/// it (`Book { pages: 10, .. }`, `Self { genre }`, Go's `Book{Pages: 10}`): in its own file and
/// where its lookup builds one. Lookups report none of them.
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
        || !matches!(seed.change, Some(Change::Removed | Change::Signature))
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
        for at in key_lines(&src, line, name, member) {
            if out.iter().any(|c| (&c.path, c.line) == (&path, at)) {
                continue;
            }
            out.push(CallerRef {
                path: path.clone(),
                line: at,
                enclosing: enclosing.clone(),
                depth: 1,
                via: None,
                confidence: "exact",
                reason: "literal key".to_string(),
                snippet: format::trim_snippet(src.lines().nth(at - 1).unwrap_or("")),
                outside_diff: !changed.is_empty() && !changed.contains(&path),
            });
        }
    }
    out
}

/// The lines a brace literal of `name` opening on `line` names `member` on as a key (Rust's
/// shorthand `Book { genre }` too).
fn key_lines(src: &str, line: usize, name: &str, member: &str) -> Vec<usize> {
    let Some((start, row)) = row(src, line) else {
        return Vec::new();
    };
    let open = row.match_indices(name).find_map(|(i, _)| {
        let rest = row[i + name.len()..].trim_start();
        (!row[..i].ends_with(is_ident) && rest.starts_with('{'))
            .then(|| start + row.len() - rest.len())
    });
    let Some((open, close)) = open.and_then(|o| Some((o, closing(src, o)?))) else {
        return Vec::new();
    };
    let body = &src[open + 1..close];
    (split_commas(body).into_iter())
        .filter_map(|part| {
            let part = part.trim();
            let key = &part[..part.find(|c: char| !is_ident(c)).unwrap_or(part.len())];
            let rest = part[key.len()..].trim_start();
            // `key: value` or the shorthand `key`, not a path (`a::b`).
            let keyed = rest.is_empty() || rest.starts_with(':') && !rest.starts_with("::");
            // Where the part starts in `body`: it is a slice of it.
            let at = part.as_ptr() as usize - body.as_ptr() as usize;
            (key == member && keyed).then(|| line_of(src, open + 1 + at))
        })
        .collect()
}

/// The offset of the bracket closing the one at `open` (`{`, `(`, `[`), past strings; `None`
/// past a cap, which keeps a huge file from being walked.
fn closing(src: &str, open: usize) -> Option<usize> {
    let b = src.as_bytes();
    let (mut depth, mut i) = (0usize, open);
    let cap = open.saturating_add(64 * 1024).min(b.len());
    while i < cap {
        match b[i] {
            q @ (b'"' | b'`') => {
                i += 1;
                while i < cap && b[i] != q {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'{' | b'(' | b'[' => depth += 1,
            b'}' | b')' | b']' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// `text` split at commas outside brackets and strings.
fn split_commas(text: &str) -> Vec<&str> {
    let b = text.as_bytes();
    let (mut out, mut depth, mut from, mut i) = (Vec::new(), 0usize, 0usize, 0usize);
    while i < b.len() {
        match b[i] {
            q @ (b'"' | b'`') => {
                i += 1;
                while i < b.len() && b[i] != q {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'{' | b'(' | b'[' => depth += 1,
            b'}' | b')' | b']' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
                out.push(text.get(from..i).unwrap_or(""));
                from = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(text.get(from..).unwrap_or(""));
    out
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
                });
            }
            within &= !l.contains(';');
        }
    }
    out
}

/// The methods of `owner`'s direct subtypes `subs` that override its removed or changed `method`
/// (defined in `rel`).
pub(super) fn overriders(
    root: &Path,
    rel: &str,
    owner: &str,
    method: &str,
    subs: &[(String, String)],
) -> Vec<ImplementorRef> {
    if subs.is_empty() {
        return Vec::new();
    }
    let Ok(defs) = run_lookup(&format!("{rel} {owner}.{method}"), root) else {
        return Vec::new();
    };
    // A Go type's methods may be in any file of its package.
    let go = path_lang(rel) == Some(LangId::Go);
    let same = |a: &str, b: &str| a == b || go && Path::new(a).parent() == Path::new(b).parent();
    let sub_of = |d: &DefResult| {
        (subs.iter()).find(|(p, s)| same(p, &d.path) && d.owner_type.as_deref() == Some(s.as_str()))
    };
    (defs.defs.iter())
        .filter_map(|d| {
            Some(ImplementorRef {
                path: d.path.clone(),
                line: d.start_line,
                name: sub_of(d)?.1.clone(),
                constructor: false,
                built: false,
            })
        })
        .collect()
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

/// Whether `text` calls an accessor of `field` (`getAge`, `isAdult`, `setAge`) that `home` writes.
pub(super) fn accessor_kept(home: &str, text: &str, field: &str) -> bool {
    let mut cs = field.chars();
    let Some(first) = cs.next() else {
        return false;
    };
    let cap: String = first.to_uppercase().chain(cs).collect();
    (["get", "is", "set"].iter())
        .map(|p| format!("{p}{cap}"))
        .any(|a| has_word(text, &a) && has_word(home, &a))
}

/// The name a file's module goes by: its stem, its directory's for a package's own file
/// (`mod.rs`, `__init__.py`, `index.ts`, a crate root) and for any Go file.
pub(super) fn module_name(file: &str, lang: LangId) -> String {
    let p = Path::new(file);
    let name =
        |o: Option<&std::ffi::OsStr>| o.map_or(String::new(), |s| s.to_string_lossy().into());
    let stem = name(p.file_stem());
    let own = matches!(stem.as_str(), "mod" | "__init__" | "index" | "lib" | "main");
    match lang == LangId::Go || own {
        true => name(p.parent().and_then(Path::file_name)),
        false => stem,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn module_names_follow_each_language() {
        assert_eq!(module_name("pkg/a.py", LangId::Python), "a");
        assert_eq!(module_name("pkg/__init__.py", LangId::Python), "pkg");
        assert_eq!(module_name("store/util.go", LangId::Go), "store");
        assert_eq!(module_name("src/impact.rs", LangId::Rust), "impact");
    }
}
