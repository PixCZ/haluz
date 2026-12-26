//! Same-named types of several packages, namespaces or files ("twins": `billing.Client` and
//! `shipping.Client`). A type name is pinned to its twin where it is written, by the imports,
//! package and namespace of that file, and carries the pin as a qualifier (`shipping.Client`)
//! through locals, fields, return types and type arguments. Every consumer reads the pin, so a
//! name written in one file and called in another keeps its meaning.

use super::names::code_lang;
use super::*;
use crate::ir::{TypeAlias, fold_case};

/// Pin of a twin nothing decides: it may be any of them.
pub(super) const UNDECIDED: &str = "?";
/// Pin of a library type that shares its name with repo types.
pub(super) const LIBRARY: &str = "!";
/// The home of a type outside any package or namespace.
pub(super) const GLOBAL: &str = "global";

/// The loaded types of one name (case folded): where each is declared and, once there are two
/// or more, its home (package, namespace or file).
#[derive(Default)]
pub(super) struct NamedTypes {
    entries: Vec<(PathBuf, usize, Option<String>, LangId)>,
    /// The distinct (language family, home) pairs, sorted; filled only when two or more types
    /// share the name.
    homes: Vec<(LangId, String)>,
}

/// Languages whose code names each other's types: a Java file may mean a Kotlin class, never a
/// C# one of the same name.
pub(super) fn family(lang: LangId) -> LangId {
    match code_lang(lang) {
        LangId::JavaScript => LangId::TypeScript,
        LangId::C => LangId::Cpp,
        LangId::Kotlin | LangId::Scala => LangId::Java,
        LangId::VisualBasic => LangId::CSharp,
        l => l,
    }
}

/// Separators of qualified names in any language, read as `.`.
fn dotted(s: &str) -> String {
    s.replace("::", ".").replace(['\\', '/', ':'], ".")
}

/// The pin of a resolved type (`shipping` in `shipping.Client`), `None` for a bare name.
pub(super) fn pin_of(ty: &str) -> Option<&str> {
    type_package(ty)
}

/// The position a type name written in a method body is looked up from. C# and Kotlin only (they
/// walk out of the types around it); the other languages keep their reading without one.
pub(super) fn written_at(facts: &FileFacts, at: usize) -> Option<usize> {
    matches!(facts.lang, LangId::CSharp | LangId::Kotlin).then_some(at)
}

/// Where a name is declared as an alias: file, index in `generics.aliases`. None for one that
/// only names a type parameter.
pub(super) type AliasUses = Vec<(PathBuf, usize)>;

pub(super) fn follows_aliases(lang: LangId) -> bool {
    matches!(lang, LangId::Kotlin | LangId::Scala | LangId::Swift)
}

/// `ty` as an answer writes it: [`GLOBAL`] is no name of the source.
pub(super) fn shown(ty: &str) -> &str {
    ty.strip_prefix(GLOBAL)
        .and_then(|t| t.strip_prefix('.'))
        .unwrap_or(ty)
}

/// A pin that names no home: undecided or a library.
pub(super) fn is_marker(pin: &str) -> bool {
    pin == UNDECIDED || pin == LIBRARY
}

/// The key of the twin the namespace text `t` names among `cands`: equal, a suffix of it (Go
/// import paths, nested types' outer class), it a suffix of the key (relative namespaces), else
/// the key containing its segments. `None` when no tier has exactly one.
pub(super) fn match_ns(t: &str, cands: &[String]) -> Option<String> {
    let t = dotted(t);
    let t = t.trim_matches('.');
    if t.is_empty() {
        return None;
    }
    if let Some(k) = cands.iter().find(|k| *k == t) {
        return Some(k.clone());
    }
    let longest = cands
        .iter()
        .filter(|k| t.ends_with(&format!(".{k}")) || t.starts_with(&format!("{k}.")))
        .max_by_key(|k| k.len());
    if let Some(k) = longest {
        return Some(k.clone());
    }
    let unique = |hits: Vec<&String>| match hits.as_slice() {
        [one] => Some((*one).clone()),
        _ => None,
    };
    let tail = format!(".{t}");
    if let Some(k) = unique(cands.iter().filter(|k| k.ends_with(&tail)).collect()) {
        return Some(k);
    }
    let segs: Vec<&str> = t.split('.').filter(|s| !s.is_empty()).collect();
    unique(
        cands
            .iter()
            .filter(|k| {
                let ks: Vec<&str> = k.split('.').collect();
                ks.windows(segs.len()).any(|w| w == segs.as_slice())
            })
            .collect(),
    )
}

/// The twin a path import through an alias (`@app/services/user.service`, a tsconfig `paths`
/// entry) names: the file key of its file name sharing the most of its segments in order.
/// `None` on a tie.
fn aliased_path_match(t: &str, cands: &[String]) -> Option<String> {
    let segs: Vec<String> = (t.trim_matches(['"', '\'', '`']).split('/'))
        .filter(|s| !matches!(*s, "" | "." | ".."))
        .map(key_segment)
        .collect();
    let score = |k: &String| {
        let ks: Vec<&str> = k.split('.').collect();
        if ks.last().copied() != segs.last().map(String::as_str) {
            return 0;
        }
        // Longest common subsequence of the segments.
        let mut row = vec![0usize; ks.len() + 1];
        for s in &segs {
            let mut diag = 0;
            for (j, k) in ks.iter().enumerate() {
                let up = row[j + 1];
                row[j + 1] = if s == k { diag + 1 } else { up.max(row[j]) };
                diag = up;
            }
        }
        row[ks.len()]
    };
    let scored: Vec<(usize, &String)> = cands.iter().map(|k| (score(k), k)).collect();
    let best = scored.iter().map(|(n, _)| *n).max().filter(|n| *n > 0)?;
    match scored
        .iter()
        .filter(|(n, _)| *n == best)
        .collect::<Vec<_>>()[..]
    {
        [(_, k)] => Some((*k).clone()),
        _ => None,
    }
}

/// A path segment as a file key spells it: `user.service` -> `user_service`.
fn key_segment(s: &str) -> String {
    s.chars()
        .map(|c| if is_ident(c) { c } else { '_' })
        .collect()
}

/// The written spelling of `name` in the type text `raw`: its qualifier and local name
/// (`legacy.User` -> `legacy`, `User`; `LegacyUser`, an alias, as is). Plain `name` if absent.
pub(super) fn written_parts(facts: &FileFacts, raw: &str, name: &str) -> (Option<String>, String) {
    let ci = facts.lang.is_case_insensitive();
    let alias_of = |local: &str| {
        facts
            .imports
            .iter()
            .any(|i| eq_name(&i.local_name, local, ci) && eq_name(&i.original_name, name, ci))
    };
    for tok in
        raw.split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '$' | '.' | ':' | '\\')))
    {
        let tok = tok.trim_matches([':', '.']);
        let (qual, last) = match tok.rfind(['.', ':', '\\']) {
            Some(i) => (Some(tok[..i].trim_end_matches(':')), &tok[i + 1..]),
            None => (None, tok),
        };
        if !last.is_empty() && (eq_name(last, name, ci) || alias_of(last)) {
            return (
                qual.filter(|q| !q.is_empty()).map(str::to_string),
                last.to_string(),
            );
        }
    }
    (None, name.to_string())
}

/// The homes among `cands` of the namespaces that `src` opens whole.
fn opened(src: &str, cands: &[String]) -> Vec<String> {
    (wildcard_imports(src).into_iter())
        .chain(src.lines().take(200).filter_map(|l| {
            l.trim()
                .strip_prefix("using namespace ")
                .map(|r| r.trim_end_matches(';').trim())
        }))
        .filter_map(|w| match_ns(w, cands))
        .collect()
}

/// `ks` when it is one home, however often.
fn one(mut ks: Vec<String>) -> Option<String> {
    ks.sort();
    ks.dedup();
    match ks.as_slice() {
        [k] => Some(k.clone()),
        _ => None,
    }
}

/// Whether a type of `lang` lives in its package or namespace, not in its file.
fn namespaced(lang: LangId) -> bool {
    matches!(
        lang,
        LangId::Java
            | LangId::Kotlin
            | LangId::Scala
            | LangId::Go
            | LangId::CSharp
            | LangId::VisualBasic
            | LangId::Php
            | LangId::Cpp
            | LangId::C
            | LangId::Ruby
    )
}

/// A type by its case-folded name and home, where that is told.
type Node = (String, Option<String>);
type ImportedLink = (Node, String, PathBuf, String, String);

/// The types above and below a queried one by (case-folded) name, with the homes of those of
/// them whose name others share; no homes where one could not be told.
pub(super) struct Kin(HashMap<String, Option<HashSet<String>>>);

impl Kin {
    pub(super) fn has(&self, name: &str) -> bool {
        self.0.contains_key(&fold_case(name))
    }

    /// Whether the twin `home` of `name` is related; also when nothing is known of the name.
    pub(super) fn may_be(&self, name: &str, home: &str) -> bool {
        (self.0.get(&fold_case(name)))
            .is_none_or(|homes| homes.as_ref().is_none_or(|h| h.contains(home)))
    }
}

impl NamedTypes {
    /// The declaring file, the index into its types, the home when several share the name, and
    /// the language family.
    pub(super) fn entries(&self) -> &[(PathBuf, usize, Option<String>, LangId)] {
        &self.entries
    }
}

impl QuerySession {
    /// The relatives of `owner` (its twin `meant`) among the types called `names`, each supertype
    /// read as the type its file means: `Order` above `beta.Item` is not `alpha.Order`. `None`
    /// when no two types share one of these names.
    pub(super) fn kin(
        &mut self,
        owner: &str,
        meant: Option<&str>,
        names: &HashSet<String>,
    ) -> Option<Kin> {
        let of: HashSet<String> = (names.iter().map(String::as_str).chain([owner]))
            .map(fold_case)
            .collect();
        // A twin that lacks the queried member was not read, but may be the one a file means.
        let files: Vec<PathBuf> = of.iter().flat_map(|n| self.files_named(n)).collect();
        self.load_files_parallel(&files);
        if !of.iter().any(|n| self.twin_homes(n, None).is_some()) {
            return None;
        }
        let (mut links, imported) = loop {
            let links = self.kin_links(&of);
            // Java: a member type inherited from a type not read yet.
            let unread = self.take_java_unread();
            let before = self.files.len();
            self.load_files_parallel(&unread);
            if self.files.len() == before {
                break links;
            }
        };
        // Importers of one directory read a specifier alike; a package's scans the repo.
        let mut bound: HashMap<(PathBuf, String, String), Vec<Option<String>>> = HashMap::new();
        for (sub, name, from, spec, export) in imported {
            let dir = from.parent().unwrap_or(&from).to_path_buf();
            let homes = (bound.entry((dir, spec.clone(), export.clone()))).or_insert_with(|| {
                let bound = self.ts_bind(&from, &spec, &export);
                let mut homes: Vec<Option<String>> = (bound.homes.iter())
                    .map(|(file, _)| Some(self.file_key(file)))
                    .collect();
                if homes.is_empty() && !bound.foreign {
                    homes.push(None);
                }
                homes
            });
            links.extend((homes.iter()).map(|h| (sub.clone(), (name.clone(), h.clone()))));
        }
        let meets =
            |a: &Node, b: &Node| a.0 == b.0 && (a.1.is_none() || b.1.is_none() || a.1 == b.1);
        let start: Node = (fold_case(owner), meant.map(str::to_string));
        let mut related: HashSet<Node> = HashSet::from([start.clone()]);
        for up in [true, false] {
            let mut todo = vec![start.clone()];
            let mut seen: HashSet<Node> = HashSet::from([start.clone()]);
            while let Some(n) = todo.pop() {
                for (sub, sup) in &links {
                    let (from, to) = if up { (sub, sup) } else { (sup, sub) };
                    if meets(from, &n) && seen.insert(to.clone()) {
                        todo.push(to.clone());
                    }
                }
            }
            related.extend(seen);
        }
        let mut homes: HashMap<String, Option<HashSet<String>>> = HashMap::new();
        for (name, home) in related {
            let all = homes.entry(name).or_insert_with(|| Some(HashSet::new()));
            match (home, all) {
                (Some(h), Some(all)) => {
                    all.insert(h);
                }
                (_, all) => *all = None,
            }
        }
        Some(Kin(homes))
    }

    /// The supertype links of the loaded types to those called `of`, and the ones an import
    /// binds: subtype, name, importing file, specifier and exported name.
    fn kin_links(&self, of: &HashSet<String>) -> (Vec<(Node, Node)>, Vec<ImportedLink>) {
        let mut links: Vec<(Node, Node)> = Vec::new();
        // What a module's import binds is for `ts_bind`, which reads files.
        let mut imported: Vec<ImportedLink> = Vec::new();
        for (path, f) in &self.files {
            // A type names all its supertypes in its head.
            let head = matches!(
                names::code_lang(f.lang),
                LangId::Java | LangId::Kotlin | LangId::Scala | LangId::CSharp | LangId::TypeScript
            );
            for (i, t) in f.types.iter().enumerate() {
                for sup in &t.supertypes {
                    let name = resolve_import_alias(f, sup);
                    if !of.contains(&fold_case(&name)) {
                        continue;
                    }
                    let src = self.sources.get(path).map_or("", String::as_str);
                    let text = rules::type_source(src, t);
                    let sub = (fold_case(&t.name), self.type_home(path, i));
                    let raw = match rules::written_super(text, &t.name, sup) {
                        Some(raw) if f.lang != LangId::Dart => raw,
                        None if head => sup,
                        // Ruby's `include A::Mix`, Go's embedded `store.Base`, the import prefix
                        // of Dart's `p.Base`: which one of the name is not told.
                        _ => {
                            links.push((sub, (fold_case(&name), None)));
                            continue;
                        }
                    };
                    let local = raw.split('.').next().unwrap_or(raw);
                    let import = f.imports.iter().find(|i| i.local_name == local);
                    if let Some(imp) = import.filter(|_| f.lang.is_ts_js()) {
                        let export = match imp.original_name.as_str() {
                            "*" => &name,
                            n => n,
                        };
                        let of = (path.clone(), imp.module_path.clone(), export.to_string());
                        imported.push((sub, fold_case(&name), of.0, of.1, of.2));
                        continue;
                    }
                    let pinned = self.pin(f, raw, name.clone(), Some(t.span.start_byte));
                    let home = match pin_of(&pinned) {
                        Some(LIBRARY) => continue,
                        Some(UNDECIDED) | None => None,
                        Some(h) => Some(h.to_string()),
                    };
                    links.push((sub, (fold_case(&name), home)));
                }
            }
        }
        (links, imported)
    }

    /// Records the types and members of a just loaded file by name (and the homes of the shared
    /// type names).
    pub(super) fn index_types(&mut self, path: &Path) {
        let Some(f) = self.files.get(path) else {
            return;
        };
        let keys: Vec<String> = f.symbols.iter().map(|s| fold_case(&s.name)).collect();
        for (i, key) in keys.into_iter().enumerate() {
            let at = self.members.entry(key).or_default();
            let hit = (path.to_path_buf(), i);
            if let Err(pos) = at.binary_search(&hit) {
                at.insert(pos, hit);
            }
        }
        let Some(f) = self.files.get(path) else {
            return;
        };
        if follows_aliases(f.lang) {
            for (i, a) in f.generics.aliases.iter().enumerate() {
                let e = self.type_aliases.entry(a.0.clone()).or_default();
                let hit = (path.to_path_buf(), i);
                if !e.contains(&hit) {
                    e.push(hit);
                }
            }
            for p in &f.generics.type_params {
                self.type_aliases.entry(p.0.clone()).or_default();
            }
        }
        let fam = family(f.lang);
        // A name read before may mean one of the new file's types.
        self.java_supers.forget();
        let names: Vec<String> = f.types.iter().map(|t| fold_case(&t.name)).collect();
        for (i, name) in names.into_iter().enumerate() {
            let e = self.named_types.entry(name.clone()).or_default();
            if e.entries.iter().any(|(p, j, _, _)| p == path && *j == i) {
                continue;
            }
            e.entries.push((path.to_path_buf(), i, None, fam));
            if e.entries.len() < 2 {
                continue;
            }
            let todo: Vec<(usize, PathBuf, usize)> = e
                .entries
                .iter()
                .enumerate()
                .filter(|(_, (_, _, h, _))| h.is_none())
                .map(|(k, (p, j, _, _))| (k, p.clone(), *j))
                .collect();
            let found: Vec<(usize, Option<String>)> = todo
                .into_iter()
                .map(|(k, p, j)| (k, self.type_home(&p, j)))
                .collect();
            let Some(e) = self.named_types.get_mut(&name) else {
                continue;
            };
            for (k, h) in found {
                e.entries[k].2 = h;
            }
            let mut homes: Vec<(LangId, String)> = e
                .entries
                .iter()
                .filter_map(|x| Some((x.3, x.2.clone()?)))
                .collect();
            homes.sort_by(|a, b| a.1.cmp(&b.1));
            homes.dedup();
            e.homes = homes;
        }
    }

    /// What the alias or bounded type parameter `ty`, the type of `recv`, stands for.
    fn alias_target(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        ty: &str,
    ) -> Option<String> {
        let uses = self.type_aliases.get(ty)?;
        let at = call.byte_offset;
        let covers = |a: &&TypeAlias| a.0 == ty && a.3.is_none_or(|(s, e)| s <= at && at < e);
        let g = &facts.generics;
        let innermost = |list: &'_ [TypeAlias]| {
            (list.iter().filter(covers))
                .max_by_key(|a| a.3.map(|s| s.0))
                .map(|a| a.1.clone())
        };
        let declared = self.receiver_declared_type(call.scope(facts), recv);
        // The `T` another type's method returns is not the `T` in scope here.
        let param = innermost(&g.type_params)
            .filter(|_| (declared.as_deref()).is_some_and(|raw| normalize_type_name(raw) == ty));
        if let Some(target) = param.or_else(|| innermost(&g.aliases)) {
            let base = normalize_type_name(&target);
            let resolved = resolve_import_alias(facts, &base);
            return (!base.is_empty()).then(|| self.pin(facts, &target, resolved, Some(at)));
        }
        if (self.named_type_defs(ty).iter()).any(|(_, t)| t.kind != TypeKind::TypeAlias) {
            return None;
        }
        let src = (self.sources.get(&facts.path)).filter(|_| facts.lang == LangId::Scala);
        let src = src.map_or("", |s| s);
        let seen = |f: &FileFacts, a: &TypeAlias| {
            let Some((start, end)) = a.3 else {
                return true;
            };
            // One of a type is in sight in what extends the type and where it is imported.
            let owner = (f.types.iter())
                .filter(|t| t.span.start_byte <= start && end <= t.span.end_byte)
                .max_by_key(|t| t.span.start_byte);
            let written = declared.as_deref().and_then(|raw| raw.strip_suffix(ty));
            let of = written.and_then(|q| q.strip_suffix('.')?.rsplit('.').next());
            owner.is_some_and(|o| {
                if let Some(of) = of {
                    return of == o.name;
                }
                (scala_import_objects(src, ty).iter()).any(|(.., object)| *object == o.name)
                    || (call.enclosing_type.as_deref())
                        .is_some_and(|t| t == o.name || self.is_subtype_of(t, &o.name))
            })
        };
        let mut found: Vec<String> = (uses.iter())
            .filter_map(|(p, i)| {
                let f = self
                    .files
                    .get(p)
                    .filter(|f| family(f.lang) == family(facts.lang))?;
                let a = f.generics.aliases.get(*i).filter(|a| seen(f, a))?;
                let resolved = resolve_import_alias(f, &normalize_type_name(&a.1));
                Some(self.pin(f, &a.1, resolved, Some(a.2)))
            })
            .collect();
        found.sort();
        found.dedup();
        found.pop().filter(|_| found.is_empty())
    }

    /// Kotlin, Scala, Swift: `ty`, the type of `recv`, with the aliases of the repository and the
    /// bounded type parameters followed.
    pub(super) fn unaliased(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        mut ty: String,
    ) -> String {
        for _ in 0..4 {
            match self.alias_target(facts, call, recv, &ty) {
                Some(next) if follows_aliases(facts.lang) && next != ty => ty = next,
                _ => break,
            }
        }
        ty
    }

    /// Whether `ty` is a type parameter or an alias that the call does not tell the type of.
    pub(super) fn is_unsaid(&self, facts: &FileFacts, ty: &str) -> bool {
        let uses = self.type_aliases.get(ty);
        follows_aliases(facts.lang)
            && (is_type_param(ty) || uses.is_some())
            && (self.named_type_defs(ty).iter()).all(|(_, t)| t.kind == TypeKind::TypeAlias)
    }

    /// The loaded files' symbols named `name` (case-folded match; callers keep their own exact or
    /// `eq_name` filter), in `files` order: what `self.files.values().flat_map(|f| &f.symbols)`
    /// yields for that name, without reading the other files.
    pub(super) fn named_members<'a>(
        &'a self,
        name: &str,
    ) -> impl Iterator<Item = (&'a FileFacts, &'a SymbolDef)> + 'a {
        let hits = self
            .members
            .get(&fold_case(name))
            .map_or(&[][..], Vec::as_slice);
        hits.iter().filter_map(|(p, i)| {
            let f = self.files.get(p)?;
            Some((f, f.symbols.get(*i)?))
        })
    }

    /// The loaded types named `name` (case-folded match; callers keep their filter), in `files`
    /// order then declaration order, from `named_types`.
    pub(super) fn named_type_defs(&self, name: &str) -> Vec<(&FileFacts, &TypeDef)> {
        let mut at: Vec<(&PathBuf, usize)> = (self.named_types.get(&fold_case(name)))
            .map(|e| e.entries.iter().map(|(p, j, _, _)| (p, *j)).collect())
            .unwrap_or_default();
        at.sort();
        at.dedup();
        at.into_iter()
            .filter_map(|(p, j)| {
                let f = self.files.get(p)?;
                Some((f, f.types.get(j)?))
            })
            .collect()
    }

    /// The loaded `lang` files declaring a type named exactly `name`, each once, in path order:
    /// where that type's `generics` entries live.
    pub(super) fn declaring_facts(&self, name: &str, lang: LangId) -> Vec<&FileFacts> {
        let mut out: Vec<&FileFacts> = (self.named_type_defs(name).into_iter())
            .filter(|(f, t)| f.lang == lang && t.name == name)
            .map(|(f, _)| f)
            .collect();
        out.dedup_by_key(|f| &f.path);
        out
    }

    /// The loaded files declaring a type named exactly `name`, from the index rather than a
    /// scan of every loaded file.
    pub(super) fn files_declaring(&self, name: &str) -> Vec<PathBuf> {
        let Some(e) = self.named_types.get(&fold_case(name)) else {
            return Vec::new();
        };
        let mut out: Vec<PathBuf> = (e.entries.iter())
            .filter(|(p, j, _, _)| {
                (self.files.get(p).and_then(|f| f.types.get(*j))).is_some_and(|t| t.name == name)
            })
            .map(|(p, _, _, _)| p.clone())
            .collect();
        out.dedup();
        out
    }

    /// The homes of the repo's same-named types `name`, when two or more differ: of the
    /// language family of `from` (a file), or of any language.
    pub(super) fn twin_homes(&self, name: &str, from: Option<&FileFacts>) -> Option<Vec<String>> {
        let e = self.named_types.get(&fold_case(name))?;
        if e.homes.len() < 2 {
            return None;
        }
        let fam = from.map(|f| family(f.lang));
        let mut homes: Vec<String> = e
            .homes
            .iter()
            .filter(|(l, _)| fam.is_none_or(|f| f == *l))
            .map(|(_, h)| h.clone())
            .collect();
        homes.dedup();
        (homes.len() >= 2).then_some(homes)
    }

    /// The key that tells a file apart: its root-relative path without extension, dotted.
    pub(super) fn file_key(&self, path: &Path) -> String {
        let rel = path
            .strip_prefix(&self.root)
            .unwrap_or(path)
            .with_extension("");
        rel.components()
            .filter_map(|c| c.as_os_str().to_str())
            .map(key_segment)
            .collect::<Vec<_>>()
            .join(".")
    }

    /// The namespace (VB, PHP, C++; C#: read off the tree), enclosing modules and classes (Ruby) or package (Java,
    /// Kotlin, Scala, Go) that declares the text at byte `at` of `path`, dotted; `None` outside
    /// any.
    // shortcut: the nearest declaration before `at` counts, nesting and closed blocks aside (but
    // VB's `End Namespace`); track braces if types after a closed namespace show up.
    fn namespace_at(&self, path: &Path, lang: LangId, at: usize) -> Option<String> {
        let src = self.sources.get(path)?;
        let before = src.get(..at.min(src.len()))?;
        match lang {
            LangId::Java | LangId::Kotlin | LangId::Scala => {
                return source_package(src).map(dotted);
            }
            LangId::Go => {
                return path
                    .parent()
                    .and_then(Path::file_name)
                    .and_then(|n| n.to_str())
                    .map(str::to_string);
            }
            LangId::CSharp => return self.files.get(path)?.generics.cs_space(at),
            _ => {}
        }
        if lang == LangId::Ruby {
            return ruby::home(self.files.get(path)?, at);
        }
        let kw = "namespace ";
        let mut closed = 0usize;
        for line in before.lines().rev() {
            let l = line.trim_start();
            let lower = l.to_ascii_lowercase();
            if lang == LangId::VisualBasic && lower.starts_with("end namespace") {
                closed += 1;
                continue;
            }
            let head = if lang == LangId::VisualBasic {
                lower.starts_with(kw).then(|| &l[kw.len()..])
            } else {
                l.strip_prefix(kw)
            };
            let Some(rest) = head else {
                continue;
            };
            if closed > 0 {
                closed -= 1;
                continue;
            }
            let rest = rest.trim_start();
            let end = rest
                .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | ':' | '\\')))
                .unwrap_or(rest.len());
            let name = dotted(&rest[..end]);
            let name = name.trim_matches('.');
            if !name.is_empty() {
                return Some(name.to_string());
            }
        }
        None
    }

    /// The home of type `idx` of the loaded file `path` (see [`Self::home_at`]).
    pub(super) fn type_home(&self, path: &Path, idx: usize) -> Option<String> {
        let f = self.files.get(path)?;
        let td = f.types.get(idx)?;
        // Rust `impl Render for Account` in another file declares no `Account` of its own.
        let at = td.span.start_byte;
        if f.lang == LangId::Rust
            && (self.sources.get(path)).is_some_and(|s| {
                let head = s.get(at..).unwrap_or("");
                head.starts_with("impl") || head.starts_with("unsafe impl")
            })
        {
            return None;
        }
        let lang = code_lang(f.lang);
        if matches!(lang, LangId::CSharp | LangId::Java | LangId::Kotlin) {
            return Some(self.type_scope(f, lang, at));
        }
        if lang == LangId::TypeScript
            && let Some(home) = self.ts_augmented_home(f, at)
        {
            return Some(home);
        }
        Some(self.home_at(path, lang, at))
    }

    /// TypeScript: the home of a declaration inside `declare module "./m" { .. }`.
    // shortcut: relative specifiers only, `./dir` is not read as `dir/index.ts`.
    fn ts_augmented_home(&self, f: &FileFacts, at: usize) -> Option<String> {
        let (spec, _, _) = f
            .generics
            .ts_augments
            .iter()
            .find(|(spec, start, end)| *start <= at && at < *end && spec.starts_with('.'))?;
        let mut target = f.path.parent()?.to_path_buf();
        for comp in Path::new(spec).components() {
            match comp {
                std::path::Component::ParentDir => {
                    target.pop();
                }
                std::path::Component::CurDir => {}
                std::path::Component::Normal(part) => target.push(part),
                _ => return None,
            }
        }
        let mut name = target.file_name()?.to_os_string();
        name.push(".ts");
        target.set_file_name(name);
        Some(self.file_key(&target))
    }

    /// C#, Java, Kotlin: the namespace and the types around byte `at` of `f`'s file, dotted (`Ns.Outer`,
    /// `global.Outer`): where a simple name written there is looked up from, innermost first
    /// (§7.8.2), and the home of a type declared there (a nested type is not its namespace's twin).
    pub(super) fn type_scope(&self, f: &FileFacts, lang: LangId, at: usize) -> String {
        let mut around: Vec<&TypeDef> = f
            .types
            .iter()
            .filter(|t| t.span.start_byte < at && at < t.span.end_byte)
            .collect();
        around.sort_by_key(|t| t.span.start_byte);
        let mut scope = self.home_at(&f.path, lang, at);
        for t in around {
            scope.push('.');
            scope.push_str(&t.name);
        }
        scope
    }

    /// C#: the namespace a name of unknown position is read in: the file's only one (`GLOBAL`
    /// when it declares none); `None` when it declares several.
    fn cs_sole_namespace(&self, path: &Path) -> Option<String> {
        match self.files.get(path)?.generics.cs_spaces.as_slice() {
            [] => Some(GLOBAL.to_string()),
            [(.., name)] => Some(name.clone()),
            _ => None,
        }
    }

    /// Where a type declared at byte `at` of `path` lives: its package or namespace where the
    /// language has them (`GLOBAL` outside any: a partial class or reopened Ruby class spread
    /// over files stays one type), else the file.
    pub(super) fn home_at(&self, path: &Path, lang: LangId, at: usize) -> String {
        match namespaced(lang) {
            true => self
                .namespace_at(path, lang, at)
                .unwrap_or_else(|| GLOBAL.to_string()),
            false => self.file_key(path),
        }
    }

    /// The home of the type `owner` that declares something at `span` of `path`: the one whose
    /// span holds it, else the file's only type of that name.
    pub(super) fn owner_home(
        &self,
        path: &Path,
        owner: &str,
        span: Option<&Span>,
    ) -> Option<String> {
        if let Some(i) = self.owner_type(path, owner, span) {
            return self.type_home(path, i);
        }
        let f = self.files.get(path)?;
        let ci = f.lang.is_case_insensitive();
        // C++ `void billing::Client::send()` outside the class: by its namespace.
        let several = f
            .types
            .iter()
            .filter(|t| eq_name(&t.name, owner, ci))
            .count()
            >= 2;
        span.filter(|_| several)
            .map(|s| self.home_at(path, code_lang(f.lang), s.start_byte))
    }

    /// Index in `files[path].types` of the type `owner` that holds `span`, else the only one
    /// of that name.
    pub(super) fn owner_type(
        &self,
        path: &Path,
        owner: &str,
        span: Option<&Span>,
    ) -> Option<usize> {
        let f = self.files.get(path)?;
        let ci = f.lang.is_case_insensitive();
        let named: Vec<usize> = (0..f.types.len())
            .filter(|&i| eq_name(&f.types[i].name, owner, ci))
            .collect();
        let inside = span.and_then(|s| {
            named
                .iter()
                .copied()
                .filter(|&i| span_within(s, &f.types[i].span))
                .min_by_key(|&i| f.types[i].span.end_byte - f.types[i].span.start_byte)
        });
        match (inside, named.as_slice()) {
            (Some(i), _) => Some(i),
            (None, [i]) => Some(*i),
            _ => None,
        }
    }

    /// Whether a definition owned by `owner` at `span` of `path` belongs to the twin `pin`.
    /// Go keeps its old reading: a package directory or `package` clause of that name.
    pub(super) fn in_home(&self, path: &Path, owner: &str, span: Option<&Span>, pin: &str) -> bool {
        let home = self.owner_home(path, owner, span);
        if (self.files.get(path)).is_some_and(|f| f.lang == LangId::Kotlin)
            && let Some(home) = &home
        {
            // A nested type is not its package's.
            return home == pin;
        }
        self.in_package(path, pin)
            || home.is_some_and(|h| h == pin)
            // Methods declared apart from their type (Go, Rust `impl`, C# partial elsewhere).
            || self.files.get(path).is_some_and(|f| {
                let ci = f.lang.is_case_insensitive();
                !f.types.iter().any(|t| eq_name(&t.name, owner, ci))
                    && self.home_at(
                        path,
                        code_lang(f.lang),
                        span.map_or(0, |s| s.start_byte),
                    ) == pin
            })
    }

    /// Which of the twins `cands` the name `local` (qualified by `qual`) means where `facts`'
    /// file writes it, at byte `at` when known: a qualifier or alias, the file's own type, its
    /// import, its own package or namespace, then the one namespace it opens. `LIBRARY` when it
    /// imports the name from elsewhere; `None` when nothing decides.
    pub(super) fn decide_home(
        &self,
        facts: &FileFacts,
        qual: Option<&str>,
        local: &str,
        name: &str,
        cands: &[String],
        at: Option<usize>,
    ) -> Option<String> {
        let lang = code_lang(facts.lang);
        if lang == LangId::Java {
            return self.java_home(facts, qual, name, at);
        }
        if lang == LangId::Kotlin {
            return self.kotlin_home(facts, qual, local, cands, at);
        }
        let ci = lang.is_case_insensitive();
        let in_cands = |k: &String| cands.contains(k);
        // The twins an import's files declare (TS, Python, Rust), else its text names.
        let via_import = |imp: &Import, text: &str| {
            let files = self.import_files(&facts.path, lang, imp);
            let ks: Vec<String> = files
                .iter()
                .flat_map(|p| match self.files.get(p) {
                    Some(f) => f
                        .types
                        .iter()
                        .enumerate()
                        .filter(|(_, t)| eq_name(&t.name, name, ci))
                        .filter_map(|(i, _)| self.type_home(p, i))
                        .collect::<Vec<_>>(),
                    // A file not loaded is its own home only where files are homes; a package
                    // import lists a whole directory of them.
                    None if namespaced(lang) => Vec::new(),
                    None => vec![self.file_key(p)],
                })
                .filter(in_cands)
                .collect();
            one(ks).or_else(|| match_ns(text, cands)).or_else(|| {
                lang.is_ts_js()
                    .then(|| aliased_path_match(&imp.module_path, cands))?
            })
        };
        if let Some(q) = qual {
            let head = q.split(['.', ':', '\\']).next().unwrap_or(q);
            if let Some(imp) = facts
                .imports
                .iter()
                .find(|i| eq_name(&i.local_name, head, ci) && !eq_name(&i.local_name, local, ci))
            {
                let module = imp
                    .module_path
                    .trim_matches(['"', '\'', '`'])
                    .trim_start_matches("import ");
                let rest = &q[head.len()..];
                let last = dotted(module);
                let last = last.rsplit('.').next().unwrap_or_default();
                let text = if imp.original_name == "*" || eq_name(last, &imp.original_name, ci) {
                    format!("{module}{rest}")
                } else {
                    format!("{module}.{}{rest}", imp.original_name)
                };
                if let Some(k) = via_import(imp, &text) {
                    return Some(k);
                }
            }
            return match_ns(q, cands);
        }
        let own_at = at.unwrap_or(0);
        let own: Vec<String> = facts
            .types
            .iter()
            .enumerate()
            .filter(|(_, t)| eq_name(&t.name, local, ci))
            .filter_map(|(i, _)| self.type_home(&facts.path, i))
            .collect();
        // C# §7.8.2 decides by scope below: the file's own type counts only where the name is
        // written inside its namespace or containing type.
        if !own.is_empty() && lang != LangId::CSharp {
            if let Some(k) = one(own.clone()) {
                return Some(k);
            }
            // The innermost same-named type around `at`, else the nearest enclosing scope's.
            let around = facts
                .types
                .iter()
                .enumerate()
                .filter(|(_, t)| {
                    eq_name(&t.name, local, ci)
                        && t.span.start_byte <= own_at
                        && own_at < t.span.end_byte
                })
                .max_by_key(|(_, t)| t.span.start_byte);
            if let Some((i, _)) = around {
                return self.type_home(&facts.path, i);
            }
            let here = self.home_at(&facts.path, lang, own_at);
            let mut ns = here.as_str();
            loop {
                if own.iter().any(|k| k == ns) {
                    return Some(ns.to_string());
                }
                ns = ns.rsplit_once('.')?.0;
            }
        }
        if let Some(imp) = facts
            .imports
            .iter()
            .find(|i| eq_name(&i.local_name, local, ci) && i.original_name != "*")
        {
            let module = imp
                .module_path
                .trim_matches(['"', '\'', '`'])
                .trim_start_matches("import ")
                .trim_start_matches("static ");
            // `a.b.Client` names its package `a.b`; Python's `from a.b import Client` names it.
            let module = match module.split_once(".{") {
                Some((pkg, _)) => pkg.to_string(),
                None => {
                    let d = dotted(module);
                    match d.rsplit_once('.') {
                        Some((pkg, last)) if eq_name(last, &imp.original_name, ci) => {
                            pkg.to_string()
                        }
                        _ => d,
                    }
                }
            };
            if let Some(k) = via_import(imp, &module) {
                return Some(k);
            }
            // A package's import names its type exactly: none of the repo's.
            let exact_imports = matches!(lang, LangId::Scala | LangId::Php | LangId::CSharp);
            return exact_imports.then(|| LIBRARY.to_string());
        }
        let src = self.sources.get(&facts.path).map_or("", String::as_str);
        if let Some(a) = at.filter(|_| lang == LangId::CSharp) {
            return self.cs_home(facts, name, cands, a);
        }
        {
            // Ruby and C# resolve outward through the enclosing namespaces, C# through the types
            // around the name first. Without a position a C# name of a type the file declares
            // is read in the file's only namespace; a file with several leaves it open.
            // shortcut: a nested type inherited from a base class is not on this walk (the name
            // stays undecided: probable); walk the base types if misses show up.
            let here = match lang {
                // A name without a position may be text read from another file (a generic
                // argument): only a type this file declares is placed by its namespace.
                LangId::CSharp if !own.is_empty() => self.cs_sole_namespace(&facts.path),
                _ => Some(self.home_at(&facts.path, lang, own_at)),
            };
            let mut ns = here.as_deref().unwrap_or_default();
            loop {
                if let Some(k) = cands.iter().find(|k| *k == ns) {
                    return Some(k.clone());
                }
                match ns.rsplit_once('.') {
                    Some((outer, _)) if matches!(lang, LangId::CSharp | LangId::Ruby) => ns = outer,
                    _ => break,
                }
            }
        }
        // Namespaces the file opens whole: Scala `._`, C# `using`, VB
        // `Imports`, C++ `using namespace`.
        let mut opened = opened(src, cands);
        if lang == LangId::VisualBasic {
            opened.extend(
                facts
                    .imports
                    .iter()
                    .filter_map(|i| match_ns(&i.module_path, cands)),
            );
        }
        one(opened)
    }

    /// C# §7.8.2: the home of the simple name `name` at byte `at`: the types around it and each
    /// namespace outward, a namespace's own `using`s after its types; then the global namespace
    /// and the file's `using`s.
    fn cs_home(&self, f: &FileFacts, name: &str, cands: &[String], at: usize) -> Option<String> {
        // §15.2.3: a type's own parameter `class Box<Thing>` hides every type of that name.
        let src = self.sources.get(&f.path).map_or("", String::as_str);
        let hides = |t: &TypeDef| {
            (t.span.start_byte..t.span.end_byte).contains(&at)
                // Not the plain `Box` beside a `Box<Thing>`.
                && rules::type_source(src, t)
                    .split_once(t.name.as_str())
                    .is_some_and(|(_, rest)| rest.trim_start().starts_with('<'))
                && (f.generics.params.iter())
                    .any(|(n, ps)| *n == t.name && ps.iter().any(|p| p == name))
        };
        if f.types.iter().any(hides) {
            return None;
        }
        // As `cs_space` places a definition a diff removed.
        let last = f.generics.cs_spaces.last().filter(|_| at >= usize::MAX / 2);
        let at = last.map_or(at, |s| s.0);
        // What a namespace block, or the file, opens before its first member.
        let usings = |from: usize, to: usize| {
            let members = (f.types.iter().map(|t| t.span.start_byte))
                .chain(f.generics.cs_spaces.iter().map(|s| s.0))
                .filter(|s| (from..to).contains(s));
            let head = src.get(from..members.min().unwrap_or(to).min(src.len()));
            opened(head.unwrap_or(""), cands)
        };
        let mut blocks: Vec<(String, usize, usize)> = Vec::new();
        for (from, to, ns) in &f.generics.cs_spaces {
            if (*from..*to).contains(&at) {
                let outer = blocks.last().map_or(String::new(), |b| format!("{}.", b.0));
                let open = src
                    .get(*from..)
                    .and_then(|s| s.find(['{', ';']))
                    .unwrap_or(0);
                blocks.push((format!("{outer}{ns}"), from + open + 1, *to));
            }
        }
        let scope = self.type_scope(f, LangId::CSharp, at);
        let mut ns = scope.as_str();
        // The global namespace is asked last: its types are seen only in their project.
        while ns != GLOBAL {
            if let Some(k) = cands.iter().find(|k| *k == ns) {
                return Some(k.clone());
            }
            if let Some((_, from, to)) = blocks.iter().find(|b| b.0 == ns) {
                let inside = usings(*from, *to);
                if !inside.is_empty() {
                    return one(inside);
                }
            }
            match ns.rsplit_once('.') {
                Some((outer, _)) => ns = outer,
                None => break,
            }
        }
        if cands.iter().any(|k| k == GLOBAL) {
            let project = self.cs_project(&f.path);
            let here = (self.named_types.get(&fold_case(name)).into_iter())
                .flat_map(|e| &e.entries)
                .any(|(p, _, home, _)| {
                    home.as_deref() == Some(GLOBAL) && self.cs_project(p) == project
                });
            // Another project's is seen only where that project is referenced, and a
            // `global using` of this one may open another namespace.
            return here.then(|| GLOBAL.to_string());
        }
        one(usings(0, src.len()))
    }

    /// The directory of the C# project file nearest above `path`.
    fn cs_project<'p>(&self, path: &'p Path) -> Option<&'p Path> {
        let dirs = self.cs_projects.get_or_init(|| {
            (find_candidate_files(&self.root, "<Project", &["csproj"], usize::MAX))
                .map_or_else(|_| Vec::new(), |scan| scan.files)
                .iter()
                .filter_map(|p| p.parent().map(Path::to_path_buf))
                .collect()
        });
        path.ancestors().skip(1).find(|d| dirs.contains(*d))
    }

    /// `resolved`, the type the text `raw` of `facts`' file names, pinned to its twin when the
    /// repo has several of its name (unchanged otherwise, or when already qualified).
    pub(super) fn pin(
        &self,
        facts: &FileFacts,
        raw: &str,
        resolved: String,
        at: Option<usize>,
    ) -> String {
        if resolved.is_empty() || !resolved.chars().all(is_ident_dollar) {
            return resolved;
        }
        if names::code_lang(facts.lang) == LangId::Java
            && self.java_elsewhere(facts, raw, &resolved, at)
        {
            return format!("{LIBRARY}.{resolved}");
        }
        if self.php_elsewhere(facts, raw, &resolved) {
            return format!("{LIBRARY}.{resolved}");
        }
        // The file imports another class of this name: the later checks go by it.
        if raw.contains('\\')
            && let Some(home) = self.php_home(facts, raw, &resolved)
            && (self.php_home(facts, &resolved, &resolved)).is_some_and(|h| h != home)
        {
            return format!("{home}.{resolved}");
        }
        let Some(cands) = self.twin_homes(&resolved, Some(facts)) else {
            return resolved;
        };
        let (qual, local) = written_parts(facts, raw, &resolved);
        let key = self
            .decide_home(facts, qual.as_deref(), &local, &resolved, &cands, at)
            .unwrap_or_else(|| UNDECIDED.to_string());
        format!("{key}.{resolved}")
    }

    /// PHP: whether `raw` writes a class `name` of a namespace where the repository has none.
    pub(super) fn php_elsewhere(&self, facts: &FileFacts, raw: &str, name: &str) -> bool {
        facts.lang == LangId::Php
            && self.php_home(facts, raw, name).is_some_and(|home| {
                let homes: Vec<String> = (self.named_types.get(&fold_case(name)).into_iter())
                    .flat_map(|e| &e.entries)
                    .filter(|(.., lang)| *lang == LangId::Php)
                    .filter_map(|(p, j, ..)| self.type_home(p, *j))
                    .collect();
                !homes.is_empty() && !homes.iter().any(|h| h.eq_ignore_ascii_case(&home))
            })
    }

    /// PHP: the namespace, dotted, of the class `name` as `raw` writes it: `\V\X`, `Models\X`, or
    /// an imported `X`; `None` for a bare name nothing imports.
    fn php_home(&self, facts: &FileFacts, raw: &str, name: &str) -> Option<String> {
        let import = |n: &str| (facts.imports.iter()).find(|i| i.local_name == n);
        let tok = raw
            .split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '\\')))
            .find(|t| match t.rsplit_once('\\') {
                Some((_, last)) => last == name,
                None => import(t).map_or(*t == name, |i| i.original_name == name),
            })?;
        let full = match tok.split_once('\\') {
            None => import(tok)?.module_path.clone(),
            Some(("", rest)) => rest.to_string(),
            Some((head, rest)) => match import(head) {
                Some(i) => format!("{}\\{rest}", i.module_path),
                None => {
                    let src = self.sources.get(&facts.path)?;
                    let below = if head == "namespace" { rest } else { tok };
                    format!("{}\\{below}", source_package(src).unwrap_or_default())
                }
            },
        };
        let full = dotted(full.trim_start_matches('\\'));
        Some((full.rsplit_once('.')).map_or(GLOBAL.to_string(), |(ns, _)| ns.to_string()))
    }

    /// The rules' pin ([`rules::Only::pin`]) of the type name `tok` (`T`, `Outer.T`, `a.b.T`)
    /// that `facts`' file writes at byte `at`: `T@home` for a twin or a type named like a wrapper
    /// the rules' type functions see through, `T@_lib` / `T@_any` for another package's or an
    /// undecided one, the bare name for a qualified one; `None` when it stays as written.
    pub(super) fn rule_pin(&self, facts: &FileFacts, tok: &str, at: usize) -> Option<String> {
        let name = tok.rsplit(['.', ':']).next()?;
        // The JDK's, whatever `Entry` the repository has.
        let jdk = facts.lang == LangId::Java
            && (tok == "Map.Entry" || tok == "java.util.Map.Entry")
            && !self.named_types.contains_key("map");
        if jdk || self.cs_qualified_outside(facts, tok, name, at) {
            return Some(format!("{name}@{}", rules::LIB));
        }
        let pinned = self.pin(facts, tok, name.to_string(), Some(at));
        let home = match pinned.rsplit_once('.') {
            Some((LIBRARY, n)) => return Some(format!("{n}@{}", rules::LIB)),
            Some((UNDECIDED, n)) => return Some(format!("{n}@{}", rules::ANY)),
            Some((home, _)) => Some(home),
            None => None,
        };
        match home {
            Some(home) => Some(format!("{name}@{home}")),
            None if rules::is_wrapper(name) => {
                let (p, j, ..) = self.named_types.get(&fold_case(name))?.entries.first()?;
                self.type_home(p, *j).map(|h| format!("{name}@{h}"))
            }
            None => (tok != name).then(|| name.to_string()),
        }
    }

    /// C# §7.8.2: `tok` is `name` qualified by neither a home of a repository type `name` nor a
    /// repository type, which may inherit a nested one: a type from outside.
    fn cs_qualified_outside(&self, facts: &FileFacts, tok: &str, name: &str, at: usize) -> bool {
        let (Some(q), _) = written_parts(facts, tok, name) else {
            return false;
        };
        if facts.lang != LangId::CSharp {
            return false;
        }
        let types = |n: &str| self.named_types.get(&fold_case(n)).map(|e| &e.entries);
        let homes: Vec<String> = (types(name).into_iter().flatten())
            .filter_map(|(p, j, ..)| self.type_home(p, *j))
            .collect();
        let last = q.rsplit(['.', ':']).next().unwrap_or(&q);
        // A VB.NET project's root namespace is in its `.vbproj`, not in the sources.
        let vb = (types(name).into_iter().flatten()).any(|e| e.3 == LangId::VisualBasic);
        !vb && types(last).is_none_or(|e| e.is_empty())
            && (self.decide_home(facts, Some(&q), name, name, &homes, Some(at))).is_none()
            // More than one home fits: not decided, not outside.
            && !homes.iter().any(|h| h.rsplit('.').next() == Some(last))
    }

    /// The type `tr` of `facts`' file names, as [`qualified_type`] reads it, pinned.
    pub(super) fn pinned_type(&self, facts: &FileFacts, tr: &TypeRef, at: Option<usize>) -> String {
        let written = tr.effective_type();
        if written.contains(UNION) {
            let names = written.split(UNION);
            let names: Vec<String> = names.map(|n| resolve_import_alias(facts, n)).collect();
            return names.join(UNION);
        }
        self.pin(facts, &tr.raw, qualified_type(facts, tr), at)
    }

    /// A type name the file writes, through its import alias, pinned.
    pub(super) fn pinned_name(&self, facts: &FileFacts, name: &str) -> String {
        self.pin(facts, name, resolve_import_alias(facts, name), None)
    }

    /// Whether `f` may declare members of the twin `pin` of `owner`: it declares no type of
    /// that name (members apart from their type), or one of that home.
    pub(super) fn may_declare(&self, f: &FileFacts, owner: &str, pin: &str) -> bool {
        let ci = f.lang.is_case_insensitive();
        let mut named = f
            .types
            .iter()
            .enumerate()
            .filter(|(_, t)| eq_name(&t.name, owner, ci))
            .peekable();
        named.peek().is_none()
            || self.in_package(&f.path, pin)
            || named.any(|(i, _)| self.type_home(&f.path, i).is_some_and(|h| h == pin))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn session_index_matches_a_scan() {
        let root = std::env::temp_dir().join(format!("haluz-twins-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (a, b) = (root.join("a/One.cs"), root.join("b/Two.cs"));
        for (p, src) in [
            (&a, "class A { void Save() {} void save() {} }"),
            (&b, "class B : A { void Save() {} }"),
        ] {
            let _ = std::fs::create_dir_all(p.parent().unwrap_or(&root));
            let _ = std::fs::write(p, src);
        }
        let mut s = QuerySession::new(root.clone());
        s.load_files_parallel(&[a, b]);
        let got: Vec<_> = (s.named_members("Save"))
            .map(|(f, d)| (f.path.clone(), d.span))
            .collect();
        let want: Vec<_> = (s.files.values())
            .flat_map(|f| f.symbols.iter().map(move |d| (f, d)))
            .filter(|(_, d)| fold_case(&d.name) == "save")
            .map(|(f, d)| (f.path.clone(), d.span))
            .collect();
        assert_eq!(got.len(), 3);
        assert_eq!(got, want);
        assert_eq!(s.named_type_defs("A").len(), 1);
        let _ = std::fs::remove_dir_all(&root);
    }
}
