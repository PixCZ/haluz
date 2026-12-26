//! The query session's own work: budgets, loading and indexing files, and finding the files
//! that may hold a name.

use super::sql::{CHANGE_RANK, sql_change};
use super::*;
use std::cmp::Reverse;
use std::collections::hash_map::Entry;
use std::ffi::OsString;

/// Go: the standard library's top-level packages, which a path without a go.mod to tell may
/// name as a GOPATH-style tail of the root does (`net/http`, `http/`).
const GO_STD: &[&str] = &[
    "archive",
    "bufio",
    "builtin",
    "bytes",
    "cmp",
    "compress",
    "container",
    "context",
    "crypto",
    "database",
    "debug",
    "embed",
    "encoding",
    "errors",
    "expvar",
    "flag",
    "fmt",
    "go",
    "hash",
    "html",
    "image",
    "index",
    "internal",
    "io",
    "iter",
    "log",
    "maps",
    "math",
    "mime",
    "net",
    "os",
    "path",
    "plugin",
    "reflect",
    "regexp",
    "runtime",
    "slices",
    "sort",
    "strconv",
    "strings",
    "structs",
    "sync",
    "syscall",
    "testing",
    "text",
    "time",
    "unicode",
    "unique",
    "unsafe",
    "uuid",
    "vendor",
    "weak",
];

/// The pin of each type name by file, start of the innermost type around it, and name.
type PinMemo = HashMap<(usize, Option<(usize, bool)>, Option<usize>, String), Option<String>>;

/// A call the rules answer: its file and index among its calls, the label and the reason.
pub(super) type RuleRow = (PathBuf, usize, Confidence, String);
/// Calls by file and line, or by file and index among its calls.
pub(super) type Places = Vec<(PathBuf, usize)>;

/// A type text of the rules without its homes: `Map<Id@a.b, Node@a>` is `Map<Id, Node>`.
fn unpinned(t: &str) -> String {
    let mut parts = t.split('@');
    let first = parts.next().unwrap_or("").to_string();
    parts.fold(first, |out, p| {
        out + &p[p.find(['<', '>', ',', '[']).unwrap_or(p.len())..]
    })
}

/// What tells one asked expression of a session from another.
// shortcut: a 64-bit hash, as `receiver_memo` has it, with the same odds of a collision.
fn rule_type_key(path: &Path, site: &CallSite, recv: &ReceiverExpr) -> u64 {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    (path, site.byte_offset, site.enclosing_symbol).hash(&mut h);
    (&site.enclosing_type, &site.callee_name, recv).hash(&mut h);
    h.finish()
}

/// The specifier `from` imports the module file `to` by.
fn relative_module(from: &Path, to: &Path) -> String {
    let dir: Vec<_> = from
        .parent()
        .map_or_else(Vec::new, |d| d.components().collect());
    let to: Vec<_> = to.components().collect();
    let same = dir.iter().zip(&to).take_while(|(a, b)| a == b).count();
    let up = "../".repeat(dir.len() - same);
    let down: Vec<_> = to[same..]
        .iter()
        .map(|c| c.as_os_str().to_string_lossy())
        .collect();
    format!("./{up}{}", down.join("/").trim_end_matches(".ts"))
}

/// A walk's source files by parent directory, and the directories by their last segment: a
/// package import asks for the directories ending in a path, once per type name a file writes,
/// and a large tree has thousands of directories.
#[derive(Default)]
pub(super) struct DirIndex {
    by_dir: HashMap<PathBuf, Vec<PathBuf>>,
    by_leaf: HashMap<OsString, Vec<PathBuf>>,
}

impl DirIndex {
    pub(super) fn clear(&mut self) {
        self.by_dir.clear();
        self.by_leaf.clear();
    }

    pub(super) fn push(&mut self, file: &Path) {
        let Some(dir) = file.parent() else {
            return;
        };
        match self.by_dir.entry(dir.to_path_buf()) {
            Entry::Occupied(mut e) => e.get_mut().push(file.to_path_buf()),
            Entry::Vacant(e) => {
                if let Some(leaf) = dir.file_name() {
                    let dirs = self.by_leaf.entry(leaf.to_os_string()).or_default();
                    dirs.push(dir.to_path_buf());
                }
                e.insert(vec![file.to_path_buf()]);
            }
        }
    }

    pub(super) fn get(&self, dir: &Path) -> Option<&Vec<PathBuf>> {
        self.by_dir.get(dir)
    }

    /// The files of the directories whose path ends with `suffix`; every file for an empty one
    /// (an import of the root package names no directory).
    pub(super) fn ending_with(&self, suffix: &Path) -> Vec<PathBuf> {
        if suffix.as_os_str().is_empty() {
            return self.by_dir.values().flatten().cloned().collect();
        }
        let dirs = suffix.file_name().and_then(|leaf| self.by_leaf.get(leaf));
        (dirs.into_iter().flatten())
            .filter(|d| d.ends_with(suffix))
            .filter_map(|d| self.by_dir.get(d))
            .flatten()
            .cloned()
            .collect()
    }
}

/// Go: the package a query's owner names.
pub(super) struct GoPkg {
    /// Its own files that write the name; an external test package (`package x_test`) in the
    /// same directory is another package.
    own: HashSet<PathBuf>,
    /// The files that can name its members, each with the names it writes the package by; the
    /// empty one where a member is written bare.
    pub(super) quals: HashMap<PathBuf, Vec<String>>,
}

impl GoPkg {
    /// Whether the type text `t` written in `path` names the package's `name`.
    pub(super) fn writes(&self, path: &Path, t: &str, name: &str) -> bool {
        let quals = self.quals.get(path).map_or(&[][..], Vec::as_slice);
        t.split(|c: char| !(is_ident_dollar(c) || c == '.'))
            .map(|w| w.trim_start_matches('.'))
            .map(|w| w.rsplit_once('.').unwrap_or(("", w)))
            .any(|(q, n)| n == name && quals.iter().any(|x| x == q))
    }

    pub(super) fn declares_in(&self, path: &Path) -> bool {
        self.own.contains(path)
    }

    pub(super) fn files(&self) -> Vec<PathBuf> {
        let mut files: Vec<PathBuf> = self.quals.keys().cloned().collect();
        files.sort_unstable();
        files
    }
}

impl QuerySession {
    pub(super) fn new(root: PathBuf) -> Self {
        let all = all_extensions();
        crate::vfs::set_query_root(&root);
        Self {
            scan_cache: (!scan_cached(&root, &all)).then(|| open_scan_cache(&root, &all)),
            root,
            files: BTreeMap::new(),
            sources: HashMap::new(),
            ident_search_cache: HashMap::new(),
            return_type_cache: HashMap::new(),
            field_type_cache: HashMap::new(),
            extra_walks_remaining: 0,
            focus: None,
            files_by_name: HashMap::new(),
            files_by_dir: DirIndex::default(),
            truncated_files: 0,
            naming: (Vec::new(), false),
            prefer_path: None,
            only_home: false,
            phrase_missed: false,
            declaring_scanned: HashSet::new(),
            overload_misses: KEEP_OVERLOAD_MISSES.with(Cell::get).then(Vec::new),
            receiver_memo: HashMap::new(),
            blind_hits: 0,
            depth_cutoffs: 0,
            resolve_budget: MAX_RESOLVE_STEPS,
            warming: false,
            origins: HashMap::new(),
            rule_args: HashMap::new(),
            holder_crates: HashMap::new(),
            own_heads: HashMap::new(),
            npm_dirs: HashMap::new(),
            ts_binds: HashMap::new(),
            ts_packages: None,
            go_tree: None,
            go_pkg: None,
            related: None,
            dart_uris: HashMap::new(),
            named_types: HashMap::new(),
            type_aliases: HashMap::new(),
            cs_projects: OnceCell::new(),
            units: OnceCell::new(),
            java_supers: Default::default(),
            members: HashMap::new(),
            rule_scan: None,
            rule_types: HashMap::new(),
            rules_cut: false,
            subtypes_cut: false,
            rules_unjudged: false,
        }
    }

    /// Whether a resolution `depth` levels down must stop; counts the stop (`depth_cutoffs`).
    pub(super) fn too_deep(&mut self, depth: u8) -> bool {
        let deep = depth > MAX_RESOLVE_DEPTH;
        self.depth_cutoffs += usize::from(deep);
        deep
    }

    /// The note an answer carries when `resolve_budget` ran out: some receivers stayed unresolved.
    /// Also says when the receiver rules stopped at their round or file limit.
    pub(super) fn resolve_budget_note(&self) -> Option<String> {
        let notes: Vec<&str> = [
            (self.resolve_budget == 0).then_some(
                "type resolution stopped at its step limit; some calls may be unresolved",
            ),
            self.rules_cut.then_some(
                "receiver rules stopped at a limit; some calls through aliases may be missing",
            ),
            (self.subtypes_cut)
                .then_some("indirect subtypes stopped at a limit; ask for one listed last"),
        ]
        .into_iter()
        .flatten()
        .collect();
        (!notes.is_empty()).then(|| notes.join("; "))
    }

    pub(super) fn note_truncated(&mut self, skipped: usize) {
        self.truncated_files = self.truncated_files.max(skipped);
    }

    /// Fills `files_by_name` / `files_by_dir` from a walk's source files.
    pub(super) fn index_source_files(&mut self, files: Vec<PathBuf>) {
        for p in files {
            self.files_by_dir.push(&p);
            if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
                self.files_by_name
                    .entry(flat_name(stem))
                    .or_default()
                    .push(p);
            }
        }
    }

    pub(super) fn load_files_parallel(&mut self, paths: &[PathBuf]) {
        let missing: Vec<PathBuf> = paths
            .iter()
            .filter(|p| !self.files.contains_key(*p))
            .cloned()
            .collect();
        if missing.is_empty() {
            return;
        }
        let mut templates = Vec::new();
        let mut new_types: HashSet<String> = HashSet::new();
        for (path, content, mut facts) in parse_files_parallel(&missing, self.focus.as_deref()) {
            add_removed_defs(&path, &mut facts);
            new_types.extend(facts.types.iter().map(|t| t.name.clone()));
            if facts.lang == LangId::Html && !crate::lang::web::is_component(&path) {
                templates.push(path.clone());
            }
            self.sources.insert(path.clone(), content);
            self.files.insert(path.clone(), facts);
            self.index_types(&path);
        }
        self.bind_templates(&templates);
        // A receiver left unresolved may resolve with the new files' declarations.
        self.receiver_memo.clear();
        // So may a Rust import's crate: a holder loaded now names it (`names_repo_type`), only
        // one declaring the imported type, so the other answers stand.
        self.holder_crates
            .retain(|(orig, _), _| !new_types.contains(orig));
        let files = &self.files;
        self.origins.retain(|(p, name), hit| {
            let Some(f) = files.get(p).filter(|f| f.lang == LangId::Rust) else {
                return true;
            };
            *hit != Some(false)
                || (f.imports.iter())
                    .find(|i| i.local_name == *name && i.original_name != "*")
                    .is_some_and(|i| !new_types.contains(&i.original_name))
        });
    }

    /// An external Angular template belongs to the classes whose `@Component` names it in
    /// `templateUrl` (`GfXRayPageComponent` of `x-ray-page.component.html`), not to the class its
    /// file name suggests, which the extractor bound it to. Owners come from the loaded `.ts`
    /// files and the template's sibling `.ts` files, read directly; with none, the guess stays.
    pub(super) fn bind_templates(&mut self, templates: &[PathBuf]) {
        if templates.is_empty() {
            return;
        }
        let mut named: Vec<(PathBuf, String, PathBuf)> = (self.sources.iter())
            .filter(|(p, _)| p.extension().is_some_and(|e| e == "ts"))
            .flat_map(|(p, src)| {
                template_urls(p, src)
                    .into_iter()
                    .map(|(t, c)| (t, c, p.clone()))
            })
            .collect();
        for t in templates {
            for ts in crate::lang::web::template_siblings(t) {
                if !self.sources.contains_key(&ts)
                    && let Some(b) =
                        crate::vfs::read_file_capped(&ts, crate::search::MAX_FILE_BYTES)
                    && let Ok(src) = String::from_utf8(b)
                {
                    named.extend(
                        (template_urls(&ts, &src).into_iter()).map(|(t, c)| (t, c, ts.clone())),
                    );
                }
            }
            let mut owners: Vec<String> = Vec::new();
            let mut homes: Vec<Import> = Vec::new();
            for (_, c, home) in named.iter().filter(|(p, ..)| p == t) {
                if !owners.contains(c) {
                    owners.push(c.clone());
                    homes.push(Import::new(c.clone(), c.clone(), relative_module(t, home)));
                }
            }
            let (Some(first), Some(facts)) = (owners.first(), self.files.get_mut(t)) else {
                continue;
            };
            // Its names are the class's members: the rules find the class as they find an import.
            facts.imports.extend(homes);
            let guess = crate::lang::web::template_class_guess(t);
            for c in facts.calls.iter_mut().chain(facts.method_refs.iter_mut()) {
                if c.enclosing_type.as_deref() == Some(&guess) {
                    c.enclosing_type = Some(first.clone());
                }
            }
            for s in &mut facts.symbols {
                if s.owner_type.as_deref() == Some(&guess) {
                    s.owner_type = Some(first.clone());
                }
            }
            // A template several components share is each one's: its uses fit every owner.
            let bound: Vec<CallSite> = (facts.calls.iter())
                .filter(|c| c.enclosing_type.as_ref() == Some(first))
                .cloned()
                .collect();
            for other in &owners[1..] {
                facts.calls.extend(bound.iter().cloned().map(|c| CallSite {
                    enclosing_type: Some(other.clone()),
                    ..c
                }));
            }
        }
    }

    /// Sets the name parsing trims facts to (`None`: keep all). Files trimmed for another name
    /// (`Scan Finding` queries) lack facts this one needs, so they are parsed again.
    pub(super) fn set_focus(&mut self, name: Option<&str>) {
        let stale = self
            .focus
            .as_deref()
            .is_some_and(|old| name.is_none_or(|new| !eq_ignore_case(old, new)));
        if stale {
            self.files.clear();
            self.sources.clear();
            self.named_types.clear();
            self.type_aliases.clear();
            self.members.clear();
            self.rule_types.clear();
            self.receiver_memo.clear();
        }
        self.focus = name.map(str::to_string);
    }

    pub(super) fn search_ident(
        &mut self,
        ident: &str,
        max_files: usize,
    ) -> Result<CandidateScan, String> {
        if let Some((cached_max, cached_paths, cached_total)) = self.ident_search_cache.get(ident)
            && (*cached_max >= max_files || cached_paths.len() < *cached_max)
        {
            let mut res = cached_paths.clone();
            res.truncate(max_files);
            return Ok(CandidateScan {
                files: res,
                total_matched: *cached_total,
            });
        }
        let exts = all_extensions();
        let mut pat = ident_boundary_pattern(ident);
        // `.btn { &-primary {} &__icon {} }` defines `btn-primary` / `btn__icon` without the text.
        let nestable = ident.contains('-') || ident.contains("__");
        for (at, _) in ident
            .match_indices(['-', '_'])
            .filter(|&(at, _)| nestable && at > 0)
        {
            let suffix = &ident[at..];
            if suffix.bytes().any(|b| b.is_ascii_alphanumeric()) {
                pat.push_str(&format!(
                    "|(?-u)&{}(?:$|[^A-Za-z0-9_-])",
                    regex_escape(suffix)
                ));
            }
        }
        let mut scan = find_candidate_files(&self.root, &pat, &exts, max_files)?;
        // A file that lost its definition of `ident` may no longer mention it.
        REMOVED_DEFS.with_borrow(|all| {
            for (path, gone) in all {
                let defines = gone.symbols.iter().any(|s| s.name == ident)
                    || (gone.types.iter())
                        .any(|t| t.name == ident || t.fields.iter().any(|f| f.name == ident));
                if defines && !scan.files.contains(path) {
                    scan.files.push(path.clone());
                }
            }
        });
        self.ident_search_cache.insert(
            ident.to_string(),
            (max_files, scan.files.clone(), scan.total_matched),
        );
        Ok(scan)
    }

    /// Files that may declare `ty` as seen from `from`, found without a content walk: named
    /// after it, else what an import of `from` points to (`import { Repo } from './data'`,
    /// `from app.models import Repo`, Go/Java/Kotlin package directories, Rust modules).
    /// shortcut: a C# type in a file named otherwise stays unresolved (namespaces do not map to
    /// paths); a content walk would find it but doubles large-repo queries.
    pub(super) fn files_for_type(&self, ty: &str, from: &FileFacts) -> Vec<PathBuf> {
        let named = self.files_named(ty);
        if !named.is_empty() {
            return named;
        }
        // Lombok's `PostBuilder` lives in `Post`'s file.
        if let Some(base) = ty
            .strip_suffix("BuilderImpl")
            .or_else(|| ty.strip_suffix("Builder"))
            .filter(|b| starts_uppercase(b))
        {
            let named = self.files_named(base);
            if !named.is_empty() {
                return named;
            }
        }
        let mut out = Vec::new();
        let ty = ty.split('<').next().unwrap_or(ty);
        let (qual, base) = match ty.rsplit_once(['.', ':']) {
            Some((q, b)) => (Some(q.trim_end_matches(':')), b),
            None => (None, ty),
        };
        for imp in &from.imports {
            if imp.local_name == base || qual.is_some_and(|q| imp.local_name == q) {
                out.extend(self.import_files(&from.path, from.lang, imp));
            }
        }
        // Go: an unqualified type lives in the same package, i.e. directory.
        if from.lang == LangId::Go
            && qual.is_none()
            && let Some(same) = from.path.parent().and_then(|d| self.files_by_dir.get(d))
        {
            out.extend(same.iter().cloned());
        }
        out.sort();
        out.dedup();
        out.truncate(MAX_HELPER_FILES);
        out
    }

    /// Whether a receiver-less call of `name` in `facts`' file means another function than the
    /// one in `home`: one the file defines itself, or one it imports from a file mapped elsewhere.
    pub(super) fn calls_own_free_function(
        &self,
        facts: &FileFacts,
        name: &str,
        home: &Path,
    ) -> bool {
        if !facts.lang.own_function_shadows() {
            return false;
        }
        // Go: a bare call names its own package (directory), short of a dot import.
        if facts.lang == LangId::Go
            && facts.path.parent() != home.parent()
            && !self
                .sources
                .get(&facts.path)
                .is_some_and(|s| s.contains(". \""))
        {
            return true;
        }
        facts
            .symbols
            .iter()
            .any(|s| s.name == name && s.owner_type.is_none() && s.kind == SymbolKind::Function)
            || facts.imports.iter().any(|imp| {
                imp.local_name == name && {
                    let files = self.import_files(&facts.path, facts.lang, imp);
                    !files.is_empty() && !files.iter().any(|f| f == home)
                }
            })
    }

    /// Source files an import refers to; empty when its module does not map to a path.
    pub(super) fn import_files(&self, from: &Path, lang: LangId, imp: &Import) -> Vec<PathBuf> {
        let module = imp.module_path.trim_matches(['"', '\'', '`']);
        let by_suffix = |segs: &[&str], init: &str| -> Vec<PathBuf> {
            let Some(last) = segs.last() else {
                return Vec::new();
            };
            let suffix: PathBuf = segs.iter().collect();
            let package = suffix.join(init);
            [flat_name(last), flat_name(init)]
                .iter()
                .filter_map(|k| self.files_by_name.get(k))
                .flatten()
                .filter(|p| {
                    let bare = p.with_extension("");
                    bare.ends_with(&suffix) || bare.ends_with(&package)
                })
                .cloned()
                .collect()
        };
        // The longest directory suffix that exists: Go import paths carry a module prefix
        // (`github.com/acme/app/service`) the checkout does not. Two segments at least, so an
        // external `java.util` or `net/http` does not match every `util/` or `http/` directory.
        let in_dir = |segs: &[&str]| -> Vec<PathBuf> {
            let segs: Vec<&str> = segs.iter().copied().filter(|s| !s.is_empty()).collect();
            (segs.len().min(2)..=segs.len())
                .rev()
                .map(|k| segs[segs.len() - k..].iter().collect::<PathBuf>())
                .map(|suffix| self.files_by_dir.ending_with(&suffix))
                .find(|fs| !fs.is_empty())
                .unwrap_or_default()
        };
        match lang {
            LangId::TypeScript | LangId::JavaScript if module.starts_with('.') => {
                let target = join_relative(from, module);
                // ESM TypeScript imports `./repo.js` for `repo.ts`.
                let bare = match target.extension().and_then(|e| e.to_str()) {
                    Some("js" | "ts" | "tsx" | "jsx" | "mjs" | "cjs" | "mts" | "cts") => {
                        target.with_extension("")
                    }
                    _ => target,
                };
                let Some(stem) = bare.file_name().and_then(|s| s.to_str()) else {
                    return Vec::new();
                };
                [flat_name(stem), "index".to_string()]
                    .iter()
                    .filter_map(|k| self.files_by_name.get(k))
                    .flatten()
                    .filter(|p| p.with_extension("") == bare || p.parent() == Some(bare.as_path()))
                    .cloned()
                    .collect()
            }
            LangId::Python => {
                let segs: Vec<&str> = module.split('.').filter(|s| !s.is_empty()).collect();
                let mut files = by_suffix(&segs, "__init__");
                // `from app import models`: the imported name may be the module itself.
                let mut with_name = segs.clone();
                with_name.push(&imp.original_name);
                files.extend(by_suffix(&with_name, "__init__"));
                // `from ..conf import X`: one directory up per dot after the first, not any `conf`.
                let dots = module.len() - module.trim_start_matches('.').len();
                if let Some(up) = (dots.checked_sub(1)).and_then(|n| from.ancestors().nth(n + 1)) {
                    let at = up.join(segs.iter().collect::<PathBuf>());
                    let named = at.join(&imp.original_name);
                    files.retain(|p| {
                        let bare = match p.file_stem() {
                            Some(s) if s == "__init__" => p.parent().map(Path::to_path_buf),
                            _ => Some(p.with_extension("")),
                        };
                        bare.is_some_and(|b| b == at || b == named)
                    });
                }
                files
            }
            LangId::Rust => {
                let segs: Vec<&str> = module
                    .split("::")
                    .filter(|s| !matches!(*s, "" | "crate" | "self" | "super"))
                    .collect();
                // `use crate::store::Repo`: the module is `store`.
                match segs.split_last() {
                    Some((_, module_segs)) if !module_segs.is_empty() => {
                        by_suffix(module_segs, "mod")
                    }
                    _ => Vec::new(),
                }
            }
            LangId::Go => in_dir(&module.split('/').collect::<Vec<_>>()),
            LangId::Java | LangId::Kotlin | LangId::Scala => {
                let segs: Vec<&str> = module.split('.').collect();
                // `com.acme.data.Repo`: the package directory `acme/data`.
                segs.split_last()
                    .map_or_else(Vec::new, |(_, pkg)| in_dir(pkg))
            }
            _ => Vec::new(),
        }
    }

    /// Source files named after `ty` (`Repo.java`, `repo.ts`, `repo_service.go` for
    /// `RepoService`): the usual home of its definition, found without reading file contents.
    /// Whether `path` is in the package/module `pkg`: by directory name, or (Go) by its `package`
    /// clause, since the checkout folder of a library root rarely carries the package name.
    pub(super) fn in_package(&self, path: &Path, pkg: &str) -> bool {
        in_module(path, pkg)
            || self.sources.get(path).is_some_and(|src| {
                src.lines()
                    .take(60)
                    .any(|l| l.strip_prefix("package ").is_some_and(|n| n.trim() == pkg))
            })
    }

    /// The query picks one of several same-named `owner` types: `com.acme.svc.UserService.find`
    /// by its package qualifier, `svc/UserService.java UserService.find` by the file it names.
    pub(super) fn twins(&self, raw_query: &str, owner: &str, symbol: &str) -> Option<Twins> {
        let all = self.twin_homes(owner, None)?;
        let last = raw_query.split_whitespace().last().unwrap_or_default();
        let last = last.split('(').next().unwrap_or_default();
        let qualifier = last
            .strip_suffix(symbol)
            .and_then(|q| q.strip_suffix('.'))
            .and_then(|q| q.strip_suffix(owner))
            .and_then(|q| q.strip_suffix('.').or_else(|| q.strip_suffix("::")))
            .filter(|q| !q.is_empty());
        let meant = match qualifier {
            Some(q) => twins::match_ns(q, &all),
            None => self
                .prefer_path
                .as_ref()
                .and_then(|p| self.owner_home(p, owner, None)),
        }?;
        Some(Twins {
            owner: owner.to_string(),
            meant,
            all,
        })
    }

    /// Java: every def owned by `ty` is a nested `Outer.ty` (no Lombok builder), and the calling
    /// file names `ty` but never `Outer`: its `ty` is another, same-named type.
    // shortcut: a subclass of a subclass of `Outer` sees `ty` too; read supertypes if that shows up.
    pub(super) fn hidden_nested_owner(
        &self,
        facts: &FileFacts,
        defs: &[MatchedDef],
        ty: &str,
    ) -> bool {
        let path = facts.path.as_path();
        if facts.lang != LangId::Java {
            return false;
        }
        let Some(src) = self.sources.get(path) else {
            return false;
        };
        // A type the file never names reached it through a call or callback, typed elsewhere.
        if !has_word(src, ty) {
            return false;
        }
        let mut owned = defs
            .iter()
            .filter(|d| d.def.owner_type.as_deref() == Some(ty))
            .peekable();
        owned.peek().is_some()
            && owned.all(|d| {
                d.path != path
                    && !d.def.signature.ends_with("// lombok")
                    && self.files.get(&d.path).is_some_and(|f| {
                        lexical_outers(f, ty)
                            .first()
                            .is_some_and(|outer| !has_word(src, outer))
                    })
            })
    }

    pub(super) fn files_named(&self, ty: &str) -> Vec<PathBuf> {
        let ty = ty.split('<').next().unwrap_or(ty);
        let base = ty.rsplit(['.', ':']).next().unwrap_or(ty);
        let mut files = self
            .files_by_name
            .get(&flat_name(base))
            .cloned()
            .unwrap_or_default();
        files.truncate(MAX_HELPER_FILES);
        files
    }

    pub(super) fn search_any_ident(
        &self,
        idents: &[String],
        max_files: usize,
    ) -> Result<CandidateScan, String> {
        let exts = all_extensions();
        let alts: Vec<String> = idents.iter().map(|s| ident_boundary_pattern(s)).collect();
        let pat = alts.join("|");
        find_candidate_files(&self.root, &pat, &exts, max_files)
    }

    /// True when every loaded declaration of `name` is a type that cannot be subclassed.
    pub(super) fn is_leaf_type(&self, name: &str) -> bool {
        let mut found = false;
        for (path, facts) in &self.files {
            let ci = facts.lang.is_case_insensitive();
            for td in facts.types.iter().filter(|td| eq_name(&td.name, name, ci)) {
                let src = self.sources.get(path).map_or("", String::as_str);
                if !type_is_leaf(facts.lang, src, td) {
                    return false;
                }
                found = true;
            }
        }
        found
    }

    pub(super) fn rel_path(&self, path: &Path) -> String {
        if let Ok(rel) = path.strip_prefix(&self.root) {
            // The root is a single file.
            let file = path.file_name().filter(|_| rel.as_os_str().is_empty());
            return slashed(file.map_or(rel, Path::new));
        }
        let canon = crate::vfs::canonicalize(&self.root).ok();
        slashed((canon.and_then(|r| path.strip_prefix(r).ok())).unwrap_or(path))
    }

    pub(super) fn match_at(
        &self,
        path: &Path,
        site: &CallSite,
        enclosing: String,
        confidence: Confidence,
        reason: impl Into<String>,
    ) -> MatchedCall {
        MatchedCall {
            path: path.to_path_buf(),
            line: site.line,
            enclosing,
            confidence,
            reason: reason.into(),
            snippet: self.call_snippet(path, site.byte_offset, site.line),
            sort_rank: 0,
            arity: None,
        }
    }

    pub(super) fn call_snippet(&self, path: &Path, byte_offset: usize, line: usize) -> String {
        self.sources.get(path).map_or_else(String::new, |src| {
            let s = line_snippet_at(src, byte_offset);
            if s.is_empty() {
                line_snippet_1based(src, line)
            } else {
                s
            }
        })
    }
}

/// Most rounds of declaration loading the receiver rules run before answering with what they
/// have; each round loads the files declaring the names the previous one looked up.
pub(super) const MAX_RULE_ROUNDS: usize = 8;
/// Most files the rules' rounds load in all (the owner's declarations come first).
pub(super) const MAX_RULE_FILES: usize = 2_000;
/// Rust: with more calls of the name than this in files loaded only for a declaration, those calls
/// load no further files (`new`: tens of thousands on Zed, 5 s a query).
const MAX_SIDE_CALLS: usize = 1_000;

/// `struct A`, `type A =`, `fn a`, `use x::B as A`, and impls for `A` (`impl<T> A<T>`,
/// `impl X for A`); `as_trait` also `impl A for X`, the implementors of a trait `A`.
/// Other languages: a declaration keyword before the name (Go methods `func (r T) a`), or with
/// `as_trait` any declaration line naming it (`class X extends A`, `class X : A`).
fn decl_pattern(names: &[String], as_trait: bool, rust: bool) -> String {
    let alt: Vec<String> = names.iter().map(|n| regex_escape(n)).collect();
    let alt = alt.join("|");
    if !rust {
        // A binding declares a name only where a value follows: `const Widget& w` uses one.
        let kw = "class|interface|struct|record|enum|trait|type|object|module|namespace|func|fun|def|\
                  function|fn|as|Class|Interface|Structure|Module|Enum|Function|Sub|Property|\
                  typedef";
        let bound = "const|let|var|using";
        return if as_trait {
            format!(
                r"(?m-u)^[^\n]*\b(?:class|interface|struct|record|extends|implements|Inherits|Implements|type)\b[^\n]*\b(?:{alt})\b"
            )
        } else {
            format!(
                r"(?m-u)\b(?:{kw})\s+(?:\([^)]*\)\s*)?(?:[\w.]+\s+)?(?:{alt})\b|\b(?:{bound})\s+(?:{alt})\s*[=:]"
            )
        };
    }
    let end = if as_trait {
        ""
    } else {
        r"\s*(?:<[^{;]*>)?\s*(?:\{|where\b|$)"
    };
    format!(
        r"(?m-u)\b(?:struct|enum|union|trait|type|fn|as)\s+(?:{alt})\b|\b(?:const|static)\s+(?:{alt})\s*:|\bimpl\s*(?:<[^>]*>\s*)?(?:[^{{;]*?\s+for\s+)?(?:&(?:'\w+\s+)?(?:mut\s+)?)?(?:[A-Za-z0-9_]+::)*(?:{alt})\b{end}"
    )
}

impl QuerySession {
    /// Calls of `owner.symbol` the receiver rules find in `lang`'s family, each with its index
    /// in its file's calls: in the files loaded already, then in rounds with the declarations
    /// of the names they looked up.
    pub(super) fn rule_calls(
        &mut self,
        owner: Option<&str>,
        symbol: &str,
        lang: LangId,
        only: rules::Only<'_>,
    ) -> (Vec<(usize, MatchedCall)>, Vec<MatchedCall>) {
        let (rows, unresolved) = self.rule_rows(owner, symbol, lang, only);
        let row = |(path, ci, confidence, reason): RuleRow| {
            let f = self.files.get(&path)?;
            // Go: a method value's index follows the calls'.
            let call =
                (f.calls.get(ci)).or_else(|| f.method_refs.get(ci.checked_sub(f.calls.len())?))?;
            Some((ci, self.call_row(f, call, confidence, reason)))
        };
        let unresolved = (unresolved.into_iter())
            .map(|(path, ci)| (path, ci, Confidence::Unresolved, UNKNOWN_RECEIVER.into()))
            .filter_map(|r| Some(row(r)?.1))
            .collect();
        (rows.into_iter().filter_map(row).collect(), unresolved)
    }

    pub(super) fn call_row(
        &self,
        f: &FileFacts,
        call: &CallSite,
        confidence: Confidence,
        reason: String,
    ) -> MatchedCall {
        let change = (self.sources.get(&f.path))
            .filter(|_| f.lang == LangId::Sql)
            .and_then(|src| sql_change(src, call.byte_offset));
        MatchedCall {
            sort_rank: change.map_or(0, |_| CHANGE_RANK),
            arity: (!call.args.iter().any(|a| matches!(a, ArgExpr::Named { .. })))
                .then_some(call.args.len()),
            ..self.match_at(
                &f.path,
                call,
                enclosing_label(f, call),
                confidence,
                change.map_or(reason, str::to_string),
            )
        }
    }

    /// The rules' rows for [`QuerySession::rule_calls`] or, with `only.asks`, the types
    /// asked for: rounds of solving and loading the files that
    /// declare what the rules looked up.
    fn rule_rows(
        &mut self,
        owner: Option<&str>,
        symbol: &str,
        lang: LangId,
        only: rules::Only<'_>,
    ) -> (Vec<RuleRow>, Places) {
        if lang.is_ts_js() {
            return self.ts_rows(owner, symbol, only);
        }
        let (fam, flags) = rules::family(lang);
        let ex: Vec<&'static str> = crate::lang::all_languages()
            .iter()
            .filter(|l| fam.contains(&l.id))
            .flat_map(|l| l.extensions.iter().copied())
            .collect();
        let in_family = |p: &PathBuf| {
            p.extension()
                .and_then(|x| x.to_str())
                .is_some_and(|x| ex.contains(&x))
        };
        let rust = lang == LangId::Rust;
        // The resolver judged the call sites in the files it loaded (the rules add nothing
        // elsewhere); the owner's declarations and impls carry its methods and traits. Each
        // family's pass (Rust's, then C++'s in a mixed repository) takes its own.
        let mut seeds: Vec<PathBuf> = Vec::new();
        if let Some(own) = self.rule_scan.as_ref().filter(|_| only.asks.is_none()) {
            let own: Vec<PathBuf> = own.iter().filter(|p| in_family(p)).cloned().collect();
            let pat = decl_pattern(&[owner.unwrap_or("").to_string()], true, rust);
            seeds.extend(filter_paths_matching(&own, &pat, MAX_SCAN_FILES).unwrap_or_default());
        }
        let root = self.root.clone();
        // The declaration scans of all runs and rounds read the family's files once.
        if !scan_cached(&root, &ex) {
            // The old one goes first: each puts back the cache it replaced.
            self.scan_cache = None;
            self.scan_cache = Some(open_scan_cache(&root, &ex));
        }
        if lang == LangId::Go {
            self.load_go_tree();
        }
        if seeds.len() > MAX_RULE_FILES {
            self.rules_cut = true;
            seeds.truncate(MAX_RULE_FILES);
        }
        self.load_files_parallel(&seeds);
        let (mut asked, mut asked_alias) = (HashSet::new(), HashSet::new());
        let mut tried: HashSet<PathBuf> = HashSet::new();
        let mut ctx_memo = HashMap::new();
        let mut loaded = seeds.len();
        let mut dart_seen = HashSet::new();
        let first: Option<HashSet<PathBuf>> =
            (rust && only.asks.is_none()).then(|| self.files.keys().cloned().collect());
        let mut settled = false;
        // Dart: a run that types receivers reads the asked files, what they see and what it
        // looks up, not every file the query loaded (generated ones hold thousands of members).
        let mut scope: Option<HashSet<PathBuf>> = (only.asks)
            .filter(|_| lang == LangId::Dart)
            .map(|a| a.iter().map(|(p, _)| p.clone()).collect());
        for round in 1.. {
            if lang == LangId::Dart {
                loaded += self.dart_closure(&mut dart_seen, scope.as_mut(), loaded);
            }
            let paths: Vec<PathBuf> = (self.files.iter())
                .filter(|(p, f)| {
                    fam.contains(&f.lang) && scope.as_ref().is_none_or(|s| s.contains(*p))
                })
                .map(|(p, _)| p.clone())
                .collect();
            // Past `MAX_SIDE_CALLS` only the first files' calls ask for declarations; the others
            // are judged once at the end, with what is loaded by then.
            let judged = first.as_ref().filter(|j| {
                let side = (self.files.iter())
                    .filter(|(p, f)| f.lang == LangId::Rust && !j.contains(*p))
                    .flat_map(|(_, f)| f.calls.iter().chain(&f.method_refs))
                    .filter(|c| c.callee_name == symbol);
                !settled && side.count() > MAX_SIDE_CALLS
            });
            let ctx = self.rule_file_ctx(&paths, &mut ctx_memo);
            let facts: Vec<(&FileFacts, &str)> = (paths.iter())
                .filter_map(|p| {
                    let src = self.sources.get(p).map_or("", String::as_str);
                    self.files.get(p).map(|f| (f, src))
                })
                .collect();
            // Java: a type name's home is the session's, as `twins.rs` decides it.
            let pins: RefCell<PinMemo> = RefCell::default();
            let pin = |fi: usize, tok: &str, at: usize| {
                // A name the file imports from a package outside the repository.
                if ctx.get(fi).is_some_and(|c| c.external.contains(tok)) {
                    return Some(format!("{tok}@{}", rules::LIB));
                }
                // JLS 6.4.1: a type parameter shadows the type of its name in the whole class or method.
                let param = lang == LangId::Java
                    && self.named_types.contains_key(&crate::ir::fold_case(tok))
                    && facts.get(fi).is_some_and(|(f, _)| {
                        (f.generics
                            .params
                            .iter()
                            .filter(|(_, ps)| ps.iter().any(|p| p == tok)))
                        .any(|(n, _)| {
                            (f.types.iter().filter(|t| t.name == *n))
                                .any(|t| t.span.start_byte <= at && at < t.span.end_byte)
                        }) || (f.symbols.iter())
                            .filter(|s| s.span.start_byte <= at && at < s.span.end_byte)
                            .any(|s| s.decl.type_params.iter().any(|(p, _)| p == tok))
                    });
                if param {
                    return Some(format!("{tok}@{}", rules::PARAM));
                }
                // The answer depends on `at` only by the innermost type around it, whether it is
                // the type's own start (its header is read outside it), and Java's local classes.
                let f = facts.get(fi)?.0;
                let around = (f.types.iter())
                    .filter(|t| t.span.start_byte <= at && at < t.span.end_byte)
                    .map(|t| (t.span.start_byte, t.span.start_byte == at))
                    .max();
                let local = (lang == LangId::Java)
                    .then(|| self.java_local(f, tok, at))
                    .flatten()
                    .map(|(i, _)| i);
                let key = (fi, around, local, tok.to_string());
                let hit = (pins.try_borrow().ok()).and_then(|m| m.get(&key).cloned());
                if let Some(hit) = hit {
                    return hit;
                }
                let out = self.rule_pin(f, tok, at);
                if let Ok(mut m) = pins.try_borrow_mut() {
                    m.insert(key, out.clone());
                }
                out
            };
            let fits = |fi: usize, ci: usize, fj: usize, si: usize, args: &[Option<String>]| {
                let (f, g) = (facts.get(fi)?.0, facts.get(fj)?.0);
                let (call, s) = (f.calls.get(ci)?, g.symbols.get(si)?);
                match lang {
                    LangId::Java => self.java_unfit(call, g, s).then_some(false),
                    _ => self.rule_fit(f, call, g, s, args),
                }
            };
            let o = rules::Only {
                ctx: &ctx,
                judged,
                pin: matches!(lang, LangId::Java | LangId::CSharp).then_some(&pin),
                // (Java: `impact` lists the calls a new signature breaks.)
                fits: (lang == LangId::CSharp || lang == LangId::Java && !only.any_count)
                    .then_some(&fits),
                ..only
            };
            let rules::Callers {
                hits,
                wants,
                aliases,
                unresolved,
                arg_types,
            } = rules::callers(&facts, owner.unwrap_or(""), symbol, flags, Some(&o));
            // A run that only types receivers leaves the listed calls' arguments alone.
            if only.asks.is_none() {
                self.rule_args = (arg_types.into_iter())
                    .filter_map(|((fi, ci), t)| Some(((facts.get(fi)?.0.path.clone(), ci), t)))
                    .collect();
            }
            let unresolved = (unresolved.into_iter())
                .filter_map(|(fi, ci)| Some((facts.get(fi)?.0.path.clone(), ci)))
                .collect();
            let hits: Vec<RuleRow> = (hits.into_iter())
                .filter_map(|(fi, ci, l, r)| Some((facts.get(fi)?.0.path.clone(), ci, l, r)))
                .collect();
            // Only identifiers can be declared: `""` or `dyn A + 'static` match every file.
            let ident = |w: &String| {
                !w.is_empty()
                    && w.chars().all(|c| c.is_alphanumeric() || c == '_')
                    && !(lang == LangId::CSharp && args::cs_keyword_type(w))
            };
            // Go: `store.Request` beside the file's own `Request`: pinned outside while unread.
            let unread_go = (wants.iter().chain(&aliases))
                .filter(|_| lang == LangId::Go && only.asks.is_some())
                .filter_map(|w| Some(w.strip_suffix(rules::LIB)?.strip_suffix('@')?.to_string()))
                .collect::<Vec<_>>();
            // The last run still asks who else declares the name: until such a type is loaded, a
            // call on an untyped receiver is listed.
            let wanted = |w: &String| ident(w) && (!settled || w == symbol);
            let mut new: Vec<String> = (wants.into_iter().chain(unread_go))
                .filter(|w| wanted(w) && asked.insert(w.clone()))
                .collect();
            // Java: Lombok declares `XBuilder` and `XBuilderImpl` with the class `X`.
            if lang == LangId::Java {
                let bases: Vec<String> = (new.iter())
                    .filter_map(|w| {
                        w.strip_suffix("BuilderImpl")
                            .or_else(|| w.strip_suffix("Builder"))
                    })
                    .filter(|b| !b.is_empty() && asked.insert(b.to_string()))
                    .map(str::to_string)
                    .collect();
                new.extend(bases);
            }
            let new_aliases: Vec<String> = (aliases.into_iter())
                .filter(|w| wanted(w) && !asked.contains(w) && asked_alias.insert(w.clone()))
                .collect();
            let mut missing: Vec<PathBuf> = Vec::new();
            if !new.is_empty() || !new_aliases.is_empty() {
                if round >= MAX_RULE_ROUNDS || loaded >= MAX_RULE_FILES {
                    self.rules_cut = true;
                } else {
                    missing = self.rule_declaring(&new, &new_aliases, &ex, rust);
                    missing.retain(|p| match &scope {
                        Some(s) => !s.contains(p),
                        None => !self.files.contains_key(p),
                    });
                    if loaded + missing.len() > MAX_RULE_FILES {
                        self.rules_cut = true;
                        missing.truncate(MAX_RULE_FILES - loaded);
                    }
                }
            }
            // Java: the unread types above those whose member types a pinned name may be.
            let unread = self.take_java_unread();
            if round < MAX_RULE_ROUNDS && loaded + missing.len() + unread.len() <= MAX_RULE_FILES {
                missing.extend(unread.into_iter().filter(|p| tried.insert(p.clone())));
            } else if !unread.is_empty() {
                self.rules_cut = true;
            }
            if missing.is_empty() {
                if judged.is_some() {
                    settled = true;
                    continue;
                }
                return (hits, unresolved);
            }
            loaded += missing.len();
            self.load_files_parallel(&missing);
            if let Some(s) = &mut scope {
                s.extend(missing);
            }
        }
        (Vec::new(), Vec::new())
    }

    /// The type the rules give `recv`, read at `call` in `facts`' file, and how: pinned as
    /// [`pin_of`] reads it. Ask for many in one [`QuerySession::type_by_rules`] first: each run
    /// builds the facts of every loaded file.
    pub(super) fn rule_type(
        &mut self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
    ) -> Option<(String, String)> {
        let key = rule_type_key(&facts.path, call, recv);
        if !self.rule_types.contains_key(&key) {
            let ask = CallSite {
                receiver: Some(recv.clone()),
                ..call.clone()
            };
            self.type_by_rules(vec![(facts.path.clone(), ask)]);
        }
        self.rule_types.get(&key).cloned().flatten()
    }

    /// Types the receivers of the sites among `asks` in the languages the rules type
    /// ([`LangId::typed_by_rules`]), in one run for each.
    pub(super) fn type_by_rules(&mut self, asks: Vec<rules::Ask>) {
        for lang in [
            LangId::Java,
            LangId::CSharp,
            LangId::TypeScript,
            LangId::Rust,
            LangId::Go,
            LangId::Cpp,
            LangId::Dart,
        ] {
            let of = |(p, _): &&rules::Ask| {
                let l = self.files.get(p).map(|f| names::code_lang(f.lang));
                l == Some(lang) || lang.is_ts_js() && l.is_some_and(LangId::is_ts_js)
            };
            let own = asks.iter().filter(of).cloned().collect();
            self.type_family(lang, own);
        }
    }

    fn type_family(&mut self, lang: LangId, asks: Vec<rules::Ask>) {
        let mut keys = Vec::new();
        let mut new: Vec<rules::Ask> = Vec::new();
        for (path, site) in asks {
            let Some(recv) = site.receiver.as_ref() else {
                continue;
            };
            let key = rule_type_key(&path, &site, recv);
            if let Entry::Vacant(slot) = self.rule_types.entry(key) {
                slot.insert(None);
                keys.push(key);
                new.push((path, site));
            }
        }
        if new.is_empty() {
            return;
        }
        if lang.is_ts_js() {
            let types = self.ts_types(&new);
            self.rule_types.extend(keys.into_iter().zip(types));
            return;
        }
        let only = rules::Only {
            ctx: &[],
            def_files: &[],
            bare: None,
            home: None,
            langs: &[],
            headers: false,
            judged: None,
            meant: None,
            named: None,
            pin: None,
            owners: &[],
            signed: false,
            fits: None,
            any_count: true,
            explicit_too: false,
            asks: Some(&new),
        };
        // A cut here leaves receivers untyped; it says nothing about the listed callers.
        let cut = self.rules_cut;
        let (rows, _) = self.rule_rows(None, "", lang, only);
        self.rules_cut = cut;
        for (_, i, _, text) in rows {
            let Some((ty, how)) = text.rsplit_once(" (") else {
                continue;
            };
            // The type name's own pin comes before its arguments'. The rules also pin a wrapper's
            // name (`Result@pkg`) that no other type of the repository has.
            let twin = |n: &str| {
                let facts = new.get(i).and_then(|(p, _)| self.files.get(p));
                self.twin_homes(n, facts).is_some()
            };
            let ty = match ty.split_once('@') {
                Some((n, _)) if n.contains(['<', '[']) => unpinned(ty),
                Some((n, rest)) => {
                    let end = rest.find(['<', '[']).unwrap_or(rest.len());
                    let (home, args) = rest.split_at(end);
                    let home = match home {
                        rules::LIB => LIBRARY,
                        rules::ANY => UNDECIDED,
                        _ if !twin(n) => "",
                        h => h,
                    };
                    let dot = if home.is_empty() { "" } else { "." };
                    format!("{home}{dot}{n}{}", unpinned(args))
                }
                None => ty.to_string(),
            };
            // Nothing says what the map holds (`JDK_GENERICS`' own parameters).
            let ty = match ty.split_once('<') {
                Some((base, args)) if args.contains("MapK") || args.contains("MapV") => {
                    base.to_string()
                }
                _ => ty,
            };
            let how = how.strip_suffix(')').unwrap_or(how).to_string();
            // Of several types (an intersection's bounds) the first.
            if let Some(t @ None) = keys.get(i).and_then(|k| self.rule_types.get_mut(k)) {
                *t = Some((ty, how));
            }
        }
    }

    /// The rules-only mode's view of each file of `paths`: its home key and the names its `use`
    /// items take from another crate (a repository type's name, or anything from `std`).
    /// `memo` keeps each file's view across the rounds: it changes only when a file declaring
    /// a type the file imports loads (`declared` and the Rust holder scan of `names_repo_type`).
    fn rule_file_ctx(
        &mut self,
        paths: &[PathBuf],
        memo: &mut HashMap<PathBuf, rules::FileCtx>,
    ) -> Vec<rules::FileCtx> {
        let types_of = |f: &FileFacts| f.types.iter().map(|t| t.name.clone()).collect::<Vec<_>>();
        let new: HashSet<String> = (paths.iter())
            .filter(|p| !memo.contains_key(*p))
            .filter_map(|p| self.files.get(p))
            .flat_map(types_of)
            .collect();
        let declared: HashSet<String> = (paths.iter())
            .filter_map(|p| self.files.get(p))
            .flat_map(types_of)
            .collect();
        let mut out = Vec::new();
        for p in paths {
            let dart = self.files.get(p).is_some_and(|f| f.lang == LangId::Dart);
            // A Dart file's view is its library's imports and the exports they reach, read anew.
            let kept = memo.get(p).filter(|_| !dart).filter(|_| {
                (self.files.get(p))
                    .is_none_or(|f| !f.imports.iter().any(|i| new.contains(&i.original_name)))
            });
            if let Some(c) = kept {
                out.push(c.clone());
                continue;
            }
            let mut external = HashSet::new();
            // The facts lent out of the map for the file's imports, rather than cloned: a clone
            // per file and round dominated large runs. `names_repo_type` reads the file only
            // through the facts it is given (a Rust holder scan adds `p` itself anyway).
            if let Some(f) = self.files.remove(p) {
                // `type A = Order` (a path of one segment) names what its target names here.
                let used = |i: &&Import| i.local_name != "*" && i.module_path.contains("::");
                for im in f.imports.iter().filter(used) {
                    let root = im.module_path.split("::").next().unwrap_or("");
                    if matches!(root, "std" | "core" | "alloc")
                        || (declared.contains(&im.original_name)
                            && self.names_repo_type(&f, &im.local_name) == Some(false))
                    {
                        external.insert(im.local_name.clone());
                    }
                }
                self.files.insert(p.clone(), f);
            }
            let dirs = (p.strip_prefix(&self.root).ok())
                .and_then(Path::parent)
                .into_iter()
                .flat_map(Path::components);
            let mut crates: Vec<String> = dirs
                .filter_map(|c| c.as_os_str().to_str().map(str::to_string))
                .collect();
            crates.extend(self.crate_name(p));
            let go = self.files.get(p).is_some_and(|f| f.lang == LangId::Go);
            let (key, mut pkgs) = match go {
                // Shown as the package's name (`billing.Client`), as the matcher names homes.
                true => (
                    (p.parent().and_then(Path::file_name))
                        .map_or_else(String::new, |n| n.to_string_lossy().into_owned()),
                    self.go_packages(p),
                ),
                false => (self.file_key(p), Vec::new()),
            };
            let (lib, dart) = match dart {
                true => self.dart_libraries(p),
                false => (String::new(), Vec::new()),
            };
            // A prefix names its libraries as a Go import names its package's directory.
            pkgs.extend(
                (dart.iter().filter(|l| !l.prefix.is_empty()))
                    .map(|l| (l.prefix.clone(), l.file.clone())),
            );
            let c = rules::FileCtx {
                key,
                external,
                crates,
                pkgs,
                lib,
                dart,
            };
            memo.insert(p.clone(), c.clone());
            out.push(c);
        }
        out
    }

    fn load_go_tree(&mut self) {
        if self.go_tree.is_none() {
            let files = cached_source_files(&self.root, &["go"]).unwrap_or_default();
            self.go_tree = Some(self.go_tree(&files));
        }
    }

    /// Go: the package `owner` names in `owner.symbol` (by its package clause, else its
    /// directory, else an import's local name) that declares `symbol` at top level; none where a
    /// type `owner` has the member. `candidates` are loaded.
    pub(super) fn go_package_of(
        &mut self,
        owner: &str,
        symbol: &str,
        candidates: &[PathBuf],
    ) -> Result<Option<GoPkg>, String> {
        let go: Vec<&FileFacts> = (candidates.iter())
            .filter_map(|p| self.files.get(p))
            .filter(|f| f.lang == LangId::Go)
            .collect();
        let member = |f: &&FileFacts| {
            (f.symbols.iter()).any(|s| s.name == symbol && s.owner_type.as_deref() == Some(owner))
                || (f.types.iter())
                    .any(|t| t.name == owner && t.fields.iter().any(|fd| fd.name == symbol))
        };
        if go.is_empty() || go.iter().any(member) {
            return Ok(None);
        }
        // By `go_pkg`'s key: the directory, but for an external test package.
        let homes: Vec<(PathBuf, bool)> = (go.iter())
            .filter(|f| {
                (f.symbols.iter()).any(|s| s.name == symbol && s.owner_type.is_none())
                    || f.types.iter().any(|t| t.name == symbol)
            })
            .filter_map(|f| {
                let src = self.sources.get(&f.path)?;
                let named = origin::go_package_clause(src).as_deref() == Some(owner);
                Some((PathBuf::from(&*rules::go_pkg(f, src)), named))
            })
            .collect();
        let users: Vec<PathBuf> = (go.iter())
            .filter(|f| f.imports.iter().any(|i| i.local_name == owner))
            .map(|f| f.path.clone())
            .collect();
        if homes.is_empty() {
            return Ok(None);
        }
        self.load_go_tree();
        let mut dirs: HashSet<PathBuf> = (homes.iter().filter(|(_, named)| *named))
            .map(|(d, _)| d.clone())
            .collect();
        if dirs.is_empty() {
            let dir = |d: &&PathBuf| d.file_name().is_some_and(|n| n == owner);
            dirs = homes.iter().map(|(d, _)| d).filter(dir).cloned().collect();
        }
        if dirs.is_empty() {
            let meant: HashSet<PathBuf> = (users.iter())
                .flat_map(|p| self.go_packages(p))
                .filter_map(|(l, d)| d.filter(|_| l == owner))
                .collect();
            let declared = homes.into_iter().map(|(d, _)| d);
            dirs = declared.filter(|d| meant.contains(d)).collect();
        }
        if dirs.is_empty() {
            return Ok(None);
        }
        // The files that can write the name: the package's own and those that import it.
        let scan = self.search_ident(symbol, MAX_SCAN_FILES)?;
        self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
        self.load_files_parallel(&scan.files);
        let mut quals: HashMap<PathBuf, Vec<String>> = HashMap::new();
        let mut own = HashSet::new();
        for p in scan.files {
            let Some(f) = self.files.get(&p).filter(|f| f.lang == LangId::Go) else {
                continue;
            };
            let src = self.sources.get(&p).map_or("", String::as_str);
            let home = dirs.contains(Path::new(&*rules::go_pkg(f, src)));
            // An import no `go.mod` places (the empty path) may be the package.
            let named = |d: &Path| dirs.contains(d) || d.as_os_str().is_empty();
            let mut names: Vec<String> = (self.go_packages(&p).into_iter())
                .filter(|(_, d)| d.as_deref().is_some_and(named))
                .map(|(l, _)| if l == "." { String::new() } else { l })
                .collect();
            if home {
                names.push(String::new());
                own.insert(p.clone());
            }
            if !names.is_empty() {
                quals.insert(p, names);
            }
        }
        Ok(Some(GoPkg { own, quals }))
    }

    /// Go: the package directory each import of the Go file `p` names, by its local name (`.`
    /// for a dot import, which the facts leave out); `None` outside the root's modules, the
    /// empty path where nothing tells (see below).
    pub(super) fn go_packages(&mut self, p: &Path) -> Vec<(String, Option<PathBuf>)> {
        let module = self.go_module(p);
        let mut specs: Vec<(String, String)> = (self.files.get(p).into_iter())
            .flat_map(|f| &f.imports)
            .map(|i| (i.local_name.clone(), i.module_path.clone()))
            .collect();
        // `. "example.com/m/util"`, alone or in an import block; imports precede the first
        // declaration, so a raw string's line further down is none. A block comment (a cgo
        // preamble's `typedef`) declares nothing.
        let src = self.sources.get(p).map_or("", String::as_str);
        let decl = |l: &str| {
            let w = l.split(|c: char| !c.is_alphanumeric() && c != '_').next();
            matches!(w, Some("func" | "var" | "const" | "type"))
        };
        // `ship "example.com/x/ship-svc"`: written names, which win over the declared one even
        // when they equal the guess the facts hold for an unnamed import.
        let mut written: HashSet<(String, String)> = HashSet::new();
        let mut comment = false;
        for l in src.lines() {
            let l = l.trim_start();
            if comment || l.starts_with("/*") {
                comment = !l.contains("*/");
                continue;
            }
            if decl(l) {
                break;
            }
            let l = l.strip_prefix("import").unwrap_or(l).trim_start();
            if let Some(r) = l.strip_prefix('.').map(str::trim_start)
                && let Some(path) = r.strip_prefix('"').and_then(|r| r.split('"').next())
            {
                specs.push((".".to_string(), path.to_string()));
            } else if let Some((n, r)) = l.split_once(char::is_whitespace)
                && let Some(path) = r.trim_start().strip_prefix('"')
                && let Some(path) = path.split('"').next()
            {
                written.insert((n.to_string(), path.to_string()));
            }
        }
        let root = self.root.clone();
        let mods = self.go_tree.as_ref().map_or(&[][..], |t| t.mods.as_slice());
        let holds = |d: &Path| (self.go_tree.as_ref()).is_some_and(|t| t.file_of.contains_key(d));
        let dir = |path: &str| -> Option<PathBuf> {
            // The module whose path prefixes `path` the longest (a nested module's), among the
            // root's go.mod files (a go.work or `replace` neighbour) and the file's own. Of
            // directories that hold the package, the file's own module's is meant, else the
            // outermost module's: a stub module in test data repeats a real package's path.
            let under = |x: &(PathBuf, String)| {
                let (d, m) = x;
                let depth = d.components().count();
                let r = path.strip_prefix(m.as_str())?;
                let d = match r.strip_prefix('/') {
                    Some(r) => d.join(r),
                    None => r.is_empty().then(|| d.clone())?,
                };
                let rank = holds(&d).then(|| (Some(x) == module.as_ref(), Reverse(depth)));
                Some(((rank, m.len()), d))
            };
            let best = (mods.iter().chain(&module))
                .filter_map(under)
                .max_by_key(|(n, _)| *n);
            if best.is_some() || module.is_some() {
                // A vendored copy stands for a package of no module of the root.
                return (best.map(|(_, d)| d)).or_else(|| {
                    let v = module.as_ref()?.0.join("vendor").join(path);
                    v.is_dir().then_some(v)
                });
            }
            // Without go.mod: a standard-library path is outside (`net/http` beside a root's
            // `http/`); else a GOPATH-style tail that is a directory of the root; else a path
            // with no dot in its first element is outside, and any other is undecided, the
            // empty path.
            let segs: Vec<&str> = path.split('/').collect();
            let first = segs.first().copied().unwrap_or("");
            if GO_STD.contains(&first) {
                return None;
            }
            (0..segs.len())
                .map(|k| root.join(segs[k..].join("/")))
                .find(|d| d.is_dir())
                .or_else(|| first.contains('.').then(PathBuf::new))
        };
        let dirs: Vec<(String, String, Option<PathBuf>)> = (specs.into_iter())
            .map(|(l, path)| (l, path.clone(), dir(&path)))
            .collect();
        // A repository package is named by the clause its files declare (`ship-svc/` declares
        // `shipping`), unless the import renames it.
        (dirs.into_iter())
            .map(|(l, path, d)| {
                let named = (d.as_deref())
                    .filter(|d| {
                        !d.as_os_str().is_empty()
                            && l == crate::lang::go::assumed_name(&path)
                            && !written.contains(&(l.clone(), path.clone()))
                    })
                    .and_then(|d| self.go_package_name(d, &l));
                (named.unwrap_or(l), d)
            })
            .collect()
    }

    /// Dart: loads what the loaded files' libraries are made of and see, so their names can be
    /// pinned: a part's library, a library's parts, a file's imports, and the exports and parts
    /// of each library loaded so (not its imports, unless it is a part's library: it is read
    /// for its declarations only).
    /// Returns how many files it loaded; `seen` holds the files followed already. With a `scope`
    /// only its files are followed, and what they lead to joins it.
    pub(super) fn dart_closure(
        &mut self,
        seen: &mut HashSet<PathBuf>,
        mut scope: Option<&mut HashSet<PathBuf>>,
        loaded: usize,
    ) -> usize {
        let mut added = 0;
        let mut imports = true;
        // A followed part's library: its imports are the part's too.
        let mut part_libs: HashSet<PathBuf> = HashSet::new();
        loop {
            let todo: Vec<PathBuf> = (self.files.iter())
                .filter(|(p, f)| f.lang == LangId::Dart && !seen.contains(*p))
                .filter(|(p, _)| scope.as_ref().is_none_or(|s| s.contains(*p)))
                .map(|(p, _)| p.clone())
                .collect();
            let (mut want, mut again): (Vec<PathBuf>, bool) = (Vec::new(), false);
            for p in todo {
                let all = imports || part_libs.contains(&p);
                let dirs: Vec<(String, String)> = (self.files.get(&p).into_iter())
                    .flat_map(|f| &f.imports)
                    .filter(|i| all || i.local_name.starts_with("*") && i.local_name != "*")
                    .map(|i| (i.local_name.clone(), i.module_path.clone()))
                    .collect();
                for (local, uri) in dirs {
                    let t = self.dart_uri(&p, &uri);
                    if let Some(t) = t.filter(|t| !t.as_os_str().is_empty()) {
                        if all && local == "*partof" && part_libs.insert(t.clone()) {
                            // Loaded for its declarations by an earlier run: follow it now.
                            again |= seen.remove(&t);
                        }
                        want.push(t);
                    }
                }
                seen.insert(p);
            }
            for p in &want {
                again |= scope.as_mut().is_some_and(|s| s.insert(p.clone()));
            }
            want.retain(|p| !self.files.contains_key(p));
            want.sort_unstable();
            want.dedup();
            if want.is_empty() && !again {
                return added;
            }
            let room = MAX_RULE_FILES.saturating_sub(loaded + added);
            if want.len() > room {
                self.rules_cut = true;
                want.truncate(room);
            }
            added += want.len();
            self.load_files_parallel(&want);
            imports = false;
        }
    }

    /// Dart: the library of file `p` (its defining file's path) and the libraries it sees: its
    /// own, unprefixed, then each import of the library's defining file with what that
    /// library exports, the combinators on the way composed.
    pub(super) fn dart_libraries(&mut self, p: &Path) -> (String, Vec<rules::DartLib>) {
        let part_of = (self.files.get(p).into_iter())
            .flat_map(|f| &f.imports)
            .find(|i| i.local_name == "*partof")
            .map(|i| i.module_path.clone());
        let found = part_of.as_ref().map(|u| {
            (self.dart_uri(p, u))
                .filter(|l| !l.as_os_str().is_empty())
                .or_else(|| self.dart_part_owner(p))
        });
        let lib = found.clone().flatten().unwrap_or_else(|| p.to_path_buf());
        let lib_of = |file: PathBuf| rules::DartLib {
            prefix: String::new(),
            file: Some(file),
            show: None,
            hide: Vec::new(),
        };
        let mut out = vec![lib_of(lib.clone())];
        // A part whose library is not loaded sees what it does undecided, as a library no
        // loaded file answers.
        if found.is_some_and(|f| f.is_none()) {
            out.push(lib_of(PathBuf::new()));
        }
        let specs: Vec<(String, String, String)> = (self.files.get(&lib).into_iter())
            .flat_map(|f| &f.imports)
            .filter(|i| i.local_name == "*" || !i.local_name.starts_with('*'))
            .map(|i| {
                (
                    i.local_name.clone(),
                    i.original_name.clone(),
                    i.module_path.clone(),
                )
            })
            .collect();
        for (local, comb, uri) in specs {
            let prefix = if local == "*" { String::new() } else { local };
            let (show, hide) = rules::dart_combinator(&comb);
            let mut stack = vec![(self.dart_uri(&lib, &uri), show, hide)];
            let mut visited: HashSet<PathBuf> = HashSet::new();
            while let Some((file, show, hide)) = stack.pop() {
                if let Some(f) = file.as_ref().filter(|f| visited.insert(f.to_path_buf())) {
                    let exports: Vec<(String, String)> = (self.files.get(f).into_iter())
                        .flat_map(|x| &x.imports)
                        .filter(|i| i.local_name == "*export")
                        .map(|i| (i.original_name.clone(), i.module_path.clone()))
                        .collect();
                    for (comb, uri) in exports {
                        let (s2, h2) = rules::dart_combinator(&comb);
                        let s = match (&show, s2) {
                            (Some(a), Some(b)) => {
                                Some(b.into_iter().filter(|n| a.contains(n)).collect())
                            }
                            (a, b) => a.clone().or(b),
                        };
                        let h = hide.iter().cloned().chain(h2).collect();
                        stack.push((self.dart_uri(f, &uri), s, h));
                    }
                }
                out.push(rules::DartLib {
                    prefix: prefix.clone(),
                    file,
                    show,
                    hide,
                });
            }
        }
        (lib.to_string_lossy().into_owned(), out)
    }

    /// Dart: the loaded library whose `part` directive names the part `p` (`part of old;` names
    /// no file).
    fn dart_part_owner(&mut self, p: &Path) -> Option<PathBuf> {
        let parts: Vec<(PathBuf, String)> = (self.files.iter())
            .filter(|(_, f)| f.lang == LangId::Dart)
            .flat_map(|(q, f)| {
                (f.imports.iter())
                    .filter(|i| i.local_name == "*part")
                    .map(|i| (q.clone(), i.module_path.clone()))
            })
            .collect();
        (parts.into_iter())
            .find(|(q, u)| self.dart_uri(q, u).as_deref() == Some(p))
            .map(|(q, _)| q)
    }

    /// Dart: the library file URI `uri` of a directive in `from` names: `None` outside the
    /// repository (`dart:`, another package's), the empty path for one of the repository no
    /// file answers (a generated `x.g.dart`). A `package:` URI names the `lib/` directory of
    /// the package whose `pubspec.yaml` has its name.
    fn dart_uri(&mut self, from: &Path, uri: &str) -> Option<PathBuf> {
        let key = (from.parent()?.to_path_buf(), uri.to_string());
        if let Some(t) = self.dart_uris.get(&key) {
            return t.clone();
        }
        let t = self.dart_uri_read(from, uri);
        self.dart_uris.insert(key, t.clone());
        t
    }

    fn dart_uri_read(&mut self, from: &Path, uri: &str) -> Option<PathBuf> {
        let target = match uri.strip_prefix("package:") {
            Some(r) => {
                let (name, rest) = r.split_once('/')?;
                self.dart_package_dir(from, name)?.join("lib").join(rest)
            }
            None if uri.contains(':') => return None,
            None => from.parent()?.join(uri),
        };
        let mut t = PathBuf::new();
        for c in target.components() {
            match c {
                std::path::Component::ParentDir => {
                    t.pop();
                }
                std::path::Component::CurDir => {}
                c => t.push(c),
            }
        }
        if !t.starts_with(&self.root) {
            return None;
        }
        Some(if t.is_file() { t } else { PathBuf::new() })
    }

    /// Dart: the directory of the repository's package `name`, as seen from `from`: an
    /// ancestor's `pubspec.yaml` naming it, or one in an ancestor's `name/` or
    /// `packages/name/` (a workspace's sibling package).
    fn dart_package_dir(&mut self, from: &Path, name: &str) -> Option<PathBuf> {
        let dirs: Vec<PathBuf> = (from.ancestors().skip(1))
            .take_while(|d| d.starts_with(&self.root))
            .map(Path::to_path_buf)
            .collect();
        for d in dirs {
            for c in [d.clone(), d.join(name), d.join("packages").join(name)] {
                if self.dart_package(&c).as_deref() == Some(name) {
                    return Some(c);
                }
            }
        }
        None
    }

    /// Files of extensions `ex` declaring any of `names`, or any of `aliases` as an alias: the
    /// literal word scan first, the declaration pattern over its hits.
    pub(super) fn rule_declaring(
        &mut self,
        names: &[String],
        aliases: &[String],
        ex: &[&str],
        rust: bool,
    ) -> Vec<PathBuf> {
        let esc = |v: &[String]| {
            v.iter()
                .map(|n| regex_escape(n))
                .collect::<Vec<_>>()
                .join("|")
        };
        let words = format!(r"(?-u)\b(?:{})\b", esc(&[names, aliases].concat()));
        let Ok(scan) = find_candidate_files(&self.root, &words, ex, MAX_SCAN_FILES) else {
            return Vec::new();
        };
        self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
        // A receiver's type the loaded files do not declare: an alias (`type A =`, `use x::B as
        // A`, `using A =`, `typedef B A;`) or a type declared elsewhere, which the resolver
        // bound the call to. Its declaration is enough; its `impl`s are not wanted.
        let alias = format!(
            r"(?m-u)\b(?:type|as|using|struct|enum|union|trait|class|interface|record)\s+(?:{0})\b|\btypedef\b[^;]*\b(?:{0})\s*;",
            esc(aliases)
        );
        let mut pat = match (names.is_empty(), aliases.is_empty()) {
            (false, false) => format!("{}|{alias}", decl_pattern(names, false, rust)),
            (false, true) => decl_pattern(names, false, rust),
            _ => alias,
        };
        // C# (VB.NET's matched in any case): a type's declaration, an alias included, has its
        // keyword before the name.
        if ex.contains(&"cs") {
            pat = format!(
                r"(?m-u)\b(?:class|struct|interface|enum|record|structure|module)\s+(?:(?:class|struct)\s+)?(?:{0})\b|\bdelegate\s[^;(]*\b(?:{0})\s*[(<]|\busing\s+(?:{0})\s*=",
                esc(&[names, aliases].concat())
            );
        }
        // Go: a spec of a `var (` or `const (` block (`\tTools Category = iota`, `\tEpoch T`).
        if ex.contains(&"go") && !names.is_empty() {
            let spec = format!(
                r"(?m-u)^\s+(?:{})(?:\s*,\s*\w+)*\s+[\w.*\[\]]+\s*(?:=|$)",
                esc(names)
            );
            pat = format!("{pat}|{spec}");
        }
        // Dart: also `mixin M`, `extension E on`, `typedef T =`, and of a wanted name a top-level
        // `Ret name(` and `final T name =`. `x as String` is a cast there and declares nothing.
        if ex.contains(&"dart") {
            pat = format!(
                r"{}|\b(?:mixin|extension|typedef)\s+(?:{})\b",
                pat.replace("|as|", "|"),
                esc(&[names, aliases].concat())
            );
            if !names.is_empty() {
                let more = format!(
                    r"^[\w<>?,\s]*\b(?:{0})\s*[(=;]|^(?:final|var|const|late)\s+(?:[\w<>?,]+\s+)?(?:{0})\b",
                    esc(names)
                );
                pat = format!("{pat}|{more}");
            }
        }
        filter_paths_matching(&scan.files, &pat, MAX_SCAN_FILES).unwrap_or_default()
    }
}
