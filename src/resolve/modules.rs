//! TypeScript and JavaScript: the rounds of the receiver rules (`rules/ts.rs`) and what a
//! module specifier names: a file, a tsconfig alias, a workspace package or a registry one.

use super::origin::npm_package_name;
use super::rules::ts::{self, Bound, Need};
use super::session::{MAX_RULE_FILES, MAX_RULE_ROUNDS, Places, RuleRow};
use super::*;
use crate::search::{cached_source_files, open_scan_cache, scan_cached};

const EXTS: [&str; 8] = ["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs"];

impl QuerySession {
    /// The rules' rows in TypeScript and JavaScript files: rounds of solving and loading what
    /// the imports and undeclared names they read lead to.
    pub(super) fn ts_rows(
        &mut self,
        owner: Option<&str>,
        symbol: &str,
        only: rules::Only<'_>,
    ) -> (Vec<RuleRow>, Places) {
        self.ts_scan();
        let mut asked: HashSet<String> = HashSet::new();
        let mut settled = ts::Settled::default();
        let first = self.files.len();
        for round in 1.. {
            let facts = self.ts_facts();
            let found = ts::callers(
                &facts,
                &self.ts_binds,
                &asked,
                owner,
                symbol,
                &only,
                &mut settled,
            );
            let full = round >= MAX_RULE_ROUNDS || self.files.len() - first >= MAX_RULE_FILES;
            if found.needs.is_empty() || full {
                let rows = (found.hits.into_iter())
                    .filter_map(|(fi, ci, l, r)| Some((facts.get(fi)?.0.path.clone(), ci, l, r)))
                    .collect();
                let unresolved = (found.unresolved.into_iter())
                    .filter_map(|(fi, ci)| Some((facts.get(fi)?.0.path.clone(), ci)))
                    .collect();
                self.rules_cut |= !found.needs.is_empty();
                return (rows, unresolved);
            }
            self.ts_load(found.needs, &mut asked);
        }
        (Vec::new(), Vec::new())
    }

    /// The declaration scans of all rounds read the files once.
    fn ts_scan(&mut self) {
        let root = self.root.clone();
        if !scan_cached(&root, &EXTS) {
            // The old one goes first: each puts back the cache it replaced.
            self.scan_cache = None;
            self.scan_cache = Some(open_scan_cache(&root, &EXTS));
        }
    }

    fn ts_facts(&self) -> Vec<(&FileFacts, &str)> {
        (self.files.iter())
            .filter(|(_, f)| names::code_lang(f.lang).is_ts_js())
            .map(|(p, f)| (f, self.sources.get(p).map_or("", String::as_str)))
            .collect()
    }

    /// The types of the receivers of `asks`, as `rule_type` gives them: (type, how).
    pub(super) fn ts_types(&mut self, asks: &[rules::Ask]) -> Vec<Option<(String, String)>> {
        self.ts_scan();
        let mut asked: HashSet<String> = HashSet::new();
        let mut done = vec![None; asks.len()];
        let first = self.files.len();
        for round in 1.. {
            let facts = self.ts_facts();
            let (found, needs) = ts::types(&facts, &self.ts_binds, &asked, asks, &mut done);
            let full = round >= MAX_RULE_ROUNDS || self.files.len() - first >= MAX_RULE_FILES;
            if needs.is_empty() || full {
                return (asks.iter().zip(found))
                    .map(|((p, _), a)| Some(self.ts_typed(p, a?)))
                    .collect();
            }
            self.ts_load(needs, &mut asked);
        }
        Vec::new()
    }

    /// A type's text, with its home when the repository has several types of the name.
    fn ts_typed(&self, from: &Path, a: ts::Answer) -> (String, String) {
        let home = match &a.place {
            ts::Place::Library => Some(twins::LIBRARY.to_string()),
            ts::Place::Type(p, i) => self
                .twin_homes(&a.name, self.files.get(from))
                .and_then(|_| self.type_home(p, *i)),
            ts::Place::Unknown => None,
        };
        let ty = match home {
            Some(h) => format!("{h}.{}{}", a.name, a.args),
            None => format!("{}{}", a.name, a.args),
        };
        (ty, a.how)
    }

    fn ts_load(&mut self, needs: HashSet<Need>, asked: &mut HashSet<String>) {
        let (mut imports, mut names) = (Vec::new(), Vec::new());
        for n in needs {
            match n {
                Need::Import(from, spec, name) => imports.push((from, spec, name)),
                Need::Name(n) => names.push(n),
            }
        }
        // In parallel first; following each export then finds its module loaded.
        let mut near: Vec<PathBuf> = Vec::new();
        for (from, spec, _) in imports.iter().filter(|(_, s, _)| s.starts_with('.')) {
            near.extend(self.ts_module(from, spec));
        }
        self.load_files_parallel(&near);
        for (from, spec, name) in imports {
            let bound = self.ts_bind(&from, &spec, &name);
            self.ts_binds.insert((from, spec, name), bound);
        }
        asked.extend(names.iter().cloned());
        if !names.is_empty() {
            // Only a script's or a `declare global` block's names reach a file that does not
            // import them.
            let hits = self.rule_declaring(&names, &[], &EXTS, false);
            let of = |p: &str| filter_paths_matching(&hits, p, MAX_SCAN_FILES).unwrap_or_default();
            let modules: HashSet<PathBuf> =
                (of(r"(?m-u)^(?:import|export)\b|\bmodule\.exports\b").into_iter()).collect();
            let global: HashSet<PathBuf> = of(r"(?-u)\bdeclare\s+global\b").into_iter().collect();
            let load: Vec<PathBuf> = (hits.into_iter())
                .filter(|p| !modules.contains(p) || global.contains(p))
                .collect();
            self.load_files_parallel(&load);
        }
    }

    /// The files a relative specifier names.
    fn ts_module(&mut self, from: &Path, spec: &str) -> Vec<PathBuf> {
        let imp = Import {
            local_name: String::new(),
            original_name: String::new(),
            module_path: spec.to_string(),
        };
        self.imported_files(from, LangId::TypeScript, &imp)
    }

    /// `ImportBinds`: the declarations the export `name` of a module is, as `from` names it.
    fn ts_bind(&mut self, from: &Path, spec: &str, name: &str) -> Bound {
        let (files, external) = match spec.starts_with(['.', '/']) {
            true => (self.ts_module(from, spec), false),
            false => self.ts_package(from, spec, name),
        };
        let foreign = external
            && (!spec.starts_with(['@', '~', '#']) || self.npm_declares(from, spec) == Some(false));
        if name == "*" {
            self.load_files_parallel(&files);
            let homes = files.into_iter().map(|f| (f, name.to_string())).collect();
            return Bound {
                homes,
                external,
                foreign,
            };
        }
        let mut homes = Vec::new();
        for f in &files {
            if let Some(home) = self.ts_export_origin(f, name, 0)
                && !homes.contains(&home)
            {
                homes.push(home);
            }
        }
        Bound {
            homes,
            external,
            foreign,
        }
    }

    /// The files a bare specifier may name, and whether it is a package from outside.
    pub(super) fn ts_package(
        &mut self,
        from: &Path,
        spec: &str,
        name: &str,
    ) -> (Vec<PathBuf>, bool) {
        if spec.starts_with("node:") {
            return (Vec::new(), true);
        }
        let all = cached_source_files(&self.root, &EXTS).unwrap_or_default();
        // `src/x/y` for the tail `x/y`: the file, or the directory's index.
        let tail = |t: &str| -> Vec<PathBuf> {
            let t = EXTS
                .iter()
                .find_map(|x| t.strip_suffix(&format!(".{x}")))
                .unwrap_or(t);
            let index = Path::new(t).join("index");
            (all.iter())
                .filter(|p| {
                    let bare = p.with_extension("");
                    bare.ends_with(t) || bare.ends_with(&index)
                })
                .cloned()
                .collect()
        };
        let package = npm_package_name(spec);
        if !spec.starts_with(['~', '#'])
            && !spec.starts_with("@/")
            && let Some(dir) = self.ts_workspace(&package, &all)
        {
            let rest = spec[package.len()..].trim_start_matches('/');
            let own: Vec<PathBuf> = all
                .iter()
                .filter(|p| p.starts_with(&dir))
                .cloned()
                .collect();
            let at = |sub: &str| {
                let base = dir
                    .join(sub)
                    .join(if rest.is_empty() { "index" } else { rest });
                own.iter()
                    .find(|p| {
                        let bare = p.with_extension("");
                        bare == base || bare == base.join("index")
                    })
                    .cloned()
            };
            if let Some(f) = at("src").or_else(|| at("")).or_else(|| at("lib")) {
                return (vec![f], false);
            }
            // The entry its `package.json` names is not read: whatever file declares the name.
            let names = [name.to_string()];
            let mut own = match name {
                "*" | "default" => Vec::new(),
                _ => self.rule_declaring(&names, &[], &EXTS, false),
            };
            own.retain(|p| p.starts_with(&dir));
            return (own, false);
        }
        let near = |mut v: Vec<PathBuf>| {
            // Of several, the ones that share most of the importer's path.
            let shared = |p: &PathBuf| {
                (p.components().zip(from.components()))
                    .take_while(|(a, b)| a == b)
                    .count()
            };
            let best = v.iter().map(shared).max().unwrap_or(0);
            v.retain(|p| shared(p) == best);
            v
        };
        if let Some(rest) = self.npm_alias_rest(from, spec) {
            return (near(tail(&rest)), false);
        }
        if self.npm_declares(from, spec) == Some(false) {
            return (Vec::new(), true);
        }
        // Aliases a bundler defines: `~/x`, `@/x`, `#x`.
        let bundler = spec.starts_with(['~', '#']) || spec.starts_with("@/");
        if bundler {
            let rest = spec
                .trim_start_matches(['~', '#', '@'])
                .trim_start_matches('/');
            let found = near(tail(rest));
            return (found, false);
        }
        if let Some(f) = self.npm_base_url_file(from, spec, &all) {
            return (vec![f], false);
        }
        let segs: Vec<&str> = spec.split('/').collect();
        if segs.len() < 2 || spec.starts_with('@') && segs.len() == 2 {
            return (Vec::new(), true);
        }
        // `utils/text` (tsconfig `baseUrl`), `@app/web/services/x`: the longest tail a file has.
        let skip = usize::from(spec.starts_with('@'));
        for i in skip..segs.len() - 1 {
            let found = tail(&segs[i..].join("/"));
            if !found.is_empty() {
                return (near(found), false);
            }
        }
        (Vec::new(), true)
    }

    /// The directory of the repository's own package of this name.
    fn ts_workspace(&mut self, name: &str, all: &[PathBuf]) -> Option<PathBuf> {
        if self.ts_packages.is_none() {
            let mut dirs: HashSet<&Path> = HashSet::new();
            for p in all {
                for d in p.ancestors().skip(1) {
                    if !d.starts_with(&self.root) || !dirs.insert(d) {
                        break;
                    }
                }
            }
            let dirs: Vec<PathBuf> = dirs.into_iter().map(Path::to_path_buf).collect();
            let mut found = HashMap::new();
            for d in dirs {
                if let Some(n) = self.npm_package_of(&d) {
                    found.insert(n, d);
                }
            }
            self.ts_packages = Some(found);
        }
        self.ts_packages.as_ref()?.get(name).cloned()
    }
}
