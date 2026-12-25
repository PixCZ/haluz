//! Whether a type name a file uses is the repo's type or a library's same-named one:
//! `import { Logger } from '@nestjs/common'`, `import org.slf4j.Logger`, `use Monolog\Logger`
//! beside a repo `class Logger`.

use super::names::code_lang;
use super::*;
use crate::lang::ts_js::TS_NAMESPACE;

/// What the `tsconfig*.json`, `package.json` and `Cargo.toml` files of one directory declare.
#[derive(Default, Clone)]
pub(super) struct NpmDir {
    /// tsconfig `paths` keys: `@core/*`, `@core`; not the ones mapped into `node_modules`.
    aliases: Vec<String>,
    /// tsconfig `baseUrl`.
    base_url: Option<String>,
    /// Declared dependencies, each with whether it is the repo's own (`workspace:`, `file:`).
    deps: Vec<(String, bool)>,
    /// `package.json` name.
    npm_package: Option<String>,
    /// `Cargo.toml` `[package]` name.
    crate_name: Option<String>,
    /// `go.mod` module path.
    go_module: Option<String>,
    /// `pubspec.yaml` package name.
    dart_package: Option<String>,
}

/// Node's built-in modules, importable without the `node:` prefix.
const NODE_MODULES: [&str; 37] = [
    "assert",
    "async_hooks",
    "buffer",
    "child_process",
    "cluster",
    "console",
    "crypto",
    "dgram",
    "diagnostics_channel",
    "dns",
    "domain",
    "events",
    "fs",
    "http",
    "http2",
    "https",
    "inspector",
    "module",
    "net",
    "os",
    "path",
    "perf_hooks",
    "process",
    "punycode",
    "querystring",
    "readline",
    "repl",
    "stream",
    "string_decoder",
    "timers",
    "tls",
    "tty",
    "url",
    "util",
    "v8",
    "vm",
    "zlib",
];

/// Go: the root's modules (directory, module path) and the first non-test source files of each
/// package directory, with the package names read from them so far.
pub(super) struct GoTree {
    pub(super) mods: Vec<(PathBuf, String)>,
    pub(super) file_of: HashMap<PathBuf, Vec<PathBuf>>,
    names: HashMap<PathBuf, Option<String>>,
}

impl QuerySession {
    /// `Some(true)` when `name` as `path`'s file uses it is a repo type (or nothing says
    /// otherwise), `Some(false)` when the file takes it from a library, `None` when it cannot
    /// tell.
    pub(super) fn names_repo_type(&mut self, facts: &FileFacts, name: &str) -> Option<bool> {
        let path = facts.path.as_path();
        if facts.types.iter().any(|t| t.name == name) {
            return Some(true);
        }
        let key = (path.to_path_buf(), name.to_string());
        if let Some(hit) = self.origins.get(&key) {
            return *hit;
        }
        let found = self.names_repo_type_uncached(facts, name);
        self.origins.insert(key, found);
        found
    }

    fn names_repo_type_uncached(&mut self, facts: &FileFacts, name: &str) -> Option<bool> {
        let path = facts.path.as_path();
        let lang = code_lang(facts.lang);
        let imp = facts
            .imports
            .iter()
            .find(|i| i.local_name == name && i.original_name != "*")
            .cloned();
        if lang == LangId::CSharp {
            return self.cs_names_repo_type(path, name);
        }
        // Nothing imported under the name: the language's own lookup (same package, a global
        // script) decides, as before.
        let Some(imp) = imp else {
            return Some(true);
        };
        if imp.module_path.starts_with(TS_NAMESPACE) {
            return Some(true);
        }
        let module = imp.module_path.trim_matches(['"', '\'', '`']).to_string();
        match lang {
            LangId::TypeScript | LangId::JavaScript => self.npm_names_repo_type(facts, &module),
            LangId::Java | LangId::Kotlin | LangId::Scala | LangId::Php => {
                let sep = if lang == LangId::Php { '\\' } else { '.' };
                let text = module.trim_start_matches("import ").trim();
                let text = if lang == LangId::Java {
                    text.strip_prefix(crate::lang::csharp::STATIC_USING)
                        .unwrap_or(text)
                } else {
                    text
                };
                // Scala `import a.b.{Logger, X}`: the package before the selector.
                let pkg = match text.split_once(".{") {
                    Some((pkg, _)) => pkg,
                    None => text.rsplit_once(sep).map_or("", |(pkg, _)| pkg),
                }
                .trim_start_matches(sep);
                let repo = self.repo_packages(&imp.original_name);
                if repo.is_empty() {
                    return Some(true);
                }
                // A nested type's import names its outer class after the package.
                Some(
                    repo.iter()
                        .any(|r| pkg == r || pkg.starts_with(&format!("{r}{sep}"))),
                )
            }
            LangId::Python => {
                if module.starts_with('.') {
                    return Some(true);
                }
                Some(!self.imported_files(path, lang, &imp).is_empty())
            }
            LangId::Rust => {
                let head = module.split("::").next().unwrap_or_default();
                if matches!(head, "crate" | "self" | "super") {
                    return Some(true);
                }
                // `mod log;` in the file, or a workspace crate: the one holding the type (named
                // apart from its directory: `grep_searcher` in `crates/searcher`) or the file's
                // own, whose examples and tests name it (`grep::printer::ColorSpecs`).
                let dashed = head.replace('_', "-");
                let named = |s: &mut Self, p: &Path| {
                    p.components().any(|c| {
                        let c = c.as_os_str();
                        c == head || c == dashed.as_str()
                    }) || s.crate_name(p).is_some_and(|n| n == head || n == dashed)
                };
                let key = (path.to_path_buf(), head.to_string());
                let own = match self.own_heads.get(&key) {
                    Some(&own) => own,
                    None => {
                        let src = self.sources.get(path).map_or("", String::as_str);
                        let own = src.contains(&format!("mod {head}")) || named(self, path);
                        self.own_heads.insert(key, own);
                        own
                    }
                };
                if own {
                    return Some(true);
                }
                let key = (imp.original_name.clone(), head.to_string());
                if let Some(&hit) = self.holder_crates.get(&key) {
                    return Some(hit);
                }
                let holders = self.files_declaring(&imp.original_name);
                let hit = holders.iter().any(|p| named(self, p));
                self.holder_crates.insert(key, hit);
                Some(hit)
            }
            _ => Some(true),
        }
    }

    /// Packages (Java, Kotlin, Scala), namespaces (C#, PHP) of the loaded types named `name`.
    fn repo_packages(&self, name: &str) -> Vec<String> {
        let mut out: Vec<String> = self
            .files
            .iter()
            .filter(|(_, f)| f.types.iter().any(|t| t.name == name))
            .filter_map(|(p, _)| source_package(self.sources.get(p)?).map(str::to_string))
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// C# imports namespaces, not types: the file means a repo `name` when one's namespace is
    /// its own, encloses it, is spelled out with the name, or is opened by a `using` (one inside
    /// a namespace names it relative to the enclosing ones: `using Internal;` in `namespace
    /// MediatR.Pipeline`). Otherwise it is open: a `global using` in a file the query did not
    /// load may open it.
    fn cs_names_repo_type(&self, path: &Path, name: &str) -> Option<bool> {
        let src = self.sources.get(path).map_or("", String::as_str);
        let spelled = has_word(src, name);
        let repo = self.repo_packages(name);
        if !spelled || repo.is_empty() {
            return Some(true);
        }
        let own = source_package(src).unwrap_or_default();
        let opened = wildcard_imports(src);
        let encloses = |outer: &str| own == outer || own.starts_with(&format!("{outer}."));
        let visible = |ns: &str| {
            encloses(ns)
                // `Emby.Library.LibraryManager _m;`, `using M = Emby.Library.LibraryManager;`.
                || src.contains(&format!("{ns}.{name}"))
                || opened.iter().map(|o| o.trim()).any(|o| {
                    ns == o
                        || ns
                            .strip_suffix(o)
                            .and_then(|p| p.strip_suffix('.'))
                            .is_some_and(encloses)
                })
        };
        repo.iter().any(|ns| visible(ns)).then_some(true)
    }

    /// A bare module specifier (`@nestjs/common`, `@core/user`, `lodash`): a registry package
    /// the nearest `package.json` depends on is a library; a tsconfig `paths` alias or a
    /// workspace package is the repo's when its file is found. A scope no alias declares is a
    /// package.
    fn npm_names_repo_type(&mut self, facts: &FileFacts, module: &str) -> Option<bool> {
        let path = facts.path.as_path();
        if module.starts_with(['.', '/']) {
            return Some(true);
        }
        if module.starts_with("node:") {
            return Some(false);
        }
        let name = facts
            .imports
            .iter()
            .find(|i| i.module_path.trim_matches(['"', '\'', '`']) == module)
            .map(|i| i.local_name.clone())
            .unwrap_or_default();
        let found = |s: &mut Self| s.repo_class(&name, facts).is_some();
        match self.npm_declares(path, module) {
            Some(true) => return found(self).then_some(true),
            Some(false) => return Some(false),
            None => {}
        }
        // `@scope/pkg` that no alias names is a package even when a repo folder shares its last
        // segment (`@nestjs/common`, `src/common/`); a deeper `@app/web/services/x` whose tail
        // names a repo file is an alias defined where we cannot see it (a bundler, a nested
        // tsconfig). `~/x`, `#x`, `@/x` are aliases a bundler may define.
        let scoped = module.starts_with('@') && !module.starts_with("@/");
        if scoped && module.split('/').count() <= 2 {
            return Some(false);
        }
        if found(self) {
            return Some(true);
        }
        if module.starts_with(['~', '#', '@']) {
            None
        } else {
            Some(false)
        }
    }

    /// What the configs above `path` say of a bare module specifier: `Some(true)` for a tsconfig
    /// `paths` alias or a workspace package, `Some(false)` for a registry package.
    pub(super) fn npm_declares(&mut self, path: &Path, module: &str) -> Option<bool> {
        let mut dirs: Vec<PathBuf> = path
            .ancestors()
            .skip(1)
            .take_while(|d| d.starts_with(&self.root))
            .map(Path::to_path_buf)
            .collect();
        if dirs.is_empty() {
            dirs.extend(path.parent().map(Path::to_path_buf));
        }
        let configs: Vec<NpmDir> = dirs.iter().map(|d| self.npm_dir(d)).collect();
        let aliased = (configs.iter().flat_map(|c| &c.aliases)).any(|key| {
            match key.strip_suffix('*') {
                // A catch-all says nothing about one module.
                Some("") => false,
                Some(p) => module.starts_with(p) || module == p.trim_end_matches('/'),
                None => module == key,
            }
        });
        if aliased {
            return Some(true);
        }
        let package = npm_package_name(module);
        (configs.iter().flat_map(|c| &c.deps))
            .find(|(d, _)| *d == package)
            .map(|(_, own)| *own)
    }

    /// Whether a Rust path starting with `head` stays in the repository: a module or a crate of
    /// that name is there (a facade crate re-exports what another defines).
    pub(super) fn rust_repo_head(&mut self, head: &str) -> bool {
        if matches!(head, "crate" | "self" | "super") {
            return true;
        }
        let key = (String::new(), head.to_string());
        if let Some(&hit) = self.holder_crates.get(&key) {
            return hit;
        }
        let dashed = head.replace('_', "-");
        let files = cached_source_files(&self.root, &["rs"]).unwrap_or_default();
        let hit = files.iter().any(|p| {
            let rel = p.strip_prefix(&self.root).unwrap_or(p);
            in_module(rel, head) || in_module(rel, &dashed)
        }) || files
            .iter()
            .any(|p| self.crate_name(p).is_some_and(|n| n == head || n == dashed));
        self.holder_crates.insert(key, hit);
        hit
    }

    /// The package name of the nearest `Cargo.toml` above `path` inside the root.
    pub(super) fn crate_name(&mut self, path: &Path) -> Option<String> {
        let dirs: Vec<PathBuf> = path
            .ancestors()
            .skip(1)
            .take_while(|d| d.starts_with(&self.root))
            .map(Path::to_path_buf)
            .collect();
        dirs.iter().find_map(|d| self.npm_dir(d).crate_name)
    }

    /// The directory and module path of the nearest `go.mod` above `path` inside the root.
    pub(super) fn go_module(&mut self, path: &Path) -> Option<(PathBuf, String)> {
        let dirs: Vec<PathBuf> = path
            .ancestors()
            .skip(1)
            .take_while(|d| d.starts_with(&self.root))
            .map(Path::to_path_buf)
            .collect();
        (dirs.into_iter()).find_map(|d| self.npm_dir(&d).go_module.map(|m| (d, m)))
    }

    /// Go: every module of the root (a `go.mod` above a source file of `files`, the scan's
    /// walk) and a source file of each package directory, read once per query.
    pub(super) fn go_tree(&mut self, files: &[PathBuf]) -> GoTree {
        let mut file_of: HashMap<PathBuf, Vec<PathBuf>> = HashMap::new();
        for p in files
            .iter()
            .filter(|p| p.extension().is_some_and(|x| x == "go"))
        {
            if let Some(d) = p
                .parent()
                .filter(|_| !p.to_string_lossy().ends_with("_test.go"))
            {
                let v = file_of.entry(d.to_path_buf()).or_default();
                if v.len() < GO_NAME_FILES {
                    v.push(p.clone());
                }
            }
        }
        let mut mods: Vec<(PathBuf, String)> = (file_of.values())
            .filter_map(|v| self.go_module(v.first()?))
            .collect();
        mods.sort_unstable();
        mods.dedup();
        GoTree {
            mods,
            file_of,
            names: HashMap::new(),
        }
    }

    /// Go: the package name the files of directory `dir` declare (`package shipping` in
    /// `ship-svc/`), as far as the query's walk saw a source file there. A file the build
    /// ignores (`//go:build ignore`, often a generator's `package main`) declares none; of
    /// files still disagreeing, most win, then the name `guess` the import path suggests.
    pub(super) fn go_package_name(&mut self, dir: &Path, guess: &str) -> Option<String> {
        let tree = self.go_tree.as_mut()?;
        if let Some(n) = tree.names.get(dir) {
            return n.clone();
        }
        let mut votes: Vec<(String, usize)> = Vec::new();
        for p in tree.file_of.get(dir).into_iter().flatten() {
            let Some(b) = crate::vfs::read_file_capped(p, 1 << 16) else {
                continue;
            };
            if let Some(n) = go_package_clause(&String::from_utf8_lossy(&b)) {
                match votes.iter_mut().find(|(x, _)| *x == n) {
                    Some((_, c)) => *c += 1,
                    None => votes.push((n, 1)),
                }
            }
        }
        let n = (votes.into_iter())
            .max_by_key(|(x, c)| (*c, x == guess))
            .map(|(x, _)| x);
        tree.names.insert(dir.to_path_buf(), n.clone());
        n
    }

    /// The package name the `pubspec.yaml` of directory `dir` declares.
    pub(super) fn dart_package(&mut self, dir: &Path) -> Option<String> {
        self.npm_dir(dir).dart_package
    }

    /// The `package.json` name in a directory.
    pub(super) fn npm_package_of(&mut self, dir: &Path) -> Option<String> {
        self.npm_dir(dir).npm_package
    }

    /// What a tsconfig `paths` key above `path` leaves of a specifier: `storage` of
    /// `@lib/storage` for the key `@lib/*`.
    pub(super) fn npm_alias_rest(&mut self, path: &Path, module: &str) -> Option<String> {
        let dirs: Vec<PathBuf> = (path.ancestors().skip(1))
            .take_while(|d| d.starts_with(&self.root))
            .map(Path::to_path_buf)
            .collect();
        dirs.iter().find_map(|d| {
            (self.npm_dir(d).aliases.iter()).find_map(|key| match key.strip_suffix('*') {
                Some("") => None,
                Some(p) => module.strip_prefix(p).map(str::to_string),
                None => (module == key).then(|| module.trim_start_matches(['@', '~', '#']).into()),
            })
        })
    }

    /// The file a tsconfig `baseUrl` above `from` gives a bare specifier: `utils` under
    /// `baseUrl: "src"` is `src/utils.ts` or `src/utils/index.ts`.
    pub(super) fn npm_base_url_file(
        &mut self,
        from: &Path,
        module: &str,
        all: &[PathBuf],
    ) -> Option<PathBuf> {
        // `util`, `events`: Node's own, which its ambient declarations put before any file.
        if NODE_MODULES.contains(&npm_package_name(module).as_str()) {
            return None;
        }
        let dirs: Vec<PathBuf> = (from.ancestors().skip(1))
            .take_while(|d| d.starts_with(&self.root))
            .map(Path::to_path_buf)
            .collect();
        dirs.iter().find_map(|d| {
            let base = d.join(self.npm_dir(d).base_url?).join(module);
            let named = |p: &&PathBuf| {
                let bare = p.with_extension("");
                bare == base || bare == base.join("index")
            };
            all.iter().find(named).cloned()
        })
    }

    fn npm_dir(&mut self, dir: &Path) -> NpmDir {
        if let Some(hit) = self.npm_dirs.get(dir) {
            return hit.clone();
        }
        let mut out = NpmDir::default();
        let read = |f: &str| {
            crate::vfs::read_file_capped(&dir.join(f), 1 << 20)
                .map(|b| String::from_utf8_lossy(&b).into_owned())
        };
        for f in [
            "tsconfig.json",
            "tsconfig.base.json",
            "tsconfig.app.json",
            "jsconfig.json",
        ] {
            if let Some(text) = read(f) {
                let paths = object_entries(&text, "\"paths\"").into_iter();
                out.aliases.extend(
                    paths
                        .filter(|(_, to)| !to.contains("node_modules"))
                        .map(|(key, _)| key),
                );
                let options = object_entries(&text, "\"compilerOptions\"").into_iter();
                out.base_url = (options.filter(|(k, _)| k == "baseUrl").map(|(_, v)| v))
                    .next()
                    .or(out.base_url);
            }
        }
        out.crate_name = read("Cargo.toml").and_then(|t| cargo_package_name(&t));
        out.go_module = read("go.mod").and_then(|t| {
            let m = t.lines().find_map(|l| l.trim().strip_prefix("module "))?;
            Some(m.trim().trim_matches('"').to_string())
        });
        out.dart_package = read("pubspec.yaml").and_then(|t| {
            let n = t.lines().find_map(|l| l.strip_prefix("name:"))?;
            Some(n.trim().trim_matches(['"', '\'']).to_string())
        });
        if let Some(text) = read("package.json") {
            // The top-level member, not an author's name.
            out.npm_package = (object_entries(&format!("\"\":{text}"), "\"\"").into_iter())
                .find(|(k, _)| k == "name")
                .map(|(_, v)| v);
            for section in [
                "\"dependencies\"",
                "\"devDependencies\"",
                "\"peerDependencies\"",
                "\"optionalDependencies\"",
            ] {
                for (k, v) in object_entries(&text, section) {
                    let own = ["workspace:", "file:", "link:", "portal:"]
                        .iter()
                        .any(|p| v.starts_with(p));
                    out.deps.push((k, own));
                }
            }
        }
        self.npm_dirs.insert(dir.to_path_buf(), out.clone());
        out
    }
}

/// The `[package]` name of a `Cargo.toml` text.
/// How many non-test files of a Go package directory its name is read from.
const GO_NAME_FILES: usize = 8;

/// A Go file's `package` clause, `None` when a build constraint above it is `ignore`.
pub(super) fn go_package_clause(text: &str) -> Option<String> {
    for l in text.lines().map(str::trim) {
        let expr = (l.strip_prefix("//go:build")).or_else(|| l.strip_prefix("// +build"));
        if expr.is_some_and(|e| e.trim() == "ignore") {
            return None;
        }
        if let Some(n) = l.strip_prefix("package ") {
            return n.split_whitespace().next().map(str::to_string);
        }
    }
    None
}

fn cargo_package_name(text: &str) -> Option<String> {
    let at = text.find("[package]")?;
    text[at..]
        .lines()
        .skip(1)
        .take_while(|l| !l.trim_start().starts_with('['))
        .find_map(|l| {
            let (k, v) = l.split_once('=')?;
            (k.trim() == "name").then(|| v.trim().trim_matches(['"', '\'']).to_string())
        })
}

/// `@scope/pkg/sub` -> `@scope/pkg`, `lodash/fp` -> `lodash`.
pub(super) fn npm_package_name(module: &str) -> String {
    let mut segs = module.split('/');
    match (segs.next(), segs.next()) {
        (Some(scope), Some(pkg)) if scope.starts_with('@') => format!("{scope}/{pkg}"),
        (Some(first), _) => first.to_string(),
        _ => module.to_string(),
    }
}

/// The string-keyed members of the object under `key` in a JSON or JSONC text (comments and
/// trailing commas allowed): each key with its value's text when that is a string, or the first
/// string of a list.
// shortcut: the first `key` anywhere in the text is taken; nested same-named keys are rare in
// tsconfig and package.json.
fn object_entries(text: &str, key: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let Some(at) = text.find(key) else {
        return out;
    };
    let rest = &text[at + key.len()..];
    let Some(open) = rest.find('{') else {
        return out;
    };
    if !rest[..open]
        .trim()
        .trim_start_matches(':')
        .trim()
        .is_empty()
    {
        return out;
    }
    let mut depth = 0i32;
    let mut chars = rest[open + 1..].chars().peekable();
    // The last string read at the object's own level, and whether it is a member's value.
    let (mut pending, mut in_value) = (None::<String>, false);
    // Inside a list that is a member's value.
    let mut list = false;
    while let Some(c) = chars.next() {
        match c {
            '"' => {
                let mut s = String::new();
                while let Some(c) = chars.next() {
                    match c {
                        '\\' => s.extend(chars.next()),
                        '"' => break,
                        c => s.push(c),
                    }
                }
                if depth > 0 {
                    if let (1, true, Some((_, v))) = (depth, list, out.last_mut())
                        && v.is_empty()
                    {
                        *v = s;
                    }
                    continue;
                }
                match out.last_mut() {
                    Some((_, v)) if in_value => {
                        *v = s;
                        in_value = false;
                    }
                    _ => pending = Some(s),
                }
            }
            '/' if chars.peek() == Some(&'/') => {
                for c in chars.by_ref() {
                    if c == '\n' {
                        break;
                    }
                }
            }
            '{' | '[' => {
                list = if depth == 0 {
                    c == '[' && in_value
                } else {
                    list
                };
                depth += 1;
                in_value = false;
            }
            '}' | ']' if depth == 0 => break,
            '}' | ']' => depth -= 1,
            ':' if depth == 0 => {
                if let Some(k) = pending.take() {
                    out.push((k, String::new()));
                    in_value = true;
                }
            }
            ',' if depth == 0 => in_value = false,
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_jsonc_object_members() {
        let text = r#"{ "compilerOptions": { // aliases
            "paths": { "@core/*": ["src/core/*"], "@app": ["src/app"], }, },
          "dependencies": { "@nestjs/common": "^10", "@acme/shared": "workspace:*" } }"#;
        // A list gives its first string.
        assert_eq!(
            object_entries(text, "\"paths\""),
            vec![
                ("@core/*".to_string(), "src/core/*".to_string()),
                ("@app".to_string(), "src/app".to_string())
            ]
        );
        assert_eq!(
            object_entries(text, "\"dependencies\""),
            vec![
                ("@nestjs/common".to_string(), "^10".to_string()),
                ("@acme/shared".to_string(), "workspace:*".to_string())
            ]
        );
        assert_eq!(npm_package_name("@nestjs/common/x"), "@nestjs/common");
        assert_eq!(npm_package_name("lodash/fp"), "lodash");
    }
}
