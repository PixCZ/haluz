//! Module and declaration-home resolution for rules-only mode (`Homes`).

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};

use super::cxx::{CxxScopes, common_ns, cxx_scopes, ns_in};
use super::go::{go_pkg, tparam_subst};
use super::rust::{mod_at, mod_imports};
use super::types::WRAPPERS;
use crate::ir::{FileFacts, Import, LangId, SymbolKind, TypeDef, split_top_level};
use crate::resolve::twins::{GLOBAL, match_ns};

// ---- Modules and homes (rules-only mode): which declaration a type name written in a file
// means. Evaluated per name on demand (a bounded recursion with the rules' meaning), since only
// the names of twin types, aliases and other crates' imports change anything.
//
// DeclIn(fi, n)            <- TypeDef(fi, n), !ImplBlock(fi, n).
// Twin(n)                  <- DeclIn(fi, n), DeclIn(fj, n), (fi != fj).
// Means(fi, n, n, fi)      <- DeclIn(fi, n).                         (a file's own type wins)
// Means(fi, n, o2, fk)     <- !DeclIn(fi, n), Import(fi, n, o, p), (!p.contains("::")),
//                             Means(fi, o, o2, fk).                  (`type n = o`)
// Means(fi, n, o2, fk)     <- !DeclIn(fi, n), Import(fi, n, o, p), ModuleFile(fi, p, fj),
//                             Means(fj, o, o2, fk).                  (`use p::o as n`, re-exports)
// Means(fi, n, o2, fk)     <- !DeclIn(fi, n), !Imported(fi, n), Glob(fi, fj), Means(fj, n, o2, fk).
// Pin(fi, n, o@_lib)       <- Import(fi, n, o, _), External(fi, n), DeclIn(_, o).
// Pin(fi, n, o@fk)         <- Twin(o), Means(fi, n, o, fk), !Means(fi, n, o, fl), (fl != fk).
// Pin(fi, n, o@_any)       <- Twin(o), Means(fi, n, o, fk), Means(fi, n, o, fl), (fl != fk).
// Pin(fi, n, n@_any)       <- Twin(n), !Means(fi, n, _, _).
// Pin(fi, n, o)            <- Import(fi, n, o, _), (o != n), !Twin(o).
// `ModuleFile(fi, p, fj)`: module path `p` written in `fi` is file `fj` (`crate::`, `self::`,
// `super::` from the crate root or the file's module; another crate's by its path's tail).

/// Pin suffixes: a repository type's name taken from another crate, a twin nothing decides.
pub(in crate::resolve) const LIB: &str = "_lib";
pub(in crate::resolve) const ANY: &str = "_any";
/// Java: a class's type parameter that a repository type shares its name with.
pub(in crate::resolve) const PARAM: &str = "_param";

/// What the session tells the rules-only mode about one file: its home key (`twins.rs`), the
/// names its `use` items take from another crate (`origin.rs`), and the names a path's first
/// segment can give its crate (its directories under the root, its `Cargo.toml` package).
#[derive(Clone)]
pub(in crate::resolve) struct FileCtx {
    pub(in crate::resolve) key: String,
    pub(in crate::resolve) external: HashSet<String>,
    pub(in crate::resolve) crates: Vec<String>,
    /// Go: the package directory each import of the file names, by its local name (`.` for a
    /// dot import); `None` for a package outside the module (the standard library, a
    /// dependency).
    pub(in crate::resolve) pkgs: Vec<(String, Option<PathBuf>)>,
    /// Dart: the file's library (its defining file's path, a part's too) and the libraries it
    /// sees.
    pub(in crate::resolve) lib: String,
    pub(in crate::resolve) dart: Vec<DartLib>,
}

/// Dart: a library a file sees, as an import brings it (or the file's own, prefix `""`): its
/// prefix, its defining file (`None` outside the repository: `dart:`, another package's; the
/// empty path for a URI of the repository no file answers), and what the `show` and `hide`
/// combinators on the way keep.
#[derive(Clone)]
pub(in crate::resolve) struct DartLib {
    pub(in crate::resolve) prefix: String,
    pub(in crate::resolve) file: Option<PathBuf>,
    pub(in crate::resolve) show: Option<Vec<String>>,
    pub(in crate::resolve) hide: Vec<String>,
}

impl DartLib {
    pub(in crate::resolve) fn admits(&self, n: &str) -> bool {
        self.show.as_ref().is_none_or(|s| s.iter().any(|x| x == n))
            && !self.hide.iter().any(|x| x == n)
    }

    /// The library's key (`FileDir`), when the repository has it.
    pub(super) fn key(&self) -> Option<&str> {
        self.file
            .as_deref()
            .and_then(Path::to_str)
            .filter(|k| !k.is_empty())
    }
}

/// The declarations (name, file) each (file, name) means.
type Meant<'a> = HashMap<(usize, &'a str), Vec<(&'a str, usize)>>;
/// What each name written in each file is pinned to.
type Pinned = HashMap<usize, HashMap<String, Option<String>>>;
/// C++ aliases by name: what each means, its file, its namespace (a member's: its class's path, a
/// block's: none) and, written in a block or a class body, the bytes where it is meant.
type Aliases<'a> = HashMap<&'a str, Vec<(&'a str, usize, String, Option<(usize, usize)>)>>;

/// See `Generics::rust_aliases`.
type RustAlias = (String, Vec<String>, String, usize);

/// The loaded files' declarations and module layout, for pinning type names.
pub(in crate::resolve) struct Homes<'a> {
    pub(super) files: &'a [(&'a FileFacts, &'a str)],
    pub(super) ctx: &'a [FileCtx],
    pub(super) decl: HashSet<(usize, &'a str)>,
    pub(super) twins: HashSet<&'a str>,
    /// Every declared type name (the key borrowing the facts).
    pub(super) repo: HashSet<&'a str>,
    by_path: HashMap<&'a Path, usize>,
    /// Files by stem, and `mod.rs` also by its directory's name: the files a module path's last
    /// segment can name, so a path is not matched against every loaded file.
    by_stem: HashMap<&'a OsStr, Vec<usize>>,
    /// Per file its imports by local name, in order: a generated header has thousands.
    imports: Vec<HashMap<&'a str, Vec<&'a Import>>>,
    /// `pin` by file and name: a file writes the same type names in many type texts.
    /// Keyed by file, then name, so a hit allocates no key.
    pub(super) pinned: RefCell<Pinned>,
    /// `pin_path` by file and path.
    pinned_paths: RefCell<Pinned>,
    /// `means` by file and name.
    meant: RefCell<Meant<'a>>,
    /// C++: per file its scopes, the files it includes, and the namespaces declaring each type
    /// name (its twins are the names of two or more).
    cxx: bool,
    scopes: Vec<CxxScopes>,
    includes: Vec<Vec<usize>>,
    pub(super) ns_of: HashMap<&'a str, Vec<String>>,
    /// The (file, namespace) of each declaration of a type name.
    ns_decl: HashMap<&'a str, Vec<(usize, String)>>,
    /// C++: `typedef Repo R;` / `using R = Repo;` by name.
    aliases: Aliases<'a>,
    /// Rust: the names of `Generics::rust_aliases`.
    rust_aliases: HashSet<&'a str>,
    alias_depth: Cell<u8>,
    /// Go: a package is a directory; the loaded files of each.
    go: bool,
    by_dir: HashMap<&'a Path, Vec<usize>>,
    /// Dart: the loaded files of each library, by its key.
    dart: bool,
    pub(super) by_lib: HashMap<&'a str, Vec<usize>>,
    /// Java: the session's pin of a type name (see `Only::pin`).
    pub(super) session: Option<super::PinFn<'a>>,
}

impl<'a> Homes<'a> {
    pub(in crate::resolve) fn new(
        files: &'a [(&'a FileFacts, &'a str)],
        ctx: &'a [FileCtx],
        cxx: bool,
        go: bool,
        dart: bool,
    ) -> Self {
        let mut decl = HashSet::new();
        let mut at: HashMap<&str, HashSet<usize>> = HashMap::new();
        for (fi, (f, src)) in files.iter().enumerate() {
            for t in &f.types {
                // `impl Render for Account` in another file declares no `Account` of its own,
                // nor does one a diff removed (impact puts it back with no source: a type
                // without fields, known only by the traits it implements).
                let head = src.get(t.span.start_byte..).unwrap_or("");
                let impl_back = readded(t) && t.fields.is_empty() && !t.supertypes.is_empty();
                if head.starts_with("impl") || head.starts_with("unsafe impl") || impl_back {
                    continue;
                }
                decl.insert((fi, t.name.as_str()));
                at.entry(t.name.as_str()).or_default().insert(fi);
            }
        }
        let mut twins: HashSet<&str> = at
            .iter()
            .filter(|(_, v)| v.len() > 1)
            .map(|(n, _)| *n)
            .collect();
        // C++: a type's home is its namespace, not its file (a header declares a class that
        // sources define; one header may declare two namespaces' same-named classes).
        // NsOf(n, k) <- Flag(5), TypeDef(fi, n), NamespaceAt(fi, start, k).
        // Twin(n) <- Flag(5), NsOf(n, k), NsOf(n, k2), (k != k2).
        let mut scopes = Vec::new();
        let mut ns_of: HashMap<&str, Vec<String>> = HashMap::new();
        let mut ns_decl: HashMap<&str, Vec<(usize, String)>> = HashMap::new();
        if cxx {
            scopes = files.iter().map(|(_, src)| cxx_scopes(src)).collect();
            for (fi, (f, _)) in files.iter().enumerate() {
                for t in &f.types {
                    let k = ns_in(scopes.get(fi), t.span.start_byte);
                    let ks = ns_of.entry(t.name.as_str()).or_default();
                    if !ks.contains(&k) {
                        ks.push(k.clone());
                    }
                    ns_decl.entry(t.name.as_str()).or_default().push((fi, k));
                }
            }
            twins = (ns_of.iter())
                .filter(|(_, v)| v.len() > 1)
                .map(|(n, _)| *n)
                .collect();
        }
        // CxxAlias(n, o, fi, k, l) <- Flag(5), AliasDecl(fi, n, o, at, l), TypeDef(_, o),
        //     NamespaceAt(fi, at, k).
        // One in a block or a class body (`l`: the bytes it is meant in) is meant there only; a
        // member is named through its class too (`Outer::T`): `k` is the class's path then.
        // CxxAlias(n, o, fi, k.c, (b, e)) <- ..., AliasDecl(fi, n, o, at, (b, e)), (b < at),
        //     TypeAround(fi, b, c), NamespaceAt(fi, at, k).
        let mut aliases: Aliases = HashMap::new();
        for (fi, (f, _)) in files.iter().enumerate().filter(|_| cxx) {
            for (n, o, pos, local) in &f.generics.aliases {
                if !at.contains_key(o.as_str()) {
                    continue;
                }
                let k = ns_in(scopes.get(fi), *pos);
                let k = match local {
                    None => k,
                    Some((b, _)) if b < pos => (f.types.iter())
                        .filter(|t| t.span.start_byte < *b && *b < t.span.end_byte)
                        .max_by_key(|t| t.span.start_byte)
                        .map_or_else(String::new, |t| match k == GLOBAL {
                            true => t.name.clone(),
                            false => format!("{k}.{}", t.name),
                        }),
                    Some(_) => String::new(),
                };
                (aliases.entry(n.as_str()).or_default()).push((o.as_str(), fi, k, *local));
            }
        }
        // `#include "x/y.h"`: the loaded files whose path ends so.
        let mut by_name: HashMap<&OsStr, Vec<usize>> = HashMap::new();
        for (i, (f, _)) in files.iter().enumerate() {
            if let Some(n) = f.path.file_name() {
                by_name.entry(n).or_default().push(i);
            }
        }
        let includes = (scopes.iter())
            .map(|sc| {
                (sc.includes.iter())
                    .flat_map(|inc| {
                        let inc = Path::new(inc);
                        let named = inc.file_name().and_then(|n| by_name.get(n));
                        let hits = named.into_iter().flatten().copied();
                        hits.filter(move |&j| files.get(j).is_some_and(|f| f.0.path.ends_with(inc)))
                    })
                    .collect()
            })
            .collect();
        let mut by_dir: HashMap<&Path, Vec<usize>> = HashMap::new();
        for (i, (f, _)) in files.iter().enumerate().filter(|_| go) {
            if let Some(d) = f.path.parent() {
                by_dir.entry(d).or_default().push(i);
            }
        }
        // Go: same-named types are twins when two packages (directories) declare them; build
        // variants of one file (`a_linux.go`, `a_windows.go`) declare one type.
        // Twin(n) <- Flag(go), DeclIn(fi, n), DeclIn(fj, n), (dir(fi) != dir(fj)).
        if go {
            let dir = |fi: &usize| files.get(*fi).and_then(|f| f.0.path.parent());
            twins.retain(|n| {
                let ds: HashSet<_> = at.get(n).into_iter().flatten().map(dir).collect();
                ds.len() > 1
            });
        }
        let mut by_lib: HashMap<&str, Vec<usize>> = HashMap::new();
        for (i, c) in ctx.iter().enumerate().filter(|_| dart) {
            by_lib.entry(c.lib.as_str()).or_default().push(i);
        }
        let repo = at.keys().copied().collect();
        let by_path = (files.iter().enumerate())
            .map(|(i, (f, _))| (f.path.as_path(), i))
            .collect();
        let mut by_stem: HashMap<&OsStr, Vec<usize>> = HashMap::new();
        for (i, (f, _)) in files.iter().enumerate() {
            let stem = f.path.file_stem();
            let dir = (stem == Some(OsStr::new("mod")))
                .then(|| f.path.parent().and_then(Path::file_name))
                .flatten();
            for k in [stem, dir].into_iter().flatten() {
                by_stem.entry(k).or_default().push(i);
            }
        }
        let imports = (files.iter())
            .map(|(f, _)| {
                let mut by: HashMap<&str, Vec<&Import>> = HashMap::new();
                for im in &f.imports {
                    by.entry(im.local_name.as_str()).or_default().push(im);
                }
                by
            })
            .collect();
        Self {
            files,
            ctx,
            imports,
            decl,
            twins,
            repo,
            by_path,
            by_stem,
            pinned: RefCell::default(),
            pinned_paths: RefCell::default(),
            meant: RefCell::default(),
            cxx,
            scopes,
            includes,
            ns_of,
            ns_decl,
            aliases,
            rust_aliases: (files.iter())
                .flat_map(|(f, _)| &f.generics.rust_aliases)
                .map(|a| a.0.as_str())
                .collect(),
            alias_depth: Cell::new(0),
            go,
            by_dir,
            dart,
            by_lib,
            session: None,
        }
    }

    /// Dart: what the type name `tok` (`T` or `p.T`) written in `fi` becomes. A name is the
    /// declaration of a library the file sees with its prefix, as the combinators let it
    /// through; a repository type's name no seen library declares is another library's.
    /// Pin(fi, n, n@fk) <- Flag(dart), (Twin(n) or Wrapper(n)), Sees(fi, q, l), Admits(l, n),
    ///     LibFile(l, fk), DeclIn(fk, n), (exactly one fk).
    /// Pin(fi, n, n@_any) <- Flag(dart), DeclIn(_, n), Sees(fi, q, l), ..., (two or more fk).
    /// Pin(fi, n, n@_any) <- Flag(dart), DeclIn(_, n), !Seen(fi, q, n), Sees(fi, q, l), Undecided(l).
    /// Pin(fi, n, n@_lib) <- Flag(dart), DeclIn(_, n), !Seen(fi, q, n), !(Sees(fi, q, l), Undecided(l)).
    /// Pin(fi, q.n, n@_lib) <- Flag(dart), !DeclIn(_, n), Sees(fi, q, _), !(Sees(fi, q, l), InRepo(l)).
    pub(super) fn pin_dart(&self, fi: usize, tok: &str) -> Option<String> {
        let (q, n) = tok.rsplit_once('.').unwrap_or(("", tok));
        let seen: Vec<&DartLib> = (self.ctx.get(fi)?.dart.iter())
            .filter(|l| l.prefix == q)
            .collect();
        // `Color.red`: no prefix `Color`, a type's member.
        if seen.is_empty() && !q.is_empty() {
            return None;
        }
        if !self.repo.contains(n) {
            let outside = !q.is_empty() && seen.iter().all(|l| l.file.is_none());
            return outside.then(|| format!("{n}@{LIB}"));
        }
        let libs: Vec<&&DartLib> = seen.iter().filter(|l| l.admits(n)).collect();
        let mut decl: Vec<usize> = (libs.iter())
            .filter_map(|l| l.key())
            .flat_map(|k| self.by_lib.get(k).into_iter().flatten())
            .copied()
            .filter(|&fk| self.decl.contains(&(fk, n)))
            .collect();
        decl.sort_unstable();
        decl.dedup();
        let undecided =
            (libs.iter()).any(|l| l.file.as_deref().is_some_and(|p| p.as_os_str().is_empty()));
        match decl.as_slice() {
            [fk] if self.twins.contains(n) || WRAPPERS.contains(&n) => Some(format!("{n}@{fk}")),
            [_] => None,
            [] if !undecided => Some(format!("{n}@{LIB}")),
            _ => Some(format!("{n}@{ANY}")),
        }
    }

    /// Go: what the type name `tok` (`T` or `pkg.T`) written in `fi` becomes. A bare name is
    /// its own package's (or a dot import's), a qualified one the imported package's; neither
    /// is a loaded declaration of another package, so a name no loaded file of its package
    /// declares is pinned outside (`io.Reader` for a repository `Reader`).
    /// Pin(fi, n, n@fk) <- Flag(go), (Twin(n) or Wrapper(n)), PkgOf(fi, q, d), DeclIn(fk, n),
    ///     (dir(fk) == d).
    /// Pin(fi, n, n@_lib) <- Flag(go), DeclIn(_, n), PkgOf(fi, q, d), !DeclIn(fk, n), (dir(fk) == d).
    /// Pin(fi, n, n@_lib) <- Flag(go), Import(fi, q, p), OutsideModule(p).
    /// Pin(fi, n, n@_any) <- Flag(go), DeclIn(_, n), Import(fi, q, p), Undecided(p).
    /// Pin(fi, n, n@_any) <- Flag(go), DeclIn(_, n), Written(fi, q.n), !PkgOf(fi, q, _).
    /// `PkgOf(fi, q, d)`: `q.n` names package directory `d` (an import), a bare `n` its own
    /// directory or a dot import's.
    pub(super) fn pin_go(&self, fi: usize, tok: &str) -> Option<String> {
        let (q, n) = match tok.rsplit_once('.') {
            Some((q, n)) => (Some(q), n),
            None => (None, tok),
        };
        let f = self.files.get(fi)?.0;
        let pkgs = self.ctx.get(fi).map_or(&[][..], |c| c.pkgs.as_slice());
        // `bytes.Buffer`: a type of an outside package, whatever the repository declares.
        let outside = |q: &str| {
            let mut ds = pkgs.iter().filter(|(x, _)| x == q).map(|(_, d)| d);
            ds.clone().next().is_some() && ds.all(Option::is_none)
        };
        if !self.repo.contains(n) {
            return q.filter(|q| outside(q)).map(|_| format!("{n}@{LIB}"));
        }
        let named = |l: &str| -> Vec<Option<&Path>> {
            (pkgs.iter().filter(|(x, _)| x == l))
                .map(|(_, d)| d.as_deref())
                .collect()
        };
        let dirs: Vec<Option<&Path>> = match q {
            Some(q) => named(q),
            None => std::iter::once(f.path.parent()).chain(named(".")).collect(),
        };
        // `x.T` with no import `x`: an import named otherwise than the facts tell, of any
        // package.
        if dirs.is_empty() {
            return Some(format!("{n}@{ANY}"));
        }
        // An undecided import (no go.mod tells its directory) may be any package, one outside
        // the repository too.
        if dirs.iter().flatten().any(|d| d.as_os_str().is_empty()) {
            return Some(format!("{n}@{ANY}"));
        }
        let decl = (dirs.iter().flatten())
            .flat_map(|d| self.by_dir.get(d).into_iter().flatten())
            .find(|&&fk| self.decl.contains(&(fk, n)));
        // A generic type named like a wrapper the type functions see through (`Box[T]`,
        // `Result[T]`) is pinned too: Go has no such wrappers.
        match decl {
            Some(fk) if self.twins.contains(n) || WRAPPERS.contains(&n) => {
                Some(format!("{n}@{fk}"))
            }
            Some(_) => None,
            None => Some(format!("{n}@{LIB}")),
        }
    }

    /// Java, C#: what the type name `tok` (`T`, `Outer.T`, `a.b.T`) written at byte `at` of `fi`
    /// becomes: a repository type's name pinned to its package when two packages declare it or
    /// the type functions would see through it (`Box<T>`), `T@_lib` for another package's.
    pub(super) fn pin_session(&self, fi: usize, tok: &str, at: usize) -> Option<String> {
        let last = tok.rsplit(['.', ':']).next().unwrap_or(tok);
        // C#: the head may be a `using` alias (`Gamma.Tool`, `Gamma::Tool`): the session reads it.
        if (self.files.get(fi)).is_some_and(|(f, _)| f.lang == LangId::CSharp) {
            let first = tok.split(['.', ':']).next().unwrap_or(tok);
            let alias = (self.files.get(fi)).and_then(|(f, _)| {
                (f.imports.iter()).find(|i| i.local_name == first && i.original_name != first)
            });
            if self.repo.contains(last) || alias.is_some() {
                // An alias of a type is that type, written in full.
                let of = alias.filter(|_| tok == first);
                let pin = (self.session?)(fi, of.map_or(tok, |i| i.module_path.as_str()), at);
                return pin.or_else(|| Some(of?.original_name.clone()));
            }
            return tok.contains("::").then(|| last.to_string());
        }
        // `TestAllTypes.Builder` of an imported type the repository does not declare: a
        // member type of an outside type.
        if let Some((first, _)) = tok.split_once('.')
            && !self.repo.contains(first)
            && !self.imports_of(fi, first).is_empty()
        {
            return Some(format!("{last}@{LIB}"));
        }
        match self.repo.contains(last) {
            true => (self.session?)(fi, tok, at),
            false => None,
        }
    }

    /// C++: the twin a type name `tok` (maybe qualified) written at byte `at` of `fi` means,
    /// pinned `Name@ns` (`Name@_any` when nothing decides); `None` for a name of no twins.
    /// Pin(fi, n, n@k) <- Flag(5), Twin(n), Written(fi, q::n, at), LookupNs(fi, q, at, n, k).
    /// Pin(fi, n, n@k) <- Flag(5), Twin(n), Written(fi, n, at), Decide(fi, n, at, k).
    /// Pin(fi, n, n@_any) <- Flag(5), Twin(n), Written(fi, n, at), !Decide(fi, n, at, _).
    pub(super) fn pin_cxx(&self, fi: usize, tok: &str, at: usize) -> Option<String> {
        let (qual, n) = match tok.rsplit_once("::") {
            Some((q, n)) => (Some(q), n),
            None => (None, tok),
        };
        let cands = self.ns_of.get(n).filter(|_| self.twins.contains(n))?;
        let k = match qual {
            Some(q) => self.lookup_ns(fi, q, at, n, cands, true),
            None => self.decide_cxx(fi, n, at, cands),
        };
        Some(format!("{n}@{}", k.as_deref().unwrap_or(ANY)))
    }

    /// Which namespace of `cands` the namespace name `q` written at byte `at` of `fi` names for
    /// the type `n`, as C++ looks up its first component: from the enclosing namespace outward to
    /// the global one (only that behind a leading `::`), the first declaring `n` in a file `fi`
    /// sees; else (`fuzzy`) the hand-written match.
    /// A namespace alias written before `at` stands for its namespace, looked up where it is.
    /// LookupNs(fi, a.r, at, n, k) <- NsAlias(fi, b, a, w), (b < at), LookupNs(fi, w.r, b, n, k).
    /// LookupNs(fi, ::q, at, n, q) <- NsOf(n, q).
    /// LookupNs(fi, q, at, n, e.q) <- Enclosing(fi, at, e), NsOf(n, e.q), SeenIn(fi, n, e.q),
    ///     !(Enclosing(fi, at, e2), (len(e2) > len(e)), NsOf(n, e2.q), SeenIn(fi, n, e2.q)).
    /// LookupNs(fi, q, at, n, k) <- Fuzzy, !(Enclosing(fi, at, e), NsOf(n, e.q), SeenIn(..)),
    ///     (!q.starts_with("::")), MatchNs(q, k).
    fn lookup_ns(
        &self,
        fi: usize,
        q: &str,
        at: usize,
        n: &str,
        cands: &[String],
        fuzzy: bool,
    ) -> Option<String> {
        let q = q.replace("::", ".");
        let (head, rest) = q.split_once('.').unwrap_or((&q, ""));
        // shortcut: a namespace alias counts to the file's end, not its block's; scope it if a
        // block-local alias shadowing a namespace name ever shows up.
        let alias = (self.scopes.get(fi).into_iter().flat_map(|s| &s.ns_aliases))
            .rfind(|(b, a, _)| *b < at && a == head && !head.is_empty());
        if let Some((b, _, w)) = alias {
            let w = if rest.is_empty() {
                w.clone()
            } else {
                format!("{w}.{rest}")
            };
            return self.lookup_ns(fi, &w, *b, n, cands, fuzzy);
        }
        if let Some(g) = q.strip_prefix('.') {
            return cands.iter().find(|k| *k == g).cloned();
        }
        let mut e = Some(ns_in(self.scopes.get(fi), at));
        while let Some(x) = e {
            let k = match x == GLOBAL {
                true => q.clone(),
                false => format!("{x}.{q}"),
            };
            if cands.contains(&k) && self.seen_in(fi, n, &k) {
                return Some(k);
            }
            e = match x.rsplit_once('.') {
                Some((outer, _)) => Some(outer.to_string()),
                None => (x != GLOBAL).then(|| GLOBAL.to_string()),
            };
        }
        fuzzy.then(|| match_ns(&q, cands)).flatten()
    }

    /// SeenIn(fi, n, k) <- TypeDef(fj, n), NamespaceAt(fj, _, k), Sees(fi, fj).
    /// A file that sees no declaration of `n` sees any: it includes it in a way the scanner
    /// does not follow (`#include <..>`, another include root).
    /// SeenIn(fi, n, k) <- NsOf(n, k), !(TypeDef(fj, n), Sees(fi, fj)).
    fn seen_in(&self, fi: usize, n: &str, k: &str) -> bool {
        let ds = self.ns_decl.get(n).map_or(&[][..], Vec::as_slice);
        let seen: Vec<&str> = (ds.iter())
            .filter(|(fj, _)| self.sees(fi, *fj))
            .map(|(_, x)| x.as_str())
            .collect();
        seen.is_empty() || seen.contains(&k)
    }

    /// Which namespace of `cands` the bare name `n` written at byte `at` of `fi` means, as the
    /// hand-written resolver decides it (`twins.rs` `decide_home`), in the order of C++ lookup:
    /// Decide(fi, n, at, k) <- TypeAround(fi, n, at, t), NsOf(t, k).
    /// Here(fi, n, at, x, x) <- Enclosing(fi, at, x), (x != global), NsOf(n, x), SeenIn(fi, n, x).
    /// Here(fi, n, at, x, k) <- Enclosing(fi, at, x), (x != global), UsingNamespace(fi, w, b, at),
    ///     LookupNs(fi, w, b, n, k), (x == CommonNs(NamespaceAt(fi, b), k)).
    /// Decide(fi, n, at, k) <- !TypeAround(..), Here(fi, n, at, x, k), !(Here(fi, n, at, x, k2),
    ///     k2 != k), !(Here(fi, n, at, x2, _), x2 inside x).
    /// Decide(fi, n, at, k) <- !TypeAround(..), !Enclosed(..), OwnTypes(fi, n) = {k}.
    /// Decide(fi, n, at, k) <- !OwnType(fi, n), !Enclosed(..), Import(fi, n, _, q::n), MatchNs(q, k).
    /// Decide(fi, n, at, global) <- !OwnType(fi, n), !Enclosed(..), !Imported(fi, n), NsOf(n, global).
    /// Decide(fi, n, at, k) <- ..., UsingNamespace(fi, w, b, at), LookupNs(fi, w, b, n, k),
    ///     (exactly one).
    fn decide_cxx(&self, fi: usize, n: &str, at: usize, cands: &[String]) -> Option<String> {
        let (f, _) = self.files.get(fi)?;
        let lines = self.scopes.get(fi);
        let own: Vec<&TypeDef> = f.types.iter().filter(|t| t.name == n).collect();
        let around = (own.iter())
            .filter(|t| t.span.start_byte <= at && at < t.span.end_byte)
            .max_by_key(|t| t.span.start_byte);
        if let Some(t) = around {
            return Some(ns_in(lines, t.span.start_byte));
        }
        // The enclosing namespace and those around it hide the file's own type of another
        // namespace and a `using ns::T` at the top level (g++'s lookup), which in turn win over
        // the global namespace; a namespace's declaration only in a file this one does not see
        // hides nothing. A `using namespace w;` brings `w`'s names into the innermost namespace
        // around both the directive and `w`.
        let via: Vec<(String, String)> = (self.opened(fi, at))
            .filter_map(|(b, w)| {
                let k = self.lookup_ns(fi, w, b, n, cands, false)?;
                Some((common_ns(&ns_in(lines, b), &k), k))
            })
            .collect();
        let here = ns_in(lines, at);
        let mut ns = Some(here.as_str()).filter(|x| *x != GLOBAL);
        while let Some(x) = ns {
            let mut hits: Vec<&str> = (via.iter())
                .filter(|(l, _)| l == x)
                .map(|(_, k)| k.as_str())
                .collect();
            if cands.iter().any(|k| k == x) && self.seen_in(fi, n, x) {
                hits.push(x);
            }
            hits.sort_unstable();
            hits.dedup();
            match hits.as_slice() {
                [] => {}
                [k] => return Some(k.to_string()),
                _ => return None,
            }
            ns = x.rsplit_once('.').map(|(outer, _)| outer);
        }
        let mut ks: Vec<String> = own
            .iter()
            .map(|t| ns_in(lines, t.span.start_byte))
            .collect();
        ks.sort_unstable();
        ks.dedup();
        if let [k] = ks.as_slice() {
            return Some(k.clone());
        }
        if own.is_empty()
            && let Some(im) = f.imports.iter().find(|i| i.local_name == n)
        {
            return (im.module_path.rsplit_once("::")).and_then(|(q, _)| match_ns(q, cands));
        }
        if cands.iter().any(|k| k == GLOBAL) {
            return Some(GLOBAL.to_string());
        }
        let mut opened: Vec<String> = (self.opened(fi, at))
            .filter_map(|(b, w)| self.lookup_ns(fi, w, b, n, cands, true))
            .collect();
        opened.sort_unstable();
        opened.dedup();
        match opened.as_slice() {
            [k] => Some(k.clone()),
            _ => None,
        }
    }

    /// UsingNamespace(fi, w, b, at): the `using namespace w;` written at byte `b` of `fi`, in
    /// scope at byte `at`.
    fn opened(&self, fi: usize, at: usize) -> impl Iterator<Item = (usize, &str)> {
        let us = self.scopes.get(fi).map_or(&[][..], |s| s.usings.as_slice());
        (us.iter())
            .filter(move |(b, _, e)| *b < at && at < *e)
            .map(|(b, w, _)| (*b, w.as_str()))
    }

    /// C++: what an alias name `tok` (maybe qualified) written at byte `at` of `fi` means, its
    /// chain followed; `None` where no alias of the name is meant. An alias is in scope in its
    /// namespace, through a `using namespace` or a qualifier naming it; one that shares its
    /// name with a declared type is meant only there and in the files that include its header.
    /// A block's alias is meant from it to the block's end, a class member's in the class body,
    /// the innermost before any other; then one of the deepest enclosing namespace.
    /// InScope(fi, at, k) <- (k == global) or Enclosing(fi, at, k) or UsingNamespace(fi, k, at).
    /// Visible(fi, n, at, o, r) <- CxxAlias(n, o, fi, _, (b, e)), (b < at < e), (r = (1, b)).
    /// Visible(fi, n, at, o, (0, 0)) <- CxxAlias(n, o, fa, c, (_, _)), Written(fi, q::n, at),
    ///     MatchNs(q, c), Sees(fi, fa).
    /// Visible(fi, n, at, o, r) <- CxxAlias(n, o, fa, k, none), InScope(fi, at, k),
    ///     (!TypeDef(_, n) or Sees(fi, fa)),
    ///     (r = (0, len(k) + 1) if Enclosing(fi, at, k) else (0, 0)).
    /// AliasAt(fi, n, at, o) <- Visible(fi, n, at, o, r), !(Visible(fi, n, at, _, r2), r2 > r),
    ///     !(Visible(fi, n, at, o2, r), o2 != o).
    /// AliasAt(fi, n, at, o) <- !Local(..), !TypeDef(_, n), CxxAlias(n, o, _, _, none),
    ///     !(CxxAlias(n, o2, _, _, none), o2 != o).
    /// Pin(fi, n, o) <- Flag(5), AliasAt(fi, n, at, o), !Twin(o).   (chains followed)
    fn alias_cxx(&self, fi: usize, tok: &str, at: usize) -> Option<String> {
        let (qual, mut n) = match tok.rsplit_once("::") {
            Some((q, n)) => (Some(q), n),
            None => (None, tok),
        };
        let around: Vec<&str> = (self.scopes.get(fi).into_iter())
            .flat_map(|s| &s.blocks)
            .filter(|(b, e, _)| *b < at && at < *e)
            .map(|(_, _, k)| k.as_str())
            .collect();
        let mut o = None;
        for _ in 0..8 {
            let Some(all) = self.aliases.get(n) else {
                break;
            };
            let in_scope = |k: &String| match qual.filter(|_| o.is_none()) {
                Some("") => k == GLOBAL,
                Some(q) => match_ns(q, std::slice::from_ref(k)).is_some(),
                None => {
                    k == GLOBAL
                        || around.contains(&k.as_str())
                        || self
                            .opened(fi, at)
                            .any(|(_, w)| match_ns(w, std::slice::from_ref(k)).is_some())
                }
            };
            let declared = self.repo.contains(n);
            let unqualified = qual.filter(|_| o.is_none()).is_none();
            // The innermost scope that has the name hides the others: a block or a class body
            // (the one starting last), then the deepest enclosing namespace (a longer path),
            // then the rest.
            let ranked: Vec<((u8, usize), &str)> = (all.iter())
                .filter_map(|(t, fa, k, l)| match l {
                    Some((b, e)) if unqualified => {
                        (*fa == fi && *b < at && at < *e).then_some(((1, *b), *t))
                    }
                    Some(_) if !k.is_empty() && in_scope(k) && self.sees(fi, *fa) => {
                        Some(((0, 0), *t))
                    }
                    Some(_) => None,
                    None if in_scope(k) && (!declared || self.sees(fi, *fa)) => {
                        let inner = unqualified && around.contains(&k.as_str());
                        Some(((0, if inner { k.len() + 1 } else { 0 }), *t))
                    }
                    None => None,
                })
                .collect();
            let top = ranked.iter().map(|r| r.0).max();
            let meant: Vec<&str> = (ranked.iter())
                .filter(|r| Some(r.0) == top)
                .map(|r| r.1)
                .collect();
            let meant = match meant.is_empty() && !declared {
                true => (all.iter().filter(|(.., l)| l.is_none()))
                    .map(|(t, ..)| *t)
                    .collect(),
                false => meant,
            };
            match meant.split_first() {
                Some((&t, rest)) if rest.iter().all(|&r| r == t) && t != n => {
                    o = Some(t);
                    n = t;
                }
                _ => break,
            }
        }
        o.filter(|o| !self.twins.contains(o)).map(str::to_string)
    }

    /// Sees(fi, fa): `fi` is `fa` or includes it, maybe through other headers.
    fn sees(&self, fi: usize, fa: usize) -> bool {
        let (mut seen, mut todo) = (HashSet::from([fi]), vec![fi]);
        while let Some(x) = todo.pop() {
            if x == fa {
                return true;
            }
            let next = self.includes.get(x).into_iter().flatten();
            todo.extend(next.filter(|&&j| seen.insert(j)));
        }
        false
    }

    pub(super) fn loaded(&self, p: &Path) -> Option<usize> {
        self.by_path.get(p).copied()
    }

    /// The directory a file's child modules live in.
    fn mod_dir(&self, fi: usize) -> Option<PathBuf> {
        let p = &self.files.get(fi)?.0.path;
        let stem = p.file_stem()?.to_str()?;
        Some(match stem {
            "mod" | "lib" | "main" => p.parent()?.to_path_buf(),
            _ => p.parent()?.join(stem),
        })
    }

    /// `RepoModule(fi, n)`: `n`, a path's first segment in `fi`, names a module of the
    /// repository: `crate`, `self`, `super`, a loaded child or crate-root module file, or an
    /// import of a loaded one (`use app::util`). Not an outside crate's (`pcre2::escape`).
    pub(super) fn names_module(&self, fi: usize, n: &str) -> bool {
        if matches!(n, "crate" | "self" | "super") {
            return true;
        }
        let file = |d: Option<PathBuf>| {
            d.is_some_and(|d| {
                let m = d.join(n);
                [m.with_extension("rs"), m.join("mod.rs")]
                    .iter()
                    .any(|p| self.loaded(p).is_some())
            })
        };
        let imported = |(f, _): &(&FileFacts, &str)| {
            (f.imports.iter().filter(|i| i.local_name == n)).any(|i| {
                let segs: Vec<&str> = i.module_path.split("::").collect();
                !self.module_files(fi, &segs).is_empty()
            })
        };
        file(self.mod_dir(fi))
            || file(self.crate_dir(fi))
            || self.files.get(fi).is_some_and(imported)
    }

    /// The crate root's directory: the nearest with a loaded `lib.rs`/`main.rs`, or named `src`;
    /// a file in neither (an integration test) is its own crate root.
    fn crate_dir(&self, fi: usize) -> Option<PathBuf> {
        let p = &self.files.get(fi)?.0.path;
        p.ancestors()
            .skip(1)
            .find(|a| {
                self.loaded(&a.join("lib.rs")).is_some()
                    || self.loaded(&a.join("main.rs")).is_some()
                    || a.file_name().is_some_and(|n| n == "src")
            })
            .or_else(|| p.parent())
            .map(Path::to_path_buf)
    }

    /// The loaded files of module path `segs` written in file `fi`.
    pub(super) fn module_files(&self, fi: usize, segs: &[&str]) -> Vec<usize> {
        // shortcut: a crate-root re-export (`pub extern crate grep_searcher as searcher;`) is
        // not followed, so `grep::searcher::T` stays probable; follow it when the loader also
        // loads the crate roots a path names.
        let at = |dir: &Path, rest: &[&str]| -> Vec<usize> {
            let mut d = dir.to_path_buf();
            for s in rest {
                d.push(s);
            }
            let cands = match rest.is_empty() {
                // `super` of `shapes/circle.rs` is `shapes.rs` too.
                true => vec![
                    d.join("mod.rs"),
                    d.join("lib.rs"),
                    d.join("main.rs"),
                    d.with_extension("rs"),
                ],
                false => vec![d.with_extension("rs"), d.join("mod.rs")],
            };
            cands.iter().filter_map(|c| self.loaded(c)).collect()
        };
        match segs.first().copied() {
            Some("crate") => self
                .crate_dir(fi)
                .map_or_else(Vec::new, |d| at(&d, &segs[1..])),
            Some("self") if segs.len() == 1 => vec![fi],
            Some("self") => self
                .mod_dir(fi)
                .map_or_else(Vec::new, |d| at(&d, &segs[1..])),
            Some("super") => {
                let ups = segs.iter().take_while(|s| **s == "super").count();
                let mut d = self.mod_dir(fi);
                for _ in 0..ups {
                    d = d.and_then(|d| d.parent().map(Path::to_path_buf));
                }
                d.map_or_else(Vec::new, |d| at(&d, &segs[ups..]))
            }
            Some(first) => {
                // A child of the file's own module (2018 paths), one of the crate root's (2015).
                for d in [self.mod_dir(fi), self.crate_dir(fi)].into_iter().flatten() {
                    let own = at(&d, segs);
                    if !own.is_empty() {
                        return own;
                    }
                }
                // Another crate's, by its path's tail in a crate the first segment names; a
                // crate root the loader did not reach is no file, never another loaded one.
                let dashed = first.replace('_', "-");
                let of_crate = |i: usize| {
                    (self.ctx.get(i))
                        .is_some_and(|c| c.crates.iter().any(|n| *n == first || *n == dashed))
                };
                let tail: PathBuf = segs.iter().skip(1).collect();
                let key = match segs.len() {
                    1 => Some(OsStr::new("lib")),
                    _ => tail.file_name(),
                };
                let cands: Vec<usize> = match key {
                    Some(k) => self.by_stem.get(k).cloned().unwrap_or_default(),
                    None => (0..self.files.len()).collect(),
                };
                (cands.into_iter())
                    .filter(|&i| {
                        of_crate(i)
                            && self.files.get(i).is_some_and(|(f, _)| {
                                let p = &f.path;
                                match segs.len() {
                                    1 => p.ends_with("lib.rs"),
                                    _ => {
                                        p.with_extension("").ends_with(&tail)
                                            || p.ends_with(tail.join("mod.rs"))
                                    }
                                }
                            })
                    })
                    .collect()
            }
            None => Vec::new(),
        }
    }

    /// `Means(fi, n, o, fk)`: the declarations (name, file) the name `n` written in `fi` means.
    fn means(&self, fi: usize, n: &'a str) -> Vec<(&'a str, usize)> {
        let start = (fi, n);
        if let Some(hit) = (self.meant.try_borrow().ok()).and_then(|m| m.get(&start).cloned()) {
            return hit;
        }
        // Memoised per (file, name) for the run, and the pairs of one cycle of re-exports
        // (modules globbing each other) mean the same: each strongly connected component is
        // resolved once (Tarjan's algorithm, iterative), so the walk is linear in the imports
        // it follows where a walk from every start was cubic.
        let done = |x: &(usize, &'a str)| self.meant.try_borrow().is_ok_and(|m| m.contains_key(x));
        // Per pair on the walk: its visit index and lowest index reached, and where it leads.
        let mut low: HashMap<(usize, &'a str), (usize, usize)> = HashMap::from([(start, (0, 0))]);
        let mut next_of = HashMap::from([(start, self.means_next(fi, n))]);
        let mut stack = vec![start];
        let mut frames = vec![(start, 0)];
        while let Some(&(v, at)) = frames.last().filter(|_| !done(&start)) {
            if let Some(w) = next_of.get(&v).and_then(|ws| ws.get(at)).copied() {
                if let Some(top) = frames.last_mut() {
                    top.1 += 1;
                }
                if done(&w) {
                    continue;
                }
                match low.get(&w).copied() {
                    // Visited, not done: on the stack, in the component being built.
                    Some((k, _)) => {
                        if let Some(e) = low.get_mut(&v) {
                            e.1 = e.1.min(k);
                        }
                    }
                    None => {
                        low.insert(w, (low.len(), low.len()));
                        next_of.insert(w, self.means_next(w.0, w.1));
                        stack.push(w);
                        frames.push((w, 0));
                    }
                }
                continue;
            }
            frames.pop();
            let (k, l) = low.get(&v).copied().unwrap_or_default();
            if let Some(e) = frames.last().and_then(|(p, _)| low.get_mut(p)) {
                e.1 = e.1.min(l);
            }
            if l != k {
                continue;
            }
            // `v` roots a component: its declarations and what its pairs lead to outside it.
            let pos = stack.iter().rposition(|x| *x == v).unwrap_or(0);
            let comp = stack.split_off(pos);
            let mut out = Vec::new();
            if let Ok(m) = self.meant.try_borrow() {
                for x in &comp {
                    // `type Res<T> = Result<T, Error>` leads to a wrapper no file declares.
                    let of = (self.files.get(x.0).into_iter())
                        .flat_map(|f| &f.0.generics.rust_wraps)
                        .find(|(a, w)| {
                            a == x.1
                                && WRAPPERS.contains(&w.as_str())
                                && !self.repo.contains(w.as_str())
                        });
                    out.extend(of.map(|(_, w)| (w.as_str(), x.0)));
                    if self.decl.contains(x) {
                        out.push((x.1, x.0));
                    }
                    let ws = next_of.get(x).into_iter().flatten();
                    out.extend(ws.filter_map(|w| m.get(w)).flatten());
                }
            }
            out.sort_unstable();
            out.dedup();
            if let Ok(mut m) = self.meant.try_borrow_mut() {
                m.extend(comp.into_iter().map(|x| (x, out.clone())));
            }
        }
        (self.meant.try_borrow().ok())
            .and_then(|m| m.get(&start).cloned())
            .unwrap_or_default()
    }

    /// The pairs (file, name) the name `n` written in `fi` leads to: an import's target in its
    /// module's files or, not imported, the name in each module the file globs; none from a
    /// declaration.
    fn means_next(&self, fi: usize, n: &'a str) -> Vec<(usize, &'a str)> {
        let mut next = Vec::new();
        if self.files.get(fi).is_none() || self.decl.contains(&(fi, n)) {
            return next;
        }
        let mut imported = false;
        for im in self.imports_of(fi, n) {
            imported = true;
            let o = im.original_name.as_str();
            let segs: Vec<&str> = im.module_path.split("::").collect();
            match segs.split_last() {
                Some((_, m)) if !m.is_empty() => {
                    let to = self.module_files(fi, m).into_iter();
                    next.extend(to.filter(|&fj| fj != fi || o != n).map(|fj| (fj, o)));
                }
                _ if o != n => next.push((fi, o)),
                _ => {}
            }
        }
        if !imported {
            for im in self.imports_of(fi, "*") {
                let segs: Vec<&str> = im.module_path.split("::").collect();
                let to = self.module_files(fi, &segs).into_iter();
                next.extend(to.filter(|&j| j != fi).map(|fj| (fj, n)));
            }
        }
        next
    }

    /// The imports of `fi` naming `n`, in order.
    pub(super) fn imports_of(&self, fi: usize, n: &str) -> &[&'a Import] {
        (self.imports.get(fi).and_then(|m| m.get(n))).map_or(&[], Vec::as_slice)
    }

    /// `Pin(fi, n, p)`: what the type name `n` written in `fi` becomes, when it changes.
    pub(super) fn pin(&self, fi: usize, n: &str) -> Option<String> {
        memo(&self.pinned, fi, n, || self.pin_once(fi, n))
    }

    fn pin_once(&self, fi: usize, n: &str) -> Option<String> {
        let im = self.imports_of(fi, n).first().copied();
        if !self.twins.contains(n) && im.is_none() {
            return None;
        }
        let key = (self.repo.get(n).copied()).or(im.map(|i| i.local_name.as_str()))?;
        let ms = self.means(fi, key);
        let orig = ms
            .first()
            .map(|m| m.0)
            .or(im.map(|i| i.original_name.as_str()))?;
        // `type Res<E> = Result<View, E>`: `Res<Fail>` holds no `Fail`.
        if ms.is_empty()
            && WRAPPERS.contains(&orig)
            && im.is_some_and(|i| i.module_path == orig && i.original_name == orig)
        {
            return None;
        }
        let ext = self.ctx.get(fi).is_some_and(|c| c.external.contains(n));
        if ext && !self.decl.contains(&(fi, n)) && self.repo.contains(orig) {
            return Some(format!("{orig}@{LIB}"));
        }
        if self.twins.contains(orig) {
            return Some(match ms.as_slice() {
                [(_, fk)] => format!("{orig}@{fk}"),
                _ => format!("{orig}@{ANY}"),
            });
        }
        (orig != n).then(|| orig.to_string())
    }

    /// A qualified name (`crate::a::Error`, `io::Error`): its module's declaration, another
    /// crate's (`std::`, an import from another crate), or an undecided twin.
    pub(super) fn pin_path(&self, fi: usize, path: &str) -> Option<String> {
        memo(&self.pinned_paths, fi, path, || {
            self.pin_path_once(fi, path)
        })
    }

    fn pin_path_once(&self, fi: usize, path: &str) -> Option<String> {
        let segs: Vec<&str> = path.split("::").collect();
        let (n, m) = segs.split_last()?;
        if !self.repo.contains(n) || m.is_empty() {
            return None;
        }
        let first = *m.first()?;
        let ext = matches!(first, "std" | "core" | "alloc")
            || self.ctx.get(fi).is_some_and(|c| c.external.contains(first));
        if ext {
            return Some(format!("{n}@{LIB}"));
        }
        // `a::Error` with `use crate::a;`: the module the import names.
        let mut full: Vec<&str> = Vec::new();
        if let Some(im) = self.imports_of(fi, first).first() {
            full.extend(im.module_path.split("::"));
            full.extend(m.iter().skip(1));
        } else {
            full.extend(m);
        }
        let n = self.repo.get(*n).copied()?;
        let mut ms: Vec<(&str, usize)> = (self.module_files(fi, &full).into_iter())
            .flat_map(|fj| self.means(fj, n))
            .collect();
        ms.dedup();
        if !self.twins.contains(n) {
            return None;
        }
        Some(match ms.as_slice() {
            [(o, fk)] => format!("{o}@{fk}"),
            _ => format!("{n}@{ANY}"),
        })
    }

    /// `Elsewhere(fi)`: files whose receiver-less calls of `m` mean their own function, not
    /// the one in file `home`.
    /// Elsewhere(fi) <- Home(h), (fi != h), FnIn(fi, m).
    /// Elsewhere(fi) <- Home(h), (fi != h), Import(fi, m, _, p), ModuleFile(fi, p, _),
    ///     !ModuleFile(fi, p, h).
    pub(super) fn elsewhere(&self, home: usize, m: &str) -> HashSet<usize> {
        if self.go {
            return self.go_elsewhere(&[home]);
        }
        // Dart: a bare call names the function its library declares, else an unprefixed
        // import's, as the combinators let it through.
        // Elsewhere(fi) <- Flag(dart), Home(h), (lib(fi) != lib(h)), FnIn(lib(fi), m).
        // Elsewhere(fi) <- Flag(dart), Home(h), (lib(fi) != lib(h)), !(Sees(fi, lib(h)), Admits(m)).
        if self.dart {
            let lib = |i: usize| self.ctx.get(i).map(|c| c.lib.as_str());
            let hl = lib(home);
            let declares = |l: Option<&str>| {
                (l.and_then(|l| self.by_lib.get(l)).into_iter().flatten()).any(|&j| {
                    (self.files.get(j)).is_some_and(|f| {
                        (f.0.symbols.iter()).any(|s| s.name == m && s.owner_type.is_none())
                    })
                })
            };
            let sees = |i: usize| {
                (self.ctx.get(i).into_iter().flat_map(|c| &c.dart))
                    .any(|l| l.prefix.is_empty() && l.key() == hl && l.admits(m))
            };
            return (0..self.files.len())
                .filter(|&i| lib(i) != hl && (declares(lib(i)) || !sees(i)))
                .collect();
        }
        let own = |fi: usize, f: &FileFacts| {
            let free = |s: &crate::ir::SymbolDef| {
                s.name == m && s.owner_type.is_none() && s.kind == SymbolKind::Function
            };
            f.symbols.iter().any(free)
                || (f.imports.iter().filter(|im| im.local_name == m)).any(|im| {
                    let segs: Vec<&str> = im.module_path.split("::").collect();
                    let fs = (segs.split_last())
                        .map_or_else(Vec::new, |(_, p)| self.module_files(fi, p));
                    !fs.is_empty() && !fs.contains(&home)
                })
        };
        (self.files.iter().enumerate())
            .filter(|&(fi, (f, _))| fi != home && own(fi, f))
            .map(|(fi, _)| fi)
            .collect()
    }

    /// Go: a bare call names its own package's function, or a dot import's: files of no
    /// package of `homes` (an external test package `package svc_test` is another package of
    /// the directory, a `//go:build ignore` file its own) call none of theirs.
    /// Elsewhere(fi) <- Flag(go), Home(h), (pkg(fi) != pkg(h)), !PkgOf(fi, ".", dir(h)).
    pub(super) fn go_elsewhere(&self, homes: &[usize]) -> HashSet<usize> {
        let pkg = |i: usize| self.files.get(i).map(|f| go_pkg(f.0, f.1));
        let hs: Vec<_> = (homes.iter())
            .map(|&h| (pkg(h), self.files.get(h).and_then(|f| f.0.path.parent())))
            .collect();
        (0..self.files.len())
            .filter(|&i| {
                let p = pkg(i);
                let dots = self.ctx.get(i).map_or(&[][..], |c| c.pkgs.as_slice());
                !(hs.iter()).any(|(hp, hd)| {
                    *hp == p || dots.iter().any(|(l, d)| l == "." && d.as_deref() == *hd)
                })
            })
            .collect()
    }

    /// Rust: a prelude type name the module neither imports nor declares is std's.
    /// Pin(fi, n, n@_lib) <- Flag(4), Prelude(n), RepoType(n), At(fi, pos), !ModImport(fi, pos, n),
    ///     !ModImport(fi, pos, "*"), !ModDecl(fi, pos, n).
    fn std_prelude(&self, fi: usize, tok: &str, pos: usize) -> bool {
        const PRELUDE: &[&str] = &["Box", "Option", "Result", "String", "Vec"];
        let Some((f, _)) = self.files.get(fi).filter(|(f, _)| f.lang == LangId::Rust) else {
            return false;
        };
        let here = mod_at(f, pos);
        PRELUDE.contains(&tok)
            && self.repo.contains(tok)
            && !mod_imports(f, pos).any(|i| i.local_name == tok || i.local_name == "*")
            && !(f.types.iter()).any(|t| {
                t.name == tok
                    && self.decl.contains(&(fi, tok))
                    && mod_at(f, t.span.start_byte) == here
            })
    }

    /// Rust: the alias of a type with arguments that `n` written in `fi` leads to, and its file;
    /// none when two declarations of it (`cfg`) differ, or a type may be meant.
    fn rust_alias(&self, fi: usize, n: &str, pos: usize) -> Option<(usize, &'a RustAlias)> {
        let mut at = vec![(fi, *self.rust_aliases.get(n)?)];
        let of = |fi: usize| self.files.get(fi).map(|f| f.0);
        let one_of = |mut found: Vec<(usize, &'a RustAlias)>| {
            let one = found.pop()?;
            (found
                .iter()
                .all(|(_, a)| (&a.1, &a.2) == (&one.1.1, &one.1.2)))
            .then_some(one)
        };
        let own = |fi: usize, n: &str| -> Vec<(usize, &'a RustAlias)> {
            let all = of(fi).map(|f| &f.generics.rust_aliases);
            (all.into_iter().flatten().filter(|a| a.0 == n))
                .map(|a| (fi, a))
                .collect()
        };
        // Its own module's; another module's of the file only where an import may bring it.
        let f = of(fi)?;
        let (here, other): (Vec<_>, Vec<_>) =
            (own(fi, n).into_iter()).partition(|(_, a)| mod_at(f, a.3) == mod_at(f, pos));
        if !here.is_empty() {
            return one_of(here);
        }
        if f.types.iter().any(|t| t.name == n) {
            return None;
        }
        if !other.is_empty()
            && mod_imports(f, pos).any(|i| i.local_name == n || i.local_name == "*")
        {
            return one_of(other);
        }
        for step in 0..8 {
            let found: Vec<_> = (at.iter().filter(|_| step > 0))
                .flat_map(|&(fi, n)| own(fi, n))
                .collect();
            let typed = |&(fi, n): &(usize, &str)| {
                of(fi).is_some_and(|f| f.types.iter().any(|t| t.name == n))
            };
            if !found.is_empty() {
                return one_of(found).filter(|_| !at.iter().any(typed));
            }
            at = (at.iter())
                .flat_map(|&(fi, n)| self.means_next(fi, n))
                .collect();
        }
        None
    }

    /// What `n` with the arguments that start `rest` stands for, and the length of those:
    /// `Shared<View>` of `type Shared<T> = Arc<Mutex<T>>` is `Arc<Mutex<View>>`.
    fn unaliased(&self, fi: usize, n: &str, rest: &str, pos: usize) -> Option<(String, usize)> {
        let (home, (_, params, of, at)) = self.rust_alias(fi, n, pos)?;
        // shortcut: an alias of an alias is followed 4 times, so one that leads to itself ends.
        let depth = self.alias_depth.get();
        if depth == 4 {
            return None;
        }
        let args = rest.strip_prefix('<').and_then(|r| {
            let mut depth = 1;
            let end = r.char_indices().find(|(i, c)| {
                depth += i32::from(*c == '<') - i32::from(*c == '>' && !r[..*i].ends_with('-'));
                depth == 0
            })?;
            Some(&r[..end.0])
        });
        let given: Vec<String> = (split_top_level(args.unwrap_or(""), ',').into_iter())
            .map(|a| a.trim())
            .filter(|a| !a.is_empty() && !a.starts_with('\''))
            .map(|a| self.rewrite(fi, a, pos).unwrap_or_else(|| a.to_string()))
            .collect();
        self.alias_depth.set(depth + 1);
        let of = self.rewrite(home, of, *at).unwrap_or_else(|| of.clone());
        self.alias_depth.set(depth);
        let by: Vec<(&str, &str)> = (params.iter().map(String::as_str))
            .zip(given.iter().map(String::as_str))
            .collect();
        let of = tparam_subst(&of, &by).unwrap_or(of);
        Some((of, args.map_or(0, |a| a.len() + 2)))
    }

    /// Type text `t` written in `fi` with its names pinned; `None` when nothing changes.
    pub(super) fn rewrite(&self, fi: usize, t: &str, pos: usize) -> Option<String> {
        let is_tok = |c: char| {
            c.is_alphanumeric()
                || c == '_'
                || c == ':'
                || (self.go || self.dart || self.session.is_some()) && c == '.'
        };
        // Built only once a name changes: most texts pin nothing.
        let mut out: Option<String> = None;
        // `t[..copied]` is in `out`; `t[..at]` is scanned.
        let (mut copied, mut at) = (0, 0);
        while let Some(start) =
            (t.get(at..)).and_then(|r| r.find(|c: char| c.is_alphabetic() || c == '_'))
        {
            let start = at + start;
            let tail = &t[start..];
            let end = tail.find(|c: char| !is_tok(c)).unwrap_or(tail.len());
            let tok = tail[..end].trim_end_matches([':', '.']);
            let last = tok.rsplit("::").next().unwrap_or(tok);
            // C++ `::util::T`: the global namespace's.
            let full = match self.cxx && t[..start].ends_with("::") {
                true => t.get(start - 2..start + tok.len()).unwrap_or(tok),
                false => tok,
            };
            let alias = match tok.contains("::") || self.rust_aliases.is_empty() {
                true => None,
                false => self.unaliased(fi, tok, &t[start + tok.len()..], pos),
            };
            let taken = alias.as_ref().map_or(0, |a| a.1);
            let new = match tok.contains("::") {
                _ if alias.is_some() => alias.map(|a| a.0),
                _ if self.go => memo(&self.pinned, fi, tok, || self.pin_go(fi, tok)),
                _ if self.dart => memo(&self.pinned, fi, tok, || self.pin_dart(fi, tok)),
                _ if self.session.is_some() => self.pin_session(fi, tok, pos),
                _ if self.cxx && self.twins.contains(last) => self.pin_cxx(fi, full, pos),
                _ if self.cxx && self.aliases.contains_key(last) => self.alias_cxx(fi, full, pos),
                true => self.pin_path(fi, tok),
                false if self.std_prelude(fi, tok, pos) => Some(format!("{tok}@{LIB}")),
                false => self.pin(fi, tok),
            };
            at = start + tok.len() + taken;
            if let Some(r) = new {
                let o = out.get_or_insert_with(String::new);
                o.push_str(&t[copied..start]);
                o.push_str(&r);
                copied = at;
            }
        }
        out.map(|mut o| {
            o.push_str(&t[copied..]);
            o
        })
    }
}

/// `f()` for name `n` written in file `fi`, memoised in `cell`; a hit allocates no key.
fn memo(
    cell: &RefCell<Pinned>,
    fi: usize,
    n: &str,
    f: impl FnOnce() -> Option<String>,
) -> Option<String> {
    let hit = (cell.try_borrow().ok()).and_then(|m| m.get(&fi).and_then(|by| by.get(n)).cloned());
    if let Some(hit) = hit {
        return hit;
    }
    let out = f();
    if let Ok(mut m) = cell.try_borrow_mut() {
        m.entry(fi).or_default().insert(n.to_string(), out.clone());
    }
    out
}

/// A type impact put back after a diff removed it: placed on line 0, where no use can sit.
pub(super) fn readded(t: &TypeDef) -> bool {
    t.span.start_line == 0
}
