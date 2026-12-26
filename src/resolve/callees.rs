//! Where an outgoing call goes: the repository definition a call site runs, for `code_explore`
//! callees and `impact`'s calls from changed lines.

use super::*;
use std::collections::HashSet;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

use serde::Serialize;

use super::names::code_lang;
use super::{QuerySession, arity_fits, eq_name, in_module, is_module_import, module_dir_name};
use crate::ir::{
    CallSite, FileFacts, LangId, MOD_PRIVATE, ReceiverExpr, Span, SymbolDef, SymbolKind,
    normalize_type_name,
};
use crate::lang::all_extensions;
use crate::search::{
    cached_source_files, filter_paths_matching, find_candidate_files, prescan_patterns,
    regex_escape, word_edges, word_pattern,
};

/// Distinct calls one `impact` resolves: each may open a few files.
pub const MAX_CALLEE_LOOKUPS: usize = 30;
/// Files opened per type or name when looking for a definition outside the loaded ones.
const MAX_CALLEE_FILES: usize = 8;
/// Files opened for the definitions of all calls an overview lists.
const MAX_OVERVIEW_FILES: usize = 60;
/// Definitions shown for a call that does not tell them apart; more means no answer.
const MAX_CALLEE_CANDIDATES: usize = 3;
/// Ancestors searched for an inherited method.
const MAX_ANCESTORS: usize = 8;
const MAX_SIGNATURE_CHARS: usize = 120;

/// A repository definition a call runs.
#[derive(Debug, Clone, Serialize)]
pub struct CalleeDef {
    /// `Owner.name`, or the bare name of a free function or type.
    pub name: String,
    pub path: String,
    pub start_line: usize,
    pub end_line: usize,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub signature: String,
    /// The (first) line calling it.
    pub line: usize,
    /// One of up to `MAX_CALLEE_CANDIDATES` definitions the call may mean (overloads of one
    /// arity, same-named functions): not a resolved fact.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub candidate: bool,
    /// `impact` only: the definition's file is not part of the change.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub outside_diff: Option<bool>,
    /// The `callees` entry (`Repo.save()`) this locates.
    #[serde(skip)]
    pub callee: String,
}

/// A definition found for a call, before it becomes a `CalleeDef`.
#[derive(Clone)]
pub(super) struct CalleeHit {
    pub path: PathBuf,
    pub name: String,
    pub span: Span,
    pub signature: String,
    /// The call's argument count fits its parameters (always true for a type).
    pub fits: bool,
}

/// `Owner.m` in `src/Owner.java` reads `m`: the file already names the owner.
pub(crate) fn short_name<'a>(name: &'a str, path: &str) -> &'a str {
    Path::new(path)
        .file_stem()
        .and_then(|s| s.to_str())
        .and_then(|stem| name.strip_prefix(stem)?.strip_prefix('.'))
        .filter(|rest| !rest.is_empty())
        .unwrap_or(name)
}

/// One line per file: `- path: a():12, B.b():30 `sig``, `home`'s file as `this file`; the
/// candidates of one call share their name, `c():4, :9 [candidates]`. A signature only where
/// `signature` asks for it: name and line locate the rest.
pub(crate) fn write_located(
    out: &mut String,
    defs: &[&CalleeDef],
    home: Option<&str>,
    signature: impl Fn(&CalleeDef) -> bool,
) {
    // Per file: (name, lines, signature, candidate).
    type Entry<'a> = (&'a str, Vec<String>, String, bool);
    let mut files: Vec<(&str, Vec<Entry>)> = Vec::new();
    for d in defs {
        let name = short_name(&d.name, &d.path);
        let sig = match signature(d) && !d.signature.is_empty() {
            true => format!(" `{}`", d.signature),
            false => String::new(),
        };
        let idx = match files.iter().position(|(p, _)| *p == d.path) {
            Some(i) => i,
            None => {
                files.push((&d.path, Vec::new()));
                files.len() - 1
            }
        };
        let entries = &mut files[idx].1;
        match entries.last_mut() {
            Some((n, lines, s, true))
                if d.candidate && *n == name && s.is_empty() && sig.is_empty() =>
            {
                lines.push(format!(":{}", d.start_line));
            }
            _ => entries.push((
                name,
                vec![format!("{name}():{}", d.start_line)],
                sig,
                d.candidate,
            )),
        }
    }
    for (path, entries) in files {
        let label = if home == Some(path) {
            "this file"
        } else {
            path
        };
        let shown: Vec<String> = entries
            .into_iter()
            .map(|(_, lines, sig, candidate)| {
                let tag = match (candidate, lines.len()) {
                    (false, _) => "",
                    (true, 1) => " [candidate]",
                    _ => " [candidates]",
                };
                format!("{}{sig}{tag}", lines.join(", "))
            })
            .collect();
        let _ = writeln!(out, "- {label}: {}", shown.join(", "));
    }
}

/// Languages where a bare `m()` inside a class may be that class's own method.
pub(super) fn implicit_this(lang: LangId) -> bool {
    !matches!(
        lang,
        LangId::Python
            | LangId::TypeScript
            | LangId::JavaScript
            | LangId::Go
            | LangId::Rust
            | LangId::C
            | LangId::Php
            | LangId::Lua
            | LangId::Elixir
            | LangId::Zig
            | LangId::Bash
    )
}

fn short_signature(sig: &str) -> String {
    let s = sig.split_whitespace().collect::<Vec<_>>().join(" ");
    match s.char_indices().nth(MAX_SIGNATURE_CHARS) {
        Some((at, _)) => format!("{}...", &s[..at]),
        None => s,
    }
}

/// The best of the definitions a call may run: the one its argument count fits, else up to
/// `MAX_CALLEE_CANDIDATES` marked as candidates (`true`); none when more remain.
pub(super) fn pick_callee(mut hits: Vec<CalleeHit>) -> (Vec<CalleeHit>, bool) {
    let mut seen = HashSet::new();
    hits.retain(|h| seen.insert((h.path.clone(), h.span.start_line)));
    // A lone definition the argument count does not fit is a guess as well.
    if hits.len() <= 1 {
        let guess = hits.iter().any(|h| !h.fits);
        return (hits, guess);
    }
    let fitting: Vec<CalleeHit> = hits.iter().filter(|h| h.fits).cloned().collect();
    match fitting.len() {
        1 => (fitting, false),
        0 if hits.len() <= MAX_CALLEE_CANDIDATES => (hits, true),
        n if n > 0 && n <= MAX_CALLEE_CANDIDATES => (fitting, true),
        _ => (Vec::new(), false),
    }
}

/// C, C++: the last part of each `#include "dir/x.cpp"`.
fn included_names(src: &str) -> impl Iterator<Item = &OsStr> {
    (src.lines())
        .filter_map(|l| l.trim_start().strip_prefix('#')?.split('"').nth(1))
        .filter_map(|n| Path::new(n).file_name())
}

impl QuerySession {
    /// The type a call's receiver has (`Some`), `None` for a call without receiver; `Err` when
    /// the receiver's type is unknown: a guess is no answer.
    pub(super) fn callee_owner(
        &mut self,
        facts: &FileFacts,
        call: &CallSite,
    ) -> Result<Option<String>, ()> {
        let Some(recv) = &call.receiver else {
            return Ok(None);
        };
        if let Some((ty, _)) = self.resolve_receiver_type(facts, call, recv, 0) {
            let base = normalize_type_name(&ty);
            if self.go_library_type(facts, &ty) {
                return Err(());
            }
            // A library's type named like the repo's runs none of its methods.
            return match super::pin_of(&ty) {
                Some(super::LIBRARY) => Err(()),
                Some(p)
                    if !super::is_marker(p) && self.twin_homes(&base, Some(facts)).is_some() =>
                {
                    Ok(Some(format!("{p}.{base}")))
                }
                _ if self.names_repo_type(facts, &base) == Some(false) => Err(()),
                _ => Ok(Some(base)),
            };
        }
        // `utils.parse()` after `import utils`: a module. (Rust's `storage::open()` has none.)
        // `Store::new()`, `Repo.create()`: no variable of that name, so a type's static member.
        match recv {
            ReceiverExpr::Ident(n) if module_of(facts, n).is_some() => Ok(Some(n.clone())),
            // `billing::Client::make()`: the type, its path aside.
            ReceiverExpr::Ident(n) if normalize_type_name(n).starts_with(char::is_uppercase) => {
                Ok(Some(normalize_type_name(n)))
            }
            _ => Err(()),
        }
    }

    /// Repository definitions `call` of `facts` may run, given its receiver's type `owner`: the
    /// method of that type or its nearest ancestor that declares it (for an interface, the
    /// interface's: the contract the caller relies on), the enclosing type's own method, a
    /// constructor (or the type when it declares none), or a free function, nearest to the
    /// caller first. With `load`, files that name the type or callee are opened too (one scan
    /// cache serves them), else only loaded files count.
    pub(super) fn callee_lookup(
        &mut self,
        facts: &FileFacts,
        call: &CallSite,
        owner: Option<&str>,
        load: bool,
    ) -> Vec<CalleeHit> {
        if facts.lang == LangId::Rust && rules::calls_std(facts, call) {
            return Vec::new();
        }
        let arity = call.args.len();
        // `utils.parse()`, `storage.Open()`: a module, whose free functions qualify.
        let module = owner.and_then(|o| module_of(facts, o));
        // `import { compute as calc }`: the definition carries the original name.
        let name = match facts.imports.iter().find(|i| {
            call.receiver.is_none()
                && i.local_name == call.callee_name
                && !matches!(i.original_name.as_str(), "" | "*" | "default")
        }) {
            Some(i) => i.original_name.clone(),
            None => call.callee_name.clone(),
        };
        // `new Command(..)` constructs a type, whatever members the enclosing type has.
        let constructed = self
            .sources
            .get(&facts.path)
            .and_then(|src| src.get(call.byte_offset..))
            .is_some_and(|t| {
                t.strip_prefix("new")
                    .is_some_and(|r| r.starts_with(char::is_whitespace))
            });
        let start = match (owner, &module) {
            (Some(o), None) => Some(o.to_string()),
            (None, None) if implicit_this(facts.lang) && !constructed => {
                call.enclosing_type.clone()
            }
            _ => None,
        };
        if let Some(start) = start {
            let hits = self.hierarchy_methods(facts, &start, &name, arity, load);
            // A typed receiver whose type declares no such method calls a library.
            if !hits.is_empty() || (owner.is_some() && module.is_none()) {
                return hits;
            }
        }
        let mut hits = self.free_or_constructor(facts, &name, module.as_deref(), arity);
        // Loaded files hold a homonym from elsewhere at best: a nearer one may be unloaded.
        if load && !hits.iter().any(|h| h.path == facts.path) {
            self.load_declaring(facts, &name, &free_pattern(&name, facts.lang));
            hits = self.free_or_constructor(facts, &name, module.as_deref(), arity);
        }
        if call.receiver.is_none() {
            hits.retain_mut(|h| self.bare_name_reaches(facts, call, h));
        }
        hits
    }

    /// Whether a call without receiver can run `hit`: a library's function (`use tokio::spawn`)
    /// or a local closure (`cancel()`) shares its name with some function of the repository.
    fn bare_name_reaches(
        &mut self,
        facts: &FileFacts,
        call: &CallSite,
        hit: &mut CalleeHit,
    ) -> bool {
        let (path, name) = (&hit.path, call.callee_name.as_str());
        if *path == facts.path {
            return true;
        }
        let near = path.parent() == facts.path.parent();
        // `db::notify()`, Go's literal `structs.Reply{}`: the qualifier is in the text alone.
        let text = self
            .sources
            .get(&facts.path)
            .and_then(|s| s.get(call.byte_offset..));
        let head = text.and_then(|t| {
            let end = t.find(|c: char| !c.is_alphanumeric() && c != '_')?;
            (t[end..].starts_with("::") || t[end..].starts_with('.')).then(|| t[..end].to_string())
        });
        let local = head.as_deref().unwrap_or(name);
        let imp = (facts.imports.iter())
            .find(|i| i.local_name == local && (head.is_some() || i.original_name != "*"));
        let module = imp.map(|i| i.module_path.trim_matches(['"', '\'', '`']));
        let open = near || facts.imports.iter().any(|i| i.original_name == "*");
        match (code_lang(facts.lang), module) {
            (LangId::Go, _) => {
                let package = head.as_deref().unwrap_or(".");
                let dirs = self.go_packages(&facts.path);
                let imported = match dirs.iter().find(|(l, _)| l == package) {
                    // Elsewhere in the repository: `type Info = shim.Info` stands for it.
                    Some((_, Some(d))) if !d.as_os_str().is_empty() => {
                        hit.fits &= path.parent() == Some(d);
                        true
                    }
                    Some((_, None)) => false,
                    _ => (head.as_deref()).is_some_and(|h| self.in_package(path, h)),
                };
                imported || near && package == "."
            }
            (LangId::Rust, None) if head.is_none() => open,
            (LangId::Rust, _) => {
                let first = module.and_then(|m| m.split("::").find(|s| !s.is_empty()));
                self.rust_repo_head(first.unwrap_or(local))
            }
            (LangId::Python, None) => open,
            (LangId::Python, _) => self.names_repo_type(facts, name) != Some(false),
            // An auto-import, or a name bound in the function: a guess. A script without
            // imports shares its globals.
            (LangId::TypeScript | LangId::JavaScript, None) => {
                hit.fits &= open || facts.imports.is_empty();
                true
            }
            (LangId::TypeScript | LangId::JavaScript, Some(m)) => {
                m.starts_with('.')
                    || !m.starts_with("node:") && self.npm_declares(&facts.path, m) != Some(false)
            }
            (LangId::Java | LangId::Kotlin | LangId::Php, Some(m)) => {
                (self.sources.get(path).and_then(|src| source_package(src)))
                    .is_none_or(|pkg| m.trim_start_matches('\\').starts_with(pkg))
            }
            _ => true,
        }
    }

    /// `name` declared by `start` or, failing that, its nearest ancestor that declares it.
    fn hierarchy_methods(
        &mut self,
        facts: &FileFacts,
        start: &str,
        name: &str,
        arity: usize,
        load: bool,
    ) -> Vec<CalleeHit> {
        let ci = facts.lang.is_case_insensitive();
        // `com.b.Repo`: of same-named types, the one in that package.
        let pkg = start.rsplit_once('.').map(|(p, _)| p.to_string());
        let mut queue = vec![start.to_string()];
        let mut seen: HashSet<String> = HashSet::new();
        while !queue.is_empty() && seen.len() < MAX_ANCESTORS {
            let ty = queue.remove(0);
            let ty = ty.rsplit(['.', ':']).next().unwrap_or(&ty).to_string();
            if !seen.insert(ty.clone()) {
                continue;
            }
            let owned = |this: &Self| -> Vec<CalleeHit> {
                this.visible_files(facts)
                    .flat_map(|f| f.symbols.iter().map(move |s| (f, s)))
                    .filter(|(_, s)| {
                        callable(s)
                            && eq_name(&s.name, name, ci)
                            && s.owner_type.as_deref().is_some_and(|o| eq_name(o, &ty, ci))
                    })
                    .map(|(f, s)| CalleeHit {
                        path: f.path.clone(),
                        name: format!("{ty}.{}", s.name),
                        span: s.span,
                        signature: short_signature(&s.signature),
                        fits: arity_fits(s, arity),
                    })
                    .collect()
            };
            let mut hits = owned(self);
            // Not on the loaded type, or only on a homonym elsewhere: its declaring files (Go
            // methods and Rust `impl` blocks may sit apart from the type).
            if load && !hits.iter().any(|h| h.path == facts.path) {
                self.load_declaring(facts, &ty, &type_pattern(&ty, facts.lang));
                hits = owned(self);
            }
            let in_pkg = |this: &Self, h: &CalleeHit| {
                pkg.as_deref()
                    .is_some_and(|p| this.in_home(&h.path, &ty, Some(&h.span), p))
            };
            // A qualifier that names no package (`Outer.Inner`) keeps them all.
            if seen.len() == 1 && hits.iter().any(|h| in_pkg(self, h)) {
                hits.retain(|h| in_pkg(self, h));
            }
            if !hits.is_empty() {
                // Two types of one name (a copy in test fixtures): the caller's own comes first.
                self.keep_nearest(facts, &ty, &mut hits);
                return hits;
            }
            let supers: Vec<(String, PathBuf)> = self
                .visible_files(facts)
                .flat_map(|f| {
                    f.types
                        .iter()
                        .filter(|t| eq_name(&t.name, &ty, ci))
                        .flat_map(|t| t.supertypes.iter())
                        .chain(
                            f.generics
                                .supers
                                .iter()
                                .filter(|(t, _, _)| eq_name(t, &ty, ci))
                                .map(|(_, s, _)| s),
                        )
                        .map(move |s| (normalize_type_name(s), f))
                })
                .map(|(s, f)| (s, f.path.clone()))
                .collect();
            // A base in another file (`class Main extends Base`, `import { Base } from './base'`
            // or a barrel): opened by its name or the subtype file's import, no content walk.
            for (s, from) in &supers {
                if !self
                    .visible_files(facts)
                    .any(|f| f.types.iter().any(|t| eq_name(&t.name, s, ci)))
                {
                    let from = if *from == facts.path {
                        Some(facts)
                    } else {
                        self.files.get(from)
                    };
                    let files = from.map_or_else(Vec::new, |f| self.files_for_type(s, f));
                    self.load_files_parallel(&files);
                    self.load_reexports(&files, s);
                }
            }
            queue.extend(supers.into_iter().map(|(s, _)| s));
        }
        Vec::new()
    }

    /// Constructors of a type named `name` (the type itself when it declares none) and free
    /// functions of that name, nearest to the caller first: its own file, then an imported
    /// file, then its directory. Only the nearest group counts.
    fn free_or_constructor(
        &self,
        facts: &FileFacts,
        name: &str,
        module: Option<&str>,
        arity: usize,
    ) -> Vec<CalleeHit> {
        let ci = facts.lang.is_case_insensitive();
        let mut hits: Vec<CalleeHit> = Vec::new();
        for f in self.visible_files(facts) {
            if module.is_some_and(|m| !in_module(&f.path, m)) {
                continue;
            }
            for td in f.types.iter().filter(|t| eq_name(&t.name, name, ci)) {
                let ctors: Vec<CalleeHit> = f
                    .symbols
                    .iter()
                    .filter(|s| {
                        s.owner_type
                            .as_deref()
                            .is_some_and(|o| eq_name(o, &td.name, ci))
                            && (s.kind == SymbolKind::Constructor
                                || eq_name(&s.name, &td.name, ci)
                                || matches!(s.name.as_str(), "constructor" | "__init__"))
                    })
                    .map(|s| CalleeHit {
                        path: f.path.clone(),
                        name: td.name.clone(),
                        span: s.span,
                        signature: short_signature(&s.signature),
                        fits: arity_fits(s, arity),
                    })
                    .collect();
                if ctors.is_empty() {
                    let rest = self
                        .sources
                        .get(&f.path)
                        .and_then(|src| {
                            let start = src
                                .get(..td.span.start_byte)
                                .and_then(|s| s.rfind('\n'))
                                .map_or(0, |i| i + 1);
                            src.get(start..)
                        })
                        .unwrap_or_default();
                    hits.push(CalleeHit {
                        path: f.path.clone(),
                        name: td.name.clone(),
                        span: td.span,
                        signature: short_signature(rest.lines().next().unwrap_or_default()),
                        fits: primary_params(rest).is_none_or(|n| n == arity),
                    });
                } else {
                    hits.extend(ctors);
                }
            }
            hits.extend(
                f.symbols
                    .iter()
                    .filter(|s| s.owner_type.is_none() && callable(s) && eq_name(&s.name, name, ci))
                    .filter(|s| !s.decl.has(MOD_PRIVATE) || !self.cannot_see(&[&f.path])(facts))
                    .map(|s| CalleeHit {
                        path: f.path.clone(),
                        name: s.name.clone(),
                        span: s.span,
                        signature: short_signature(&s.signature),
                        fits: arity_fits(s, arity),
                    }),
            );
        }
        self.keep_nearest(facts, name, &mut hits);
        hits
    }

    /// C, C++: whether a file cannot name the functions local to the files `homes`: it is none
    /// of them, neither file includes the other's source, and no file includes both.
    pub(super) fn cannot_see<'a>(
        &'a self,
        homes: &[&'a Path],
    ) -> impl Fn(&FileFacts) -> bool + use<'a> {
        let included = |p: &Path| included_names(self.sources.get(p).map_or("", String::as_str));
        let own: HashSet<&Path> = homes.iter().copied().collect();
        let names: HashSet<&OsStr> = homes.iter().filter_map(|p| p.file_name()).collect();
        let taken: HashSet<&OsStr> = own.iter().copied().flat_map(included).collect();
        move |from| {
            twins::family(from.lang) == LangId::Cpp
                && !own.contains(from.path.as_path())
                && !(from.path.file_name()).is_some_and(|n| taken.contains(n))
                && !included(&from.path).any(|n| names.contains(n))
                && !(self.units.get_or_init(|| self.unity_units()).iter()).any(|u| {
                    let has = |n: &OsStr| u.contains(n);
                    from.path.file_name().is_some_and(has) && names.iter().any(|n| has(n))
                })
        }
    }

    /// C, C++: for each file that includes source files (a unity build), its name and those of all
    /// it takes in.
    fn unity_units(&self) -> Vec<HashSet<OsString>> {
        const SOURCES: &str = r#"(?m)^\s*#\s*include\s*"[^"\n]+\.(?:c|cc|cpp|cxx|c\+\+|inc|inl)""#;
        let exts = [
            "c", "cc", "cpp", "cxx", "c++", "h", "hh", "hpp", "hxx", "inc", "inl",
        ];
        let scan = find_candidate_files(&self.root, SOURCES, &exts, MAX_SCAN_FILES);
        let takes: Vec<(OsString, Vec<OsString>)> = (scan.map_or(Vec::new(), |s| s.files).iter())
            .filter_map(|p| {
                let src = read_source_utf8_or_cp1250(p)?;
                let names = included_names(&src).map(OsStr::to_os_string).collect();
                Some((p.file_name()?.to_os_string(), names))
            })
            .collect();
        let mut by_name: HashMap<&OsStr, Vec<&OsString>> = HashMap::new();
        for (n, names) in &takes {
            by_name.entry(n).or_default().extend(names);
        }
        (takes.iter())
            .map(|(n, _)| {
                let mut unit: HashSet<OsString> = HashSet::from([n.clone()]);
                let mut todo = vec![n];
                while let Some(x) = todo.pop() {
                    for &y in by_name.get(x.as_os_str()).into_iter().flatten() {
                        if unit.insert(y.clone()) {
                            todo.push(y);
                        }
                    }
                }
                unit
            })
            .collect()
    }

    /// Keeps the hits nearest to the caller: its own file, else a file it imports `name` from,
    /// else its directory (a Java/Go package), else all.
    fn keep_nearest(&self, facts: &FileFacts, name: &str, hits: &mut Vec<CalleeHit>) {
        // C, C++: the definition, not its prototype as well (`reader.h` beside `reader.cpp`).
        if twins::family(facts.lang) == LangId::Cpp {
            let body = |h: &CalleeHit| {
                (self.sources.get(&h.path))
                    .and_then(|src| src.get(h.span.start_byte..h.span.end_byte))
                    .is_some_and(|text| text.contains('{'))
            };
            let defined: Vec<CalleeHit> = hits.iter().filter(|h| body(h)).cloned().collect();
            hits.retain(|h| {
                let beside = h.path.parent() == facts.path.parent();
                let pair = |d: &CalleeHit| {
                    d.path.parent() == h.path.parent()
                        || !beside && d.path.file_stem() == h.path.file_stem()
                };
                body(h) || !defined.iter().any(|d| d.fits == h.fits && pair(d))
            });
        }
        let imported: Vec<PathBuf> = facts
            .imports
            .iter()
            .filter(|i| i.local_name == name || i.original_name == name)
            .flat_map(|i| self.import_files(&facts.path, facts.lang, i))
            .collect();
        let rank = |p: &Path| {
            if p == facts.path {
                0
            } else if imported.iter().any(|i| i == p) {
                1
            } else if p.parent() == facts.path.parent() {
                2
            } else {
                3
            }
        };
        let best = hits.iter().map(|h| rank(&h.path)).min().unwrap_or(3);
        hits.retain(|h| rank(&h.path) == best);
    }

    /// Loaded files of `facts`' language family (and `.proto`, whose types are generated), and
    /// `facts` itself, which a caller may hold outside `self.files`.
    fn visible_files<'a>(&'a self, facts: &'a FileFacts) -> impl Iterator<Item = &'a FileFacts> {
        let own = (!self.files.contains_key(&facts.path)).then_some(facts);
        let fam = twins::family(facts.lang);
        own.into_iter()
            .chain(self.files.values())
            .filter(move |f| f.lang == LangId::Proto || twins::family(f.lang) == fam)
    }

    /// Opens up to `MAX_CALLEE_FILES` files with a line matching `pattern` (a declaration),
    /// nearest to the caller first: a definition usually sits beside its callers. A library
    /// name matches none, so nothing is parsed for it.
    fn load_declaring(&mut self, facts: &FileFacts, name: &str, pattern: &str) {
        if !self.declaring_scanned.insert(pattern.to_string()) {
            return;
        }
        let exts = all_extensions();
        // The cheap literal scan (cached) first, the declaration pattern only over its files.
        let mentions = find_candidate_files(
            &self.root,
            &name_pattern(name, facts.lang),
            &exts,
            super::MAX_SCAN_FILES,
        )
        .map(|s| s.files)
        .unwrap_or_default();
        let mut found =
            filter_paths_matching(&mentions, pattern, super::MAX_SCAN_FILES).unwrap_or_default();
        found.sort_by_key(|p| std::cmp::Reverse(shared_dirs(&facts.path, p)));
        found.truncate(MAX_CALLEE_FILES);
        self.load_files_parallel(&found);
    }
}

/// A Go module's major version (`v2`).
fn is_version(s: &str) -> bool {
    (s.strip_prefix('v')).is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// Leading path components `a` and `b` have in common.
fn shared_dirs(a: &Path, b: &Path) -> usize {
    (a.components().zip(b.components()))
        .take_while(|(a, b)| a == b)
        .count()
}

/// The module directory `facts` imports as `name` (`import utils`, `import * as api`). A
/// capitalised name imported by itself is a type (`use store::Store`, `import app.Store`).
fn module_of(facts: &FileFacts, name: &str) -> Option<String> {
    facts
        .imports
        .iter()
        .find(|i| {
            is_module_import(i, name)
                && (i.original_name == "*" || !name.starts_with(|c: char| c.is_uppercase()))
        })
        .map(module_dir_name)
}

/// A definition a call can run: no test, constant, or property (`ICommand Command { get; }`).
fn callable(s: &SymbolDef) -> bool {
    !matches!(s.kind, SymbolKind::Test | SymbolKind::Variable) && s.signature.contains('(')
}

/// Parameters of the implicit constructor of the type declared at the start of `decl`: those of
/// a primary constructor (`record Item(int Id, string Name)`), else none. `None`: unknown.
fn primary_params(decl: &str) -> Option<usize> {
    let head = decl.split(['{', ';']).next()?;
    let Some(open) = head.find('(') else {
        return Some(0);
    };
    let (mut depth, mut commas, mut empty) = (0usize, 0usize, true);
    for c in head.get(open + 1..)?.chars() {
        match c {
            '(' | '<' | '[' => depth += 1,
            ')' if depth == 0 => return Some(if empty { 0 } else { commas + 1 }),
            ')' | '>' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => commas += 1,
            c if !c.is_whitespace() => empty = false,
            _ => {}
        }
    }
    None
}

/// `name` as a whole word; the spelling `impact` uses for its targets, so one cache serves both.
fn name_pattern(name: &str, lang: LangId) -> String {
    case_pattern(word_pattern(name), lang)
}

fn case_pattern(pat: String, lang: LangId) -> String {
    if lang.is_case_insensitive() {
        format!("(?i){pat}")
    } else {
        pat
    }
}

/// A line declaring the type `ty` or members of it: `class Repo`, `type Repo struct`,
/// `impl Display for Repo`, Pascal's `Repo = class`, Go's `func (r *Repo)`.
fn type_pattern(ty: &str, lang: LangId) -> String {
    let t = regex_escape(ty);
    let (l, r) = word_edges(ty);
    case_pattern(
        format!(
            r"(?-u)\b(?:class|interface|struct|record|enum|trait|object|protocol|extension|type|union|module|impl)\s+(?:<[^>]*>\s*)?(?:[A-Za-z0-9_:<>, ]+\s+for\s+)?{t}{r}|{l}{t}\s*=\s*(?:class|record|interface|object)\b|\bfunc\s*\([^)]*{l}{t}\s*\)"
        ),
        lang,
    )
}

/// A line declaring the function or type `name`: `def`, `fn`, `func`, `function` and the like,
/// `const name = `, a C-style definition starting a line, or a type of that name (a constructor).
fn free_pattern(name: &str, lang: LangId) -> String {
    let n = regex_escape(name);
    let (l, r) = word_edges(name);
    let ty = type_pattern(name, lang);
    case_pattern(
        format!(
            r"(?m-u)\b(?:function|def|func|fn|fun|sub|procedure)\s+(?:\*\s*)?{n}{r}|\b(?:const|let|var)\s+{n}\s*=|^[A-Za-z_\x80-\xFF][^;=(]*{l}{n}\s*\(|{ty}"
        ),
        lang,
    )
}

/// The site that asks the rules for a call's receiver as a value (`List<Order>`).
fn value_site(call: &CallSite) -> CallSite {
    CallSite {
        callee_name: String::new(),
        args: Vec::new(),
        ..call.clone()
    }
}

/// A parsed changed file: its source, facts and changed line ranges.
pub type ChangedFile = (String, FileFacts, Vec<(usize, usize)>);

/// Repository definitions the calls on `ranges` of each file run, for `impact` inside its scan
/// cache: one prescan of every callee and receiver type name serves all lookups. At most
/// `MAX_CALLEE_LOOKUPS` distinct calls are resolved; the flag says some were left out.
pub fn resolve_callees(root: &Path, files: Vec<ChangedFile>) -> (Vec<(PathBuf, CalleeDef)>, bool) {
    let mut session = QuerySession::new(root.to_path_buf());
    // Each file's facts twice: one copy in the session, one to look its calls up from.
    let mut changed: Vec<FileFacts> = Vec::new();
    let mut calls: Vec<(usize, CallSite)> = Vec::new();
    for (src, facts, ranges) in files {
        calls.extend(
            facts
                .calls
                .iter()
                // `ranges` are sorted and merged: a large diff's thousands of them cost a search.
                .filter(|c| {
                    let i = ranges.partition_point(|&(a, _)| a <= c.line);
                    i > 0 && ranges[i - 1].1 >= c.line
                })
                // A Java annotation is recorded as a use of its type, but runs nothing.
                .filter(|c| src.as_bytes().get(c.byte_offset) != Some(&b'@'))
                .map(|c| (changed.len(), c.clone())),
        );
        session.sources.insert(facts.path.clone(), src);
        session.files.insert(facts.path.clone(), facts.clone());
        session.index_types(&facts.path);
        changed.push(facts);
    }
    if calls.is_empty() {
        return (Vec::new(), false);
    }
    let exts = all_extensions();
    // Receiver types and supertypes are looked up by file name, as an owner query does.
    session.index_source_files(cached_source_files(root, &exts).unwrap_or_default());
    // Lookups by what decides their answer; the same call twice in a file is looked up once.
    type LookupKey = (PathBuf, Option<String>, String, usize, Option<String>);
    let mut lookups: std::collections::HashMap<LookupKey, (Vec<CalleeHit>, bool)> =
        std::collections::HashMap::new();
    let mut capped = false;
    let mut out: Vec<(PathBuf, CalleeDef)> = Vec::new();
    let mut pending: Vec<(&FileFacts, CallSite)> = calls
        .into_iter()
        .filter_map(|(i, c)| Some((changed.get(i)?, c)))
        .collect();
    let asks = (pending.iter())
        .filter(|(f, _)| f.lang.typed_by_rules())
        .map(|(f, c)| (f.path.clone(), c.clone()))
        .collect();
    session.type_by_rules(asks);
    // A second round types receivers by the files the first one opened (`let s = Store::new();
    // s.put()`).
    for round in 0..2 {
        // Types the first round could not see were cached as unknown.
        session.return_type_cache.clear();
        session.field_type_cache.clear();
        let mut todo: Vec<(&FileFacts, CallSite, Option<String>)> = Vec::new();
        let mut untyped = Vec::new();
        for (facts, call) in pending {
            match session.callee_owner(facts, &call) {
                Ok(owner) => todo.push((facts, call, owner)),
                Err(()) => untyped.push((facts, call)),
            }
        }
        pending = untyped;
        if round == 0 {
            // One corpus pass finds the declarations of every type and name below.
            let pats: Vec<String> = todo
                .iter()
                .flat_map(|(f, c, o)| {
                    let ty = o.as_deref().or(c.enclosing_type.as_deref());
                    std::iter::once(name_pattern(&c.callee_name, f.lang)).chain(
                        ty.map(|t| name_pattern(t.rsplit(['.', ':']).next().unwrap_or(t), f.lang)),
                    )
                })
                .collect();
            if !pats.is_empty() {
                // Outside a scan cache this does nothing and each lookup walks on its own.
                let _ = prescan_patterns(root, &pats, &exts);
            }
        }
        for (facts, call, owner) in &todo {
            let key = (
                facts.path.clone(),
                owner.clone(),
                call.callee_name.clone(),
                call.args.len(),
                call.enclosing_type.clone(),
            );
            let (hits, candidate) = match lookups.get(&key) {
                Some(found) => found.clone(),
                None if lookups.len() >= MAX_CALLEE_LOOKUPS => {
                    capped = true;
                    continue;
                }
                None => {
                    let found =
                        pick_callee(session.callee_lookup(facts, call, owner.as_deref(), true));
                    lookups.insert(key, found.clone());
                    found
                }
            };
            let encl = call.enclosing_symbol.and_then(|i| facts.symbols.get(i));
            for h in hits {
                // Recursion: the caller's own definition says nothing new.
                if h.path == facts.path
                    && encl.is_some_and(|e| e.span.start_line == h.span.start_line)
                {
                    continue;
                }
                out.push((
                    facts.path.clone(),
                    CalleeDef {
                        name: h.name,
                        path: session.rel_path(&h.path),
                        start_line: h.span.start_line,
                        end_line: h.span.end_line,
                        signature: h.signature,
                        line: call.line,
                        candidate,
                        outside_diff: None,
                        callee: String::new(),
                    },
                ));
            }
        }
    }
    out.sort_by_key(|(p, d)| (p.clone(), d.line));
    (out, capped)
}

impl QuerySession {
    /// Opens the files declaring what the calls of `by_path`'s symbols run (the receivers' types,
    /// functions called bare) in one scan, nearest to the callers first: a file named after
    /// neither (`Comment` in `tables.rs`) stays unseen otherwise.
    fn load_callee_files(&mut self, by_path: &HashMap<&PathBuf, Vec<usize>>) {
        let mut names: BTreeSet<String> = BTreeSet::new();
        let mut langs: Vec<LangId> = Vec::new();
        for (path, syms) in by_path {
            let Some(facts) = self.files.get(*path).cloned() else {
                continue;
            };
            langs.extend(rules::family(code_lang(facts.lang)).0);
            langs.push(code_lang(facts.lang));
            for call in (facts.calls.iter())
                .filter(|c| c.enclosing_symbol.is_some_and(|s| syms.contains(&s)))
                .filter(|c| !TRIVIAL_CALLEE_NAMES.contains(&c.callee_name.as_str()))
            {
                let name = match &call.receiver {
                    // TypeScript's `const { t } = useTranslation()`: a local, no function of
                    // the repository.
                    None if twins::family(facts.lang) == LangId::TypeScript
                        && !facts.imports.is_empty()
                        && !(facts.imports.iter()).any(|i| i.local_name == call.callee_name) =>
                    {
                        continue;
                    }
                    None => call.callee_name.clone(),
                    Some(r) => match self.resolve_receiver_type(&facts, call, r, 0) {
                        Some((ty, _)) => normalize_type_name(&ty),
                        None => continue,
                    },
                };
                let name = name.rsplit(['.', ':']).next().unwrap_or(&name);
                if is_identifier(name) && !IGNORED_UNIVERSAL_TYPES.contains(&name) {
                    names.insert(name.to_string());
                }
            }
        }
        if names.is_empty() {
            return;
        }
        let ex: Vec<&str> = (crate::lang::all_languages().iter())
            .filter(|l| langs.contains(&l.id))
            .flat_map(|l| l.extensions.iter().copied())
            .collect();
        let names: Vec<String> = names.into_iter().collect();
        let rust = langs.iter().all(|l| *l == LangId::Rust);
        // Its cuts are not of the query's own files, which the note speaks of.
        let truncated = self.truncated_files;
        let mut files = self.rule_declaring(&names, &[], &ex, rust);
        // C, C++: a definition has no keyword (`int flush(int n) {`, `int Reader::read() {`).
        if langs.contains(&LangId::Cpp) {
            let alt: Vec<String> = names.iter().map(|n| regex_escape(n)).collect();
            let alt = alt.join("|");
            let body =
                format!(r"(?m-u)^[A-Za-z_][^;=(]*\b(?:{alt})(?:::~?\w+)?\s*\([^;{{]*(?:\{{|$)");
            let scan = find_candidate_files(&self.root, &body, &ex, super::MAX_SCAN_FILES);
            files.extend(scan.map(|s| s.files).unwrap_or_default());
        }
        self.truncated_files = truncated;
        files.retain(|p| !self.files.contains_key(p));
        files.sort_by_cached_key(|p| {
            let near = by_path.keys().map(|from| shared_dirs(from, p)).max();
            (std::cmp::Reverse(near), p.clone())
        });
        files.dedup();
        files.truncate(MAX_OVERVIEW_FILES);
        self.load_files_parallel(&files);
    }

    /// Go: `ty` is written with a package (`sync.Mutex`) no loaded declaration of that name is
    /// in, so it is a library's.
    fn go_library_type(&self, facts: &FileFacts, ty: &str) -> bool {
        let base = normalize_type_name(ty);
        facts.lang == LangId::Go
            // `acme.io/app/v2` names no package: its directory's own clause does.
            && pin_of(ty).filter(|p| !is_marker(p) && !is_version(p)).is_some_and(|p| {
                let homes = self.files_declaring(&base);
                !homes.is_empty() && !homes.iter().any(|f| self.in_home(f, &base, None, p))
            })
    }

    /// Callee labels, repository ones first, and where the repository ones are defined when a
    /// loaded file declares them (no extra walk; see `callee_lookup`).
    /// Outgoing calls of `defs`: all labels (repository ones first), the definitions found for
    /// them, and the labels on repository or other domain types (the rest are calls on builtin
    /// types, trivial names and receivers of unknown type).
    pub(super) fn collect_outgoing_callees(
        &mut self,
        defs: &[MatchedDef],
        max_results: usize,
    ) -> (Vec<String>, Vec<CalleeDef>, Vec<String>) {
        // Those `build_result` lists, in its order.
        let mut defs: Vec<&MatchedDef> = defs.iter().collect();
        if let Some(pref) = &self.prefer_path {
            defs.sort_by_key(|d| d.path != *pref);
        }
        defs.truncate(max_results);
        let mut repo_known = Vec::new();
        let mut domain_other = Vec::new();
        let mut builtin_noise = Vec::new();
        let mut unknown = Vec::new();
        let mut located: Vec<CalleeDef> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        let mut located_calls: HashSet<(String, usize, Option<String>)> = HashSet::new();
        if defs.is_empty() || FOR_IMPACT.get() {
            return (repo_known, located, Vec::new());
        }
        let saved_walks = self.extra_walks_remaining;
        self.extra_walks_remaining = 0;

        let mut by_path: HashMap<&PathBuf, Vec<usize>> = HashMap::new();
        let mut ordered_paths: Vec<&PathBuf> = Vec::new();
        for d in &defs {
            let entry = by_path.entry(&d.path).or_insert_with(|| {
                ordered_paths.push(&d.path);
                Vec::new()
            });
            entry.push(d.sym_idx);
        }

        let asks: Vec<rules::Ask> = (by_path.iter())
            .filter_map(|(p, syms)| Some((*p, syms, self.files.get(*p)?)))
            .filter(|(.., f)| f.lang.typed_by_rules())
            .flat_map(|(p, syms, f)| {
                (f.calls.iter())
                    .filter(|c| c.enclosing_symbol.is_some_and(|s| syms.contains(&s)))
                    .flat_map(|c| [c.clone(), value_site(c)])
                    .map(|c| (p.clone(), c))
            })
            .collect();
        self.type_by_rules(asks);
        self.load_callee_files(&by_path);

        for path in ordered_paths {
            let Some(facts) = self.files.get(path).cloned() else {
                continue;
            };
            let Some(sym_indices) = by_path.get(path) else {
                continue;
            };
            for call in &facts.calls {
                let Some(encl) = call.enclosing_symbol else {
                    continue;
                };
                if !sym_indices.contains(&encl) {
                    continue;
                }
                // The type whose method a repository call runs; `None` without receiver.
                let mut owner: Option<String> = None;
                // `com.a.Repo` and `com.b.Repo`: the twin the receiver's type names.
                let mut pin: Option<String> = None;
                // A library's type named like a repo type: its methods are not the repo's.
                let mut library = false;
                // A C# operator use is listed only where the operand's type declares it.
                let operator_use = facts.lang == LangId::CSharp
                    && crate::lang::csharp::is_operator_name(&call.callee_name);
                let (tier, label) = match &call.receiver {
                    Some(recv) => {
                        if let Some((ty, _)) = self.resolve_receiver_type(&facts, call, recv, 0) {
                            // A twin's pin picks its callee; the name itself is compared below.
                            let base = normalize_type_name(&ty);
                            let go_library = self.go_library_type(&facts, &ty);
                            let twin_pin = pin_of(&ty)
                                .filter(|p| {
                                    !go_library
                                        && (is_marker(p)
                                            || self.twin_homes(&base, Some(&facts)).is_some())
                                })
                                .map(str::to_string);
                            let ty = if twin_pin.is_some() { base } else { ty };
                            // `import { Logger } from '@nestjs/common'` beside a repo `Logger`.
                            library = go_library
                                || twin_pin.as_deref() == Some(LIBRARY)
                                || (twin_pin.is_none()
                                    && self.names_repo_type(&facts, &normalize_type_name(&ty))
                                        == Some(false));
                            pin = twin_pin.filter(|p| !is_marker(p));
                            // `items.push(x)` on an `Item[]` is the array's method, not `Item.push`.
                            let on_element = self.files.values().any(|f| {
                                f.symbols.iter().any(|s| {
                                    s.name == call.callee_name
                                        && s.owner_type.as_deref() == Some(ty.as_str())
                                })
                            });
                            if operator_use && !on_element {
                                continue;
                            }
                            let asked = names::typed(&facts) && !on_element;
                            let value =
                                asked.then(|| self.rule_type(&facts, &value_site(call), recv));
                            let value = value.flatten().map(|(raw, _)| match pin_of(&raw) {
                                Some(p) => raw[p.len() + 1..].to_string(),
                                None => raw,
                            });
                            // A collection's own method, or another generic type's: Rust's
                            // `RefCell<Log>.borrow_mut()`. Not where the repository type in a
                            // wrapper inherits it (`if let Some(x) = opt { x.base() }`).
                            // C++ tells `p.reset()` from `p->run()`: the type is already the right one.
                            let mut holder = value.filter(|raw| {
                                let base = normalize_type_name(raw);
                                !(facts.lang == LangId::Cpp && rules::is_wrapper(&base))
                                    && (infer::is_collection(raw)
                                        || raw.contains('<') && base != ty)
                            });
                            if let Some(raw) = &holder
                                && (!infer::is_collection(raw)
                                    || rules::is_wrapper(&normalize_type_name(raw)))
                            {
                                let files = self.files_for_type(&ty, &facts);
                                self.load_files_parallel(&files);
                                let of = match &pin {
                                    Some(p) => format!("{p}.{ty}"),
                                    None => ty.clone(),
                                };
                                let found = self.callee_lookup(&facts, call, Some(&of), false);
                                let (hits, candidate) = callees::pick_callee(found);
                                holder = holder.filter(|_| hits.is_empty() || candidate);
                            }
                            let collection = (!on_element
                                && !asked
                                && self.is_collection_receiver(call.scope(&facts), recv))
                            .then(|| {
                                self.receiver_declared_type(call.scope(&facts), recv)
                                    // `svc.ids().includes(x)`: the chained method's declared return.
                                    .or_else(|| match recv {
                                        ReceiverExpr::CallChain { method, .. } => {
                                            std::iter::once(&facts)
                                                .chain(self.files.values())
                                                .flat_map(|f| f.symbols.iter())
                                                .filter(|s| s.name == *method)
                                                .filter_map(|s| s.return_type.as_ref())
                                                .map(|tr| tr.raw.clone())
                                                .find(|raw| {
                                                    TypeRef::from_raw(raw).unwrapped.is_some()
                                                        || raw.trim_end().ends_with("[]")
                                                })
                                        }
                                        _ => None,
                                    })
                            })
                            .flatten()
                            .or(holder);
                            let display_ty = collection.as_deref().unwrap_or(ty.as_str());
                            let locally_imported_type = collection.is_none()
                                && facts.imports.iter().any(|i| {
                                    (i.local_name == ty || i.original_name == ty)
                                        && is_local_import(&i.module_path)
                                });
                            let in_repo = on_element
                                || locally_imported_type
                                || (collection.is_none()
                                    && self
                                        .files
                                        .values()
                                        .any(|f| f.types.iter().any(|t| t.name == ty)));
                            let is_builtin = (collection.is_some()
                                && (!asked || infer::is_collection(display_ty)))
                                || IGNORED_UNIVERSAL_TYPES.contains(&display_ty)
                                || TypeRef::from_raw(display_ty).unwrapped.is_some()
                                || TRIVIAL_CALLEE_NAMES.contains(&call.callee_name.as_str());
                            let tier = if in_repo && !library {
                                0
                            } else if is_builtin {
                                2
                            } else {
                                1
                            };
                            if collection.is_none() {
                                owner = Some(normalize_type_name(&ty));
                            }
                            (tier, format!("{display_ty}.{}()", call.callee_name))
                        } else if operator_use {
                            continue;
                        } else {
                            (3, format!("?.{}()", call.callee_name))
                        }
                    }
                    None => {
                        let locally_imported = facts.imports.iter().any(|i| {
                            (i.local_name == call.callee_name
                                || i.original_name == call.callee_name)
                                && is_local_import(&i.module_path)
                        });
                        let in_repo = locally_imported
                            || self.files.values().any(|f| {
                                f.symbols.iter().any(|s| s.name == call.callee_name)
                                    || f.types.iter().any(|t| t.name == call.callee_name)
                            });
                        let is_builtin = TRIVIAL_CALLEE_NAMES.contains(&call.callee_name.as_str());
                        let tier = if in_repo {
                            0
                        } else if is_builtin {
                            2
                        } else {
                            1
                        };
                        (tier, format!("{}()", call.callee_name))
                    }
                };
                let first = seen.insert(label.clone());
                // Per argument count: `save("a", 1)` and `save("b")` run different overloads.
                // The receiver's or constructed type's file by its name: a parse, no scan.
                let ty = owner
                    .clone()
                    .or_else(|| call.receiver.is_none().then(|| call.callee_name.clone()));
                if tier <= 1
                    && located.len() < MAX_SHOWN_CALLEES
                    && let Some(ty) = &ty
                {
                    let files = self.files_for_type(ty, &facts);
                    self.load_files_parallel(&files);
                }
                let pkg = pin.filter(|_| tier <= 1);
                if tier <= 1
                    && !library
                    && located.len() < MAX_SHOWN_CALLEES
                    && located_calls.insert((label.clone(), call.args.len(), pkg.clone()))
                {
                    let owner_in = match (&pkg, &owner) {
                        (Some(p), Some(o)) => Some(format!("{p}.{o}")),
                        _ => owner.clone(),
                    };
                    let (hits, candidate) = callees::pick_callee(self.callee_lookup(
                        &facts,
                        call,
                        owner_in.as_deref(),
                        false,
                    ));
                    // A definition this answer prints (recursion included) needs no pointer.
                    let shown = |p: &PathBuf, line: usize| {
                        defs.iter().any(|d| {
                            d.path == *p
                                && d.def.span.start_line <= line
                                && line <= d.def.span.end_line
                        })
                    };
                    for h in hits {
                        let path = self.rel_path(&h.path);
                        // By name too: Lombok's `@Data` puts every generated setter on one line.
                        let listed = located.iter().any(|c| {
                            c.path == path && c.start_line == h.span.start_line && c.name == h.name
                        });
                        if !shown(&h.path, h.span.start_line) && !listed {
                            located.push(CalleeDef {
                                name: h.name,
                                path,
                                start_line: h.span.start_line,
                                end_line: h.span.end_line,
                                signature: h.signature,
                                line: call.line,
                                candidate,
                                outside_diff: None,
                                callee: label.clone(),
                            });
                        }
                    }
                }
                if first {
                    match tier {
                        0 => repo_known.push(label),
                        1 => domain_other.push(label),
                        2 => builtin_noise.push(label),
                        _ => unknown.push(label),
                    }
                }
            }
        }

        self.extra_walks_remaining = saved_walks;
        let domain = repo_known.iter().chain(&domain_other).cloned().collect();
        repo_known.extend(domain_other);
        repo_known.extend(builtin_noise);
        repo_known.extend(unknown);
        (repo_known, located, domain)
    }
}

#[cfg(test)]
mod tests {
    use super::primary_params;

    #[test]
    fn primary_params_counts_a_primary_constructor() {
        assert_eq!(primary_params("public class Plain\n{\n}"), Some(0));
        assert_eq!(
            primary_params("public record Item(int Id, string Name);"),
            Some(2)
        );
        assert_eq!(
            primary_params("record Pair(Dictionary<int, string> map, (int, int) at) {"),
            Some(2)
        );
        assert_eq!(primary_params("public record Empty();"), Some(0));
        assert_eq!(primary_params("public record Open("), None);
    }
}
