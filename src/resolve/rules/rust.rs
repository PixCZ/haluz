//! Rust: module scope of names.

use std::collections::HashSet;
use std::path::PathBuf;

use super::homes::Homes;
use crate::ir::{
    CallSite, FileFacts, Import, LangId, ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind,
};

/// Whether the last segment of path `p` is a type's name, not a module's.
fn ends_in_type(p: &str) -> bool {
    let last = p.split('<').next().unwrap_or(p).rsplit("::").next();
    last.is_some_and(|l| l.starts_with(|c: char| c.is_uppercase()))
}

/// Whether `c` names an enum variant (`Event::Order(..)`, `Order(..)` after `use Event::Order` or
/// `use Event::*`), not the struct `Order`. `types`: the loaded type declarations.
pub(in crate::resolve) fn names_variant<'a>(
    f: &FileFacts,
    c: &CallSite,
    types: impl Iterator<Item = &'a TypeDef>,
) -> bool {
    if f.lang != LangId::Rust {
        return false;
    }
    if let Some(r) = &c.receiver {
        return matches!(r, ReceiverExpr::Ident(p) if ends_in_type(p));
    }
    let n = c.callee_name.as_str();
    let mut named = (f.imports.iter()).filter(|i| i.local_name == n).peekable();
    if named.peek().is_some() {
        return named
            .all(|i| (i.module_path.rsplit_once("::")).is_some_and(|(p, _)| ends_in_type(p)));
    }
    let globs: Vec<&str> = (f.imports.iter())
        .filter(|i| i.local_name == "*" && ends_in_type(&i.module_path))
        .filter_map(|i| i.module_path.rsplit("::").next())
        .collect();
    !globs.is_empty()
        && !f.types.iter().any(|t| t.name == n)
        && types.into_iter().any(|t| {
            t.kind == TypeKind::Enum
                && globs.contains(&t.name.as_str())
                && t.fields.iter().any(|v| v.name == n)
        })
}

/// The smallest inline `mod` of `f` holding byte `at`; `None` is the file's own module.
pub(super) fn mod_at(f: &FileFacts, at: usize) -> Option<(usize, usize)> {
    (f.generics.rust_mods.iter())
        .filter(|&&(s, e)| s <= at && at < e)
        .min_by_key(|&&(s, e)| e - s)
        .copied()
}

/// The imports byte `at` sees in its module, the innermost first, each with whether a block holds
/// it; not those of nested modules or other blocks, nor one an inner block's import hides.
fn uses_at(f: &FileFacts, at: usize) -> Vec<(bool, &Import)> {
    let here = mod_at(f, at);
    let mut seen: Vec<(usize, &Import)> = (f.generics.rust_use_at.iter())
        .filter(|&&(_, _, (s, e))| s <= at && at < e)
        .filter(|&&(_, u, _)| mod_at(f, u) == here)
        .filter_map(|&(i, _, (s, e))| Some((e - s, f.imports.get(i)?)))
        .collect();
    if seen.iter().any(|(size, _)| *size != usize::MAX) {
        seen.sort_by_key(|(size, _)| *size);
        let all = seen.clone();
        seen.retain(|(size, i)| {
            i.local_name == "*"
                || !(all.iter()).any(|(s, o)| s < size && o.local_name == i.local_name)
        });
    }
    (seen.into_iter().map(|(size, i)| (size != usize::MAX, i))).collect()
}

/// The imports byte `at` sees in its module.
pub(super) fn mod_imports(f: &FileFacts, at: usize) -> impl Iterator<Item = &Import> {
    uses_at(f, at).into_iter().map(|(_, i)| i)
}

/// Whether `c` calls a function of the standard library by its path or an import
/// (`std::mem::swap(..)`, `io::stdout()`, `swap(..)` after `use std::mem::swap`).
pub(in crate::resolve) fn calls_std(f: &FileFacts, c: &CallSite) -> bool {
    let root = |p: &str| p.split("::").next().unwrap_or(p).to_string();
    let written = f
        .generics
        .rust_path
        .iter()
        .find(|(b, _)| *b == c.byte_offset);
    let head = match written {
        Some((_, p)) => root(p),
        None if c.receiver.is_none() => c.callee_name.clone(),
        None => return false,
    };
    if f.generics.rust_mod_names.iter().any(|(m, _)| *m == head) {
        return false;
    }
    let import = mod_imports(f, c.byte_offset).find(|i| i.local_name == head);
    let head = match import {
        Some(i) => root(&i.module_path),
        None if written.is_none() => return false,
        None => head,
    };
    matches!(head.as_str(), "std" | "core" | "alloc")
}

/// The file of the function `name` that `use a::m::name as alias` takes: the one file named like
/// module `m` that declares it.
pub(in crate::resolve) fn alias_home<'a>(
    files: impl Iterator<Item = &'a FileFacts> + Clone,
    alias: &str,
    name: &str,
) -> Option<PathBuf> {
    let modules: HashSet<&str> = (files.clone().filter(|f| f.lang == LangId::Rust))
        .flat_map(|f| &f.imports)
        .filter(|i| i.local_name == alias && i.original_name == name)
        .filter_map(|i| i.module_path.rsplit("::").nth(1))
        .collect();
    let mut homes = module_homes(files, name, |m| modules.contains(m)).into_iter();
    homes.next().filter(|_| homes.next().is_none())
}

/// The files that declare the free function `name` in a module `is` accepts by its name: the file
/// named like it (`disk.rs`, `disk/mod.rs`, the root of crate `disk`) or one with it inline.
pub(in crate::resolve) fn module_homes<'a>(
    files: impl Iterator<Item = &'a FileFacts>,
    name: &str,
    is: impl Fn(&str) -> bool,
) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = (files.filter(|f| f.lang == LangId::Rust))
        .filter(|f| {
            let mut up = (f.path.iter().rev()).filter_map(|s| s.to_str());
            let own = match up.next() {
                Some("mod.rs") => up.next().is_some_and(&is),
                Some("lib.rs" | "main.rs") => up.nth(1).is_some_and(|c| is(&c.replace('-', "_"))),
                file => file.and_then(|n| n.strip_suffix(".rs")).is_some_and(&is),
            };
            let inline = (f.generics.rust_mod_names.iter()).any(|(m, inline)| *inline && is(m));
            (f.symbols.iter().filter(|s| is_free_fn(s, name))).any(|s| {
                match mod_at(f, s.span.start_byte) {
                    Some(_) => inline,
                    None => own,
                }
            })
        })
        .map(|f| f.path.clone())
        .collect();
    out.sort_unstable();
    out
}

/// What a call of a free function means, as its path, the file's imports and the loaded modules
/// tell.
pub(super) enum FnRef {
    /// The queried function.
    Meant,
    /// Another one: the standard library's, or a function of a module that is not queried.
    Other,
    /// Nothing decides, and nothing on the way leads to the queried one.
    Far,
    /// Nothing decides.
    Open,
}

/// The free functions a name leads to: each one's file and name, whether a path went to the
/// standard library, and the segments of the paths no loaded module answers.
#[derive(Default)]
struct Found<'a> {
    fns: Vec<(usize, &'a str)>,
    std: bool,
    /// A module on the way is declared, its file not found (`#[path = ".."] mod m;`).
    unread: bool,
    lost: Vec<&'a str>,
    seen: HashSet<(usize, &'a str)>,
}

pub(super) fn is_free_fn(s: &SymbolDef, name: &str) -> bool {
    s.name == name
        && s.owner_type.is_none()
        && matches!(s.kind, SymbolKind::Function | SymbolKind::Test)
}

/// The call `c` of file `fi`, for the free function `name` declared in files `defs`; `twins`:
/// several loaded files declare one.
/// FnRef(c, meant) <- CallPath(c, p), ModuleOf(fi, p, fj), FnAt(fj, m, fk), Def(fk, name).
/// FnRef(c, meant) <- CallBare(c), ModFn(fi, at, m), Def(fi, name).
/// FnRef(c, meant) <- CallBare(c), !ModFn(fi, at, m), ModImport(fi, at, m, p), (as a path).
/// FnRef(c, meant) <- CallBare(c), !ModFn(fi, at, m), !ModImport(fi, at, m, _),
///     ModImport(fi, at, "*", p), (as a path).
/// FnAt(fj, m, fj) <- FnDef(fj, m).
/// FnAt(fj, m, fk) <- !FnDef(fj, m), Import(fj, m, o, p), ModuleOf(fj, p, fl), FnAt(fl, o, fk).
pub(super) fn fn_ref<'a>(
    h: &Homes<'a>,
    fi: usize,
    c: &'a CallSite,
    name: &str,
    (defs, twins): (&[usize], bool),
) -> FnRef {
    let Some(&(f, _)) = h.files.get(fi) else {
        return FnRef::Open;
    };
    let (at, m) = (c.byte_offset, c.callee_name.as_str());
    let mut out = Found::default();
    let (mut evidence, mut by_glob) = (true, false);
    if let Some((_, p)) = f.generics.rust_path.iter().find(|(b, _)| *b == at) {
        fn_at_path(h, fi, &p.split("::").collect::<Vec<_>>(), m, &mut out);
    } else {
        let here = mod_at(f, at);
        let own = |s: &SymbolDef| is_free_fn(s, m) && mod_at(f, s.span.start_byte) == here;
        let uses = uses_at(f, at);
        let imports = |n: &str| -> Vec<&'a Import> {
            (uses.iter().filter(|(_, i)| i.local_name == n))
                .map(|&(_, i)| i)
                .collect()
        };
        let (named, globs) = (imports(m), imports("*"));
        evidence = !named.is_empty() || !globs.is_empty();
        let in_block = uses.iter().any(|(b, i)| *b && i.local_name == m);
        if !in_block && f.symbols.iter().any(own) {
            out.fns.push((fi, m));
        } else if named.is_empty() {
            for i in globs {
                let segs: Vec<&str> = i.module_path.split("::").collect();
                fn_at_path(h, fi, &segs, m, &mut out);
            }
            by_glob = true;
            // A glob of the standard library or of an unknown crate may not hold the name.
            (out.std, out.lost) = (false, Vec::new());
        } else {
            for i in named {
                fn_imported(h, fi, i, &mut out);
            }
        }
    }
    let of_def = |s: &&str| {
        let dashed = s.replace('_', "-");
        (defs.iter()).any(|&d| {
            let stem = (h.files.get(d)).and_then(|(f, _)| f.path.file_stem()?.to_str());
            stem == Some(s)
                || (h.ctx.get(d)).is_some_and(|c| c.crates.iter().any(|n| n == s || *n == dashed))
        })
    };
    match () {
        _ if (out.fns.iter()).any(|(d, n)| *n == name && defs.contains(d)) => FnRef::Meant,
        _ if out.std || !out.fns.is_empty() && !defs.is_empty() => FnRef::Other,
        // What was not read may lead to another function of that name.
        _ if (out.unread || by_glob) && twins => FnRef::Far,
        _ if out.unread => FnRef::Open,
        _ if !evidence || !out.lost.is_empty() && !out.lost.iter().any(of_def) => FnRef::Far,
        _ => FnRef::Open,
    }
}

/// The function `m` of module path `segs` written in `fi`.
fn fn_at_path<'a>(h: &Homes<'a>, fi: usize, segs: &[&'a str], m: &'a str, out: &mut Found<'a>) {
    let mods = modules(h, fi, segs, 0, out);
    for j in mods {
        fn_in(h, j, m, out);
    }
}

fn fn_imported<'a>(h: &Homes<'a>, fi: usize, i: &'a Import, out: &mut Found<'a>) {
    let segs: Vec<&str> = i.module_path.split("::").collect();
    if let Some((_, p)) = segs.split_last().filter(|(_, p)| !p.is_empty()) {
        fn_at_path(h, fi, p, &i.original_name, out);
    }
}

/// The function `m` file `j` declares, else the one it re-exports.
fn fn_in<'a>(h: &Homes<'a>, j: usize, m: &'a str, out: &mut Found<'a>) {
    let Some(&(f, _)) = h.files.get(j).filter(|_| out.seen.insert((j, m))) else {
        return;
    };
    if f.symbols.iter().any(|s| is_free_fn(s, m)) {
        out.fns.push((j, m));
        return;
    }
    let named = h.imports_of(j, m);
    for i in named {
        fn_imported(h, j, i, out);
    }
    for i in h.imports_of(j, "*").iter().filter(|_| named.is_empty()) {
        let (std, lost) = (out.std, out.lost.len());
        fn_at_path(h, j, &i.module_path.split("::").collect::<Vec<_>>(), m, out);
        out.std = std;
        out.lost.truncate(lost);
    }
}

/// The loaded files that hold module path `segs` written in `fi` (an inline module's: the file
/// around it), through imports and re-exports of modules.
fn modules<'a>(
    h: &Homes<'a>,
    fi: usize,
    segs: &[&'a str],
    depth: usize,
    out: &mut Found<'a>,
) -> Vec<usize> {
    let Some((&first, rest)) = segs.split_first() else {
        return vec![fi];
    };
    if depth > 8 {
        return Vec::new();
    }
    // Whether file `j` declares module `n`, and inline.
    let declared = |j: usize, n: &str| -> Option<bool> {
        let mods = &h.files.get(j)?.0.generics.rust_mod_names;
        mods.iter().find(|(m, _)| m == n).map(|(_, inline)| *inline)
    };
    if !matches!(first, "crate" | "self" | "super") && declared(fi, first).is_none() {
        if let Some(i) = (h.imports_of(fi, first).iter()).find(|i| i.module_path != first) {
            let full: Vec<&str> = i
                .module_path
                .split("::")
                .chain(rest.iter().copied())
                .collect();
            return modules(h, fi, &full, depth + 1, out);
        }
        if matches!(first, "std" | "core" | "alloc") {
            out.std = true;
            return Vec::new();
        }
    }
    let files = h.module_files(fi, segs);
    if !files.is_empty() {
        return files;
    }
    // `rules::callers(..)` after `use super::*`: a module beside this one.
    if !matches!(first, "crate" | "self" | "super") && declared(fi, first).is_none() {
        for i in h.imports_of(fi, "*") {
            let full: Vec<&str> = (i.module_path.split("::"))
                .chain(segs.iter().copied())
                .collect();
            let files = h.module_files(fi, &full);
            if !files.is_empty() {
                return files;
            }
        }
    }
    let mut found = Vec::new();
    if let Some((&last, up)) = segs.split_last() {
        let holders = match up.is_empty() {
            true => vec![fi],
            false => modules(h, fi, up, depth + 1, out),
        };
        for j in holders {
            if let Some(inline) = declared(j, last) {
                out.unread |= !inline;
                found.extend(inline.then_some(j));
            } else if j != fi || !up.is_empty() {
                for i in h
                    .imports_of(j, last)
                    .iter()
                    .filter(|i| i.module_path != last)
                {
                    let p: Vec<&str> = i.module_path.split("::").collect();
                    found.extend(modules(h, j, &p, depth + 1, out));
                }
            }
        }
    }
    if found.is_empty() {
        out.lost.extend(segs);
    }
    found
}
