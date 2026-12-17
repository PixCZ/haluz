//! Whether a use of a changed target breaks: the one rule for production callers, tests and
//! implementors alike. A call breaks when the diff left it alone (one it edited may already fit
//! the new form), the change took away what it needs (a removed definition it still reaches, a
//! signature its arguments no longer fit), and the calling file does not reach some other
//! definition of the name instead. An implementor breaks when it lacks an added abstract method
//! or no longer implements a changed one, by its language's rule.

use std::path::Path;

use crate::ir::{FileFacts, Import, LangId, SymbolKind};

use super::overloads::Contract;

/// A changed target as its uses are judged.
pub(super) struct Judged<'a> {
    /// "removed", "signature", "added", ...
    pub(super) change: Option<&'static str>,
    /// A changed signature's old and new parameters (`None`: every call breaks).
    pub(super) contract: Option<&'a Contract>,
    /// The target's type, the name its constructor is called by.
    pub(super) owner: Option<&'a str>,
    /// A type: its other mentions call nothing.
    pub(super) is_type: bool,
    /// A removed free function's old module: what a calling file imports decides.
    pub(super) origin: Option<&'a Origin>,
    /// Its owner is unknown (a diff that does not match its file): the callers found by its
    /// bare name may mean any homonym, so none is judged.
    pub(super) blind: bool,
}

impl Judged<'_> {
    /// Whether any call of it can break: the change takes something away and its owner is
    /// known.
    pub(super) fn judges_calls(&self) -> bool {
        !self.blind && matches!(self.change, Some("signature" | "removed"))
    }
}

/// A use of a target.
pub(super) enum Use<'a> {
    /// A direct call: its text through its closing parenthesis, its file (parsed when the
    /// target's origin matters), and whether the diff edited it.
    Call {
        text: &'a str,
        path: &'a str,
        edited: bool,
        file: Option<&'a FileFacts>,
    },
    /// An implementor of the target's owner and its own declarations of the method.
    Implementor { decls: &'a [String] },
}

/// Whether `u` breaks with the change of `t`.
pub(super) fn breaks(t: &Judged, u: &Use) -> bool {
    if t.blind {
        return false;
    }
    match *u {
        Use::Implementor { decls } => match t.change {
            Some("added") => decls.is_empty(),
            Some("signature") => t.contract.is_some_and(|k| k.implementor_breaks(decls)),
            _ => false,
        },
        Use::Call {
            text,
            path,
            edited,
            file,
        } => {
            !edited
                && t.judges_calls()
                && t.origin.is_none_or(|o| o.reached(text, path, file))
                && t.contract
                    .is_none_or(|k| k.breaks(text, t.owner, t.is_type))
        }
    }
}

/// Where a removed free function was (Python, TypeScript, JavaScript, Rust, Go): a call reaches
/// it only through its old module, so a file that imports the name from another module, or
/// defines it, calls another one.
pub(super) struct Origin {
    name: String,
    /// The old file and its module's name (`a` for `pkg/a.py`, the directory for Go).
    file: String,
    module: String,
    lang: LangId,
    /// The old module still exports a definition of that name (a re-export): every route
    /// through it still works.
    reexported: bool,
}

impl Origin {
    /// For the removed free function `name` of `file` (in `lang`), whose current text, if the
    /// file is still there, is `now`.
    pub(super) fn new(name: &str, file: &str, lang: LangId, now: Option<&str>) -> Self {
        let reexported = now.is_some_and(|src| {
            src.lines().map(str::trim_start).any(|l| {
                let named = has_word(l, name) || l.contains('*');
                named
                    && match lang {
                        LangId::Python => l.starts_with("from ") || l.starts_with("import "),
                        LangId::TypeScript | LangId::JavaScript => l.starts_with("export"),
                        LangId::Rust => l.starts_with("pub use") || l.starts_with("pub(crate) use"),
                        _ => false,
                    }
            })
        });
        Origin {
            name: name.to_string(),
            file: file.to_string(),
            module: module_name(file, lang),
            lang,
            reexported,
        }
    }

    /// Whether the call `text` in `path` (whose facts are `facts`) may still mean the removed
    /// function; anything not understood may.
    fn reached(&self, text: &str, path: &str, facts: Option<&FileFacts>) -> bool {
        if self.reexported {
            return false;
        }
        let Some(facts) = facts else {
            return true;
        };
        let alias = |q: &str| facts.imports.iter().find(|i| i.local_name == q);
        if let Some(q) = qualifier(text, &self.name) {
            // `a.helper()`, `diff::helper()`: the module it names, through an import alias.
            let module = match alias(q) {
                Some(i) => self.aliased_module(i),
                None => q.to_string(),
            };
            return self.names(&module, path);
        }
        let own = facts.symbols.iter().any(|s| {
            s.name == self.name && s.owner_type.is_none() && s.kind == SymbolKind::Function
        });
        if own {
            return false;
        }
        if let Some(i) = alias(&self.name) {
            let module = match self.lang {
                // `use diff::helper`: the path ends with the name.
                LangId::Rust => (i.module_path.strip_suffix(i.original_name.as_str()))
                    .map_or(i.module_path.as_str(), |m| m.trim_end_matches(':')),
                _ => i.module_path.as_str(),
            };
            return self.names(module, path);
        }
        // Unqualified, not imported: its own module (a Go package is its directory), a glob
        // import, or a script sharing the global scope reaches it.
        let same = match self.lang {
            LangId::Go => Path::new(path).parent() == Path::new(&self.file).parent(),
            _ => path == self.file,
        };
        same || {
            let mut globs = facts.imports.iter().filter(|i| i.local_name == "*");
            self.lang != LangId::Go
                && (facts.imports.is_empty() || globs.any(|i| self.names(&i.module_path, path)))
        }
    }

    /// The module an import alias stands for: Python's `from pkg import a` names `pkg.a`;
    /// elsewhere the alias is the module (`import * as a from "./a"`, `use crate::diff`).
    fn aliased_module(&self, i: &Import) -> String {
        let m = &i.module_path;
        match self.lang {
            LangId::Python if !m.ends_with(i.original_name.as_str()) => {
                format!("{m}.{}", i.original_name)
            }
            _ => m.clone(),
        }
    }

    /// Whether the module written `module` in `path` may be the old one: its last segment is
    /// the old module's name, or it cannot be told (`.`, `crate`).
    fn names(&self, module: &str, path: &str) -> bool {
        let segs: Vec<&str> = module
            .trim_matches(['"', '\'', '`'])
            .split(['.', '/', ':', '\\'])
            .filter(|s| !s.is_empty())
            .collect();
        let Some(&last) = segs.last() else {
            return true;
        };
        let rust = self.lang == LangId::Rust;
        let last = match last {
            "crate" if rust => return true,
            "self" if rust => module_name(path, self.lang),
            "super" if rust => parent_module(path),
            l => l.to_string(),
        };
        last == self.module
    }
}

/// The name a file's module goes by: its stem, its directory's for a package's own file
/// (`mod.rs`, `__init__.py`, `index.ts`, a crate root) and for any Go file.
fn module_name(file: &str, lang: LangId) -> String {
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

/// A Rust file's parent module: `impact` for `src/impact/diff.rs` and `src/impact/x/mod.rs`.
fn parent_module(file: &str) -> String {
    let p = Path::new(file);
    let up = match p.file_stem().is_some_and(|s| s == "mod") {
        true => p.parent().and_then(Path::parent),
        false => p.parent(),
    };
    up.and_then(Path::file_name)
        .map_or(String::new(), |s| s.to_string_lossy().into())
}

/// What qualifies the first call of `name` in `text`: `a` in `a.helper(` or `diff::helper(`.
fn qualifier<'t>(text: &'t str, name: &str) -> Option<&'t str> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    for (at, _) in text.match_indices(name) {
        let (before, after) = (&text[..at], &text[at + name.len()..]);
        if before.ends_with(word) || !after.trim_start().starts_with('(') || after.starts_with(word)
        {
            continue;
        }
        let before = before.trim_end();
        let rest = (before.strip_suffix('.'))
            .or_else(|| before.strip_suffix("::"))?
            .trim_end();
        let start = rest.rfind(|c: char| !word(c)).map_or(0, |i| i + 1);
        return rest.get(start..).filter(|q| !q.is_empty());
    }
    None
}

fn has_word(line: &str, name: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    line.match_indices(name)
        .any(|(at, _)| !line[..at].ends_with(word) && !line[at + name.len()..].starts_with(word))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_qualifier_is_the_word_before_the_dot_or_path() {
        assert_eq!(qualifier("return a.helper(3)", "helper"), Some("a"));
        assert_eq!(qualifier("x = diff::helper(1)", "helper"), Some("diff"));
        assert_eq!(qualifier("helper(1)", "helper"), None);
        assert_eq!(qualifier("my_helper(1); helper(2)", "helper"), None);
    }

    #[test]
    fn module_names_follow_each_language() {
        assert_eq!(module_name("pkg/a.py", LangId::Python), "a");
        assert_eq!(module_name("pkg/__init__.py", LangId::Python), "pkg");
        assert_eq!(module_name("store/util.go", LangId::Go), "store");
        assert_eq!(module_name("src/impact.rs", LangId::Rust), "impact");
        assert_eq!(parent_module("src/impact/diff.rs"), "impact");
    }
}
