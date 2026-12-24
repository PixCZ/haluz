//! Go-specific syntax helpers for embedding, generics, signatures, and call arguments.

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

use super::types::closing;
use crate::ir::{
    Decl, FileFacts, LangId, ParamDef, ReceiverExpr, SymbolDef, SymbolKind, TypeDef, TypeKind,
    TypeRef, split_top_level,
};
use crate::lang::go::assumed_name;
use crate::resolve::origin::go_package_clause;
use crate::resolve::{MAX_SCAN_FILES, QuerySession, slashed};
use crate::search::{find_candidate_files, regex_escape};

/// Go: a function's first result type, what `x := f()` and `x, err := f()` bind `x` to:
/// `(*T, error)` gives `*T`, a named `(t *T, err error)` gives `*T`.
/// The qualified name `q.sup` a Go type's body `body` embeds, written as a field of its own
/// (after `{`, `;` or a line break, maybe behind `*`, and ending the field).
pub(super) fn go_embedded<'s>(body: &'s str, sup: &str) -> Option<&'s str> {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let pat = format!(".{sup}");
    body.match_indices(&pat).find_map(|(i, _)| {
        let after = body.get(i + pat.len()..)?.chars().next();
        if after.is_some_and(ident) {
            return None;
        }
        let before = body.get(..i)?;
        let q_start = before.trim_end_matches(ident).len();
        let lead = before
            .get(..q_start)?
            .trim_end_matches('*')
            .trim_end_matches([' ', '\t']);
        let at_field = lead.is_empty() || lead.ends_with(['{', ';', '\n']);
        (q_start < i && at_field)
            .then(|| body.get(q_start..i + pat.len()))
            .flatten()
    })
}

/// Go: the package of a file, as a key: its directory, `{dir}/_test` for an external test
/// package (`package svc_test` beside `svc`); a file `//go:build ignore` keeps out of every
/// build is one of its own.
pub(in crate::resolve) fn go_pkg<'a>(f: &'a FileFacts, src: &str) -> Cow<'a, str> {
    let dir = (f.path.parent().and_then(Path::to_str)).unwrap_or("");
    let Some(name) = go_package_clause(src) else {
        return f.path.to_string_lossy();
    };
    match f.path.to_string_lossy().ends_with("_test.go") && name.ends_with("_test") {
        true => Cow::Owned(format!("{dir}/_test")),
        false => Cow::Borrowed(dir),
    }
}

/// Go: the collection or function type a defined type or alias is made of (`type Bs []*B`,
/// `type BsA = []*B`), which its values index and range as; none for a generic one
/// (`type L[T any] []T`, whose brackets a space follows, as gofmt writes it; `[2 * 2]*B`
/// is an array).
pub(super) fn go_under<'s>(body: &'s str, name: &str) -> Option<&'s str> {
    let u = body.strip_prefix(name)?.trim();
    let u = u.strip_prefix('=').map_or(u, str::trim);
    let ok = match u.starts_with('[') {
        true => (closing(u, 0).and_then(|i| u.get(i + 1..)))
            .is_some_and(|r| !r.is_empty() && !r.starts_with(char::is_whitespace)),
        false => ["map[", "chan ", "<-chan ", "func("]
            .iter()
            .any(|p| u.starts_with(p)),
    };
    ok.then_some(u)
}

pub(super) const GO_BASIC: &[&str] = &[
    "int",
    "int8",
    "int16",
    "int32",
    "int64",
    "uint",
    "uint8",
    "uint16",
    "uint32",
    "uint64",
    "uintptr",
    "float32",
    "float64",
    "complex64",
    "complex128",
    "string",
    "bool",
    "byte",
    "rune",
];

/// Go: what `type name ..` is written over: `struct`, `interface`, a name (`int`, `pkg.T`) or a
/// composite type without spaces (`[]byte`); none for a generic type, whose terms are open.
pub(super) fn go_core(body: &str, name: &str) -> Option<String> {
    let u = body.strip_prefix(name)?.trim();
    let u = u.strip_prefix('=').map_or(u, str::trim);
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '.';
    let end = u.find(|c: char| !word(c)).unwrap_or(u.len());
    match &u[..end] {
        "" => go_under(body, name).map(|c| c.split_whitespace().collect()),
        w => Some(w.to_string()),
    }
}

/// Go: the type parameters a function declares (`func f[T Doer, K, V any]`) or its receiver
/// names (`func (l *List[T])`), as the extractor read them off the tree, each with the type a
/// value of it is read as: its constraint where that names a type (an interface: its
/// implementers through the hierarchy), else `any`, no type.
pub(super) fn go_tparams(decl: &Decl) -> Vec<(&str, &str)> {
    let mut out = Vec::new();
    for (n, c) in &decl.type_params {
        let n = n.as_str();
        // A receiver's parameter stays itself: the type's own parameter, which an instance's
        // arguments replace (`List[U].Get()`).
        let Some(c) = c.as_deref().map(str::trim) else {
            out.push((n, n));
            continue;
        };
        let named = c
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.');
        // An interface literal is a type known by its text as written (see the extractor).
        let literal = c.starts_with("interface") && c.ends_with('}');
        // A core type (`S ~[]E`) is the type a value of the parameter is read as.
        let core = c.trim_start_matches('~');
        let core = (core.starts_with("[]") || core.starts_with("map[")) && !core.contains('|');
        let c = match (named || literal) && !matches!(c, "any" | "comparable") {
            true => c,
            false if core => c.trim_start_matches('~'),
            false => "any",
        };
        out.push((n, c));
    }
    out
}

/// `t` with each type parameter of `tps` written in it replaced (a `pkg.T` is no parameter).
pub(super) fn go_tparam_subst(t: &str, tps: &[(&str, &str)]) -> Option<String> {
    if tps.is_empty() {
        return None;
    }
    // Twice: a core type (`S` -> `[]E`) names a parameter itself.
    let once = go_tparam_subst_once(t, tps)?;
    Some(go_tparam_subst_once(&once, tps).unwrap_or(once))
}

fn go_tparam_subst_once(t: &str, tps: &[(&str, &str)]) -> Option<String> {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let (mut out, mut last, mut at) = (String::new(), 0, 0);
    while let Some(i) = t.get(at..).and_then(|r| r.find(ident)).map(|i| at + i) {
        let j = (t[i..].find(|c: char| !ident(c))).map_or(t.len(), |j| i + j);
        let rep = tps.iter().find(|(n, _)| *n == &t[i..j]).map(|(_, r)| r);
        if let Some(r) = rep.filter(|_| !t[..i].ends_with('.')) {
            out.push_str(&t[last..i]);
            out.push_str(r);
            last = j;
        }
        at = j;
    }
    (last > 0).then(|| out + &t[last..])
}

pub(super) fn raw_results(t: &Option<TypeRef>) -> &str {
    t.as_ref().map_or("", |t| t.raw.as_str())
}

/// Go: what a method's signature must share with an interface's for it to satisfy it, the
/// parameter types and the number of results.
/// shortcut: result types are not compared (named results make the text differ), nor are type
/// aliases (`byte`/`uint8`) in parameters; compare them if a wrong implementer shows up.
/// A Go type reduced to its shape, see `go_sigs_compatible`.
pub(super) fn go_type_shape(t: &str) -> String {
    const BUILTIN: &[&str] = &[
        "bool",
        "string",
        "byte",
        "rune",
        "int",
        "int8",
        "int16",
        "int32",
        "int64",
        "uint",
        "uint8",
        "uint16",
        "uint32",
        "uint64",
        "uintptr",
        "float32",
        "float64",
        "complex64",
        "complex128",
        "error",
        "any",
        "func",
        "map",
        "chan",
        "struct",
        "interface",
    ];
    let mut out = String::new();
    let mut word = String::new();
    let flush = |w: &mut String, out: &mut String| {
        if !w.is_empty() {
            let last = w.rsplit('.').next().unwrap_or("");
            // `_`: a qualified (so named) type; `?`: an unqualified name that may be a type
            // parameter or the same type seen from its own package, so it matches anything.
            out.push_str(if w.contains('.') {
                "_"
            } else if BUILTIN.contains(&last) {
                last
            } else {
                "?"
            });
            w.clear();
        }
    };
    for c in t.chars().filter(|c| !c.is_whitespace()) {
        if c.is_alphanumeric() || c == '_' || c == '.' {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out.push(c);
        }
    }
    flush(&mut word, &mut out);
    out
}

pub(super) fn go_method_sig(params: &[ParamDef], results: &str) -> String {
    let ty = |p: &ParamDef| {
        let t = p.type_ref.as_ref().map_or("", |t| t.raw.as_str());
        let v = if p.is_variadic { "..." } else { "" };
        format!("{v}{}", go_type_shape(t))
    };
    let r = results.trim();
    let n = match r.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        _ if r.is_empty() => 0,
        Some(inner) => split_top_level(inner, ',').len(),
        None => 1,
    };
    let ps: Vec<String> = params.iter().map(ty).collect();
    format!("{};{n}", ps.join("|"))
}

/// Two shaped signatures may describe the same method: equal arity and, per parameter, equal
/// shapes, where a `?` (unknown or unqualified name) on either side matches the rest.
pub(super) fn go_sigs_compatible(a: &str, b: &str) -> bool {
    let (Some((pa, ra)), Some((pb, rb))) = (a.split_once(';'), b.split_once(';')) else {
        return a == b;
    };
    let (xa, xb): (Vec<_>, Vec<_>) = (pa.split('|').collect(), pb.split('|').collect());
    ra == rb
        && xa.len() == xb.len()
        && xa.iter().zip(&xb).all(|(x, y)| {
            let strip = |t: &str| t.trim_start_matches(['*', '[', ']', '.']).to_string();
            x == y || x.contains('?') || y.contains('?') || strip(x) == strip(y)
        })
}

pub(super) fn go_result(raw: &str) -> &str {
    let t = raw.trim();
    let Some(inner) = t.strip_prefix('(').and_then(|r| r.strip_suffix(')')) else {
        return t;
    };
    let parts = split_top_level(inner, ',');
    // Results are all named or none; grouped names (`(x, y *T)`) share the type after the last.
    let named = parts.iter().find_map(|&p| match p.trim().split_once(' ') {
        Some((n, ty))
            if !matches!(n, "chan" | "func" | "map" | "struct" | "interface")
                && n.chars().all(|c| c.is_alphanumeric() || c == '_') =>
        {
            Some(ty.trim())
        }
        _ => None,
    });
    named.unwrap_or_else(|| parts.first().map_or("", |p| p.trim()))
}

/// Go: whether the call at `at` is a composite literal `T{..}` (`pkg.T{`, `T[int]{`).
pub(super) fn go_literal(src: &str, at: usize, name: &str) -> bool {
    let rest = src.get(at..).unwrap_or("");
    let Some(head) = rest.find('{').and_then(|i| rest.get(..i)) else {
        return false;
    };
    let head = head.split('[').next().unwrap_or("").trim_end();
    head.chars()
        .all(|c| c.is_alphanumeric() || c == '_' || c == '.')
        && head.rsplit('.').next() == Some(name)
}

/// Go: the arguments of the call of `m` written at `at`, read from the source (the file's call
/// sites are trimmed to the queried name). One line with several calls of `m`
/// (`a, b := Id(x), Id(y)`, a case list, a package variable) gives none unless the call is
/// written exactly at `at`; an explicit instantiation `Id[T](x)` gives none.
pub(super) fn go_call_args<'s>(
    src: &'s str,
    recv: Option<&ReceiverExpr>,
    m: &str,
    at: usize,
) -> Vec<Option<(bool, &'s str)>> {
    let needle = match recv {
        None => m.to_string(),
        Some(ReceiverExpr::Ident(p)) => format!("{p}.{m}("),
        Some(_) => return Vec::new(),
    };
    let needle = if recv.is_none() {
        format!("{needle}(")
    } else {
        needle
    };
    let Some(rest) = src.get(at..) else {
        return Vec::new();
    };
    let line = rest.find('\n').unwrap_or(rest.len());
    let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '.';
    let hits: Vec<usize> = rest[..line]
        .match_indices(&needle)
        .map(|(i, _)| i)
        .filter(|&i| !rest[..i].ends_with(ident))
        .collect();
    let at_call = hits.first().copied().filter(|&i| i == 0);
    let alone = (hits.len() == 1 && !rest[..line].trim_end().ends_with(',')).then(|| hits[0]);
    let Some(i) = at_call.or(alone) else {
        return Vec::new();
    };
    let open = i + needle.len() - 1;
    let Some(inner) = closing(rest, open).and_then(|c| rest.get(open + 1..c)) else {
        return Vec::new();
    };
    split_top_level(inner, ',')
        .into_iter()
        .map(|a| {
            let a = a.trim().trim_start_matches('&');
            if !a.starts_with(|c: char| c.is_ascii_digit())
                && a.chars().all(|c| c.is_alphanumeric() || c == '_')
                && !a.is_empty()
            {
                return Some((false, a));
            }
            match a.split_once('{') {
                Some((head, _)) if a.ends_with('}') && !head.contains(['(', ' ']) => {
                    Some((true, head))
                }
                _ => None,
            }
        })
        .collect()
}

/// A type whose method set has every method of a Go interface.
pub(in crate::resolve) struct GoImpl {
    pub(in crate::resolve) name: String,
    /// Its declaration, or its first method's where that is not among the files read.
    pub(in crate::resolve) path: PathBuf,
    pub(in crate::resolve) line: usize,
    /// Every signature is equal; else one of them could not be compared.
    pub(in crate::resolve) sure: bool,
    /// Its methods the interface has, promoted ones too: file and symbol index.
    pub(in crate::resolve) methods: Vec<(PathBuf, usize)>,
}

/// A type by its package directory and name.
type GoType = (PathBuf, String);

/// A method set entry: file, symbol index.
type GoMethod = (PathBuf, usize);

impl QuerySession {
    /// The concrete types that satisfy the interface `iface` of `file`. shortcut: a type with no
    /// method of its own by any of these names (all promoted) is not found, nor one that gets a
    /// method from an embedded type outside the repository.
    pub(in crate::resolve) fn go_implementers(
        &mut self,
        file: &Path,
        iface: &str,
    ) -> Result<Vec<GoImpl>, String> {
        let mut wanted: Vec<GoMethod> = Vec::new();
        let known = self.go_interface_methods(file, iface, 0, &mut wanted)?;
        let sym = |s: &Self, (p, i): &GoMethod| -> Option<SymbolDef> {
            s.files.get(p)?.symbols.get(*i).cloned()
        };
        let specs: Vec<(SymbolDef, String)> = (wanted.iter())
            .filter_map(|m| {
                let spec = sym(self, m)?;
                let sig = self.go_signature(&m.0, &spec);
                Some((spec, sig))
            })
            .collect();
        if specs.is_empty() {
            return Ok(Vec::new());
        }
        let distinct: BTreeSet<String> = specs.iter().map(|(s, _)| s.name.clone()).collect();
        let names: Vec<String> = distinct.iter().map(|n| regex_escape(n)).collect();
        self.go_load(&format!(
            r"^func\s*\([^)]*\)\s*(?:{})\s*\(",
            names.join("|")
        ))?;

        let mut types: HashSet<GoType> = HashSet::new();
        for (path, i) in self.go_methods() {
            let Some(s) = sym(self, &(path.clone(), i)) else {
                continue;
            };
            if let (Some(dir), Some(owner)) = (path.parent(), s.owner_type)
                && distinct.contains(&s.name)
            {
                types.insert((dir.to_path_buf(), owner));
            }
        }
        // Their declarations: the line to show, and what each embeds.
        let mut undeclared: Vec<&str> = (types.iter())
            .filter(|t| self.go_type(t).is_none())
            .map(|(_, n)| n.as_str())
            .collect();
        undeclared.sort_unstable();
        undeclared.dedup();
        if !undeclared.is_empty() {
            let names = undeclared.join("|");
            self.go_load(&format!(
                r"^type\s+(?:{names})\b|^\s+(?:{names})\s+(?:struct|interface)\b"
            ))?;
        }
        let mut by_type: HashMap<GoType, Vec<GoMethod>> = HashMap::new();
        for (path, i) in self.go_methods() {
            let owner = (self.files.get(&path))
                .and_then(|f| f.symbols.get(i))
                .and_then(|s| s.owner_type.clone());
            if let (Some(dir), Some(owner)) = (path.parent(), owner) {
                let key = (dir.to_path_buf(), owner);
                by_type.entry(key).or_default().push((path, i));
            }
        }
        let generic = self
            .files
            .get(file)
            .and_then(|f| f.types.iter().find(|t| t.name == iface))
            .is_some_and(|t| {
                let decl = self
                    .sources
                    .get(file)
                    .and_then(|s| s.get(t.span.start_byte..));
                decl.is_some_and(|d| d.starts_with(&format!("{iface}[")))
            });
        let aliases: HashSet<&str> = (self.files.values())
            .filter(|f| f.lang == LangId::Go)
            .flat_map(|f| f.types.iter().filter(|t| t.kind == TypeKind::TypeAlias))
            .map(|t| t.name.as_str())
            .collect();
        // What an equal text does not settle: a type parameter, an alias, a function type
        // (whose parameters may be named on one side).
        let open = |sig: &str| {
            sig.contains("func(")
                || (sig.split(|c: char| !(c.is_alphanumeric() || c == '_')))
                    .any(|w| aliases.contains(w))
        };
        let mut out = Vec::new();
        'types: for key in types {
            if self
                .go_type(&key)
                .is_some_and(|(_, t)| t.kind == TypeKind::Interface)
            {
                continue;
            }
            let (mut sure, mut methods) = (known, Vec::new());
            for name in &distinct {
                // An unexported method is its package's own.
                let own_package = !name.starts_with(char::is_uppercase);
                if own_package && file.parent() != Some(key.0.as_path()) {
                    continue 'types;
                }
                let Some(m) = self.go_method_of(&key, name, &by_type) else {
                    continue 'types;
                };
                let Some(have) = sym(self, &m) else {
                    continue 'types;
                };
                let sig = self.go_signature(&m.0, &have);
                // More than one where a diff changed it: the old and the new.
                let mut wants = specs.iter().filter(|(s, _)| s.name == *name);
                if !wants.clone().any(|(_, want)| sig == *want) {
                    let shape = |s: &SymbolDef| {
                        go_method_sig(&s.params, s.return_type.as_ref().map_or("", |t| &t.raw))
                    };
                    if !wants.any(|(spec, want)| {
                        (generic || open(&sig) || open(want))
                            && go_sigs_compatible(&shape(&have), &shape(spec))
                    }) {
                        continue 'types;
                    }
                    sure = false;
                }
                methods.push(m);
            }
            let declared = self
                .go_type(&key)
                .map(|(p, t)| (p.clone(), t.span.start_line));
            let first = || {
                let (p, i) = methods.first()?;
                Some((
                    p.clone(),
                    self.files.get(p)?.symbols.get(*i)?.span.start_line,
                ))
            };
            let Some((path, line)) = declared.or_else(first) else {
                continue;
            };
            out.push(GoImpl {
                name: key.1,
                path,
                line,
                sure,
                methods,
            });
        }
        out.sort_by(|a, b| (&a.path, a.line).cmp(&(&b.path, b.line)));
        Ok(out)
    }

    fn go_load(&mut self, pattern: &str) -> Result<(), String> {
        let scan = find_candidate_files(&self.root, pattern, &["go"], MAX_SCAN_FILES)?;
        self.note_truncated(scan.total_matched.saturating_sub(scan.files.len()));
        self.load_files_parallel(&scan.files);
        Ok(())
    }

    /// Every loaded Go method.
    fn go_methods(&self) -> Vec<GoMethod> {
        (self.files.iter().filter(|(_, f)| f.lang == LangId::Go))
            .flat_map(|(p, f)| {
                (f.symbols.iter().enumerate())
                    .filter(|(_, s)| s.kind == SymbolKind::Method && s.owner_type.is_some())
                    .map(|(i, _)| (p.clone(), i))
            })
            .collect()
    }

    /// The loaded declaration of a type.
    fn go_type(&self, (dir, name): &GoType) -> Option<(&PathBuf, &TypeDef)> {
        (self.files.iter())
            .filter(|(p, f)| f.lang == LangId::Go && p.parent() == Some(dir.as_path()))
            .find_map(|(p, f)| Some((p, f.types.iter().find(|t| t.name == *name)?)))
    }

    /// The directory of the package `embedded` (`Base`, `pkg.Base`) names in `file`.
    fn go_embedded_home(&self, file: &Path, body: &str, sup: &str) -> Option<GoType> {
        let facts = self.files.get(file)?;
        let Some((pkg, _)) = go_embedded(body, sup).and_then(|q| q.split_once('.')) else {
            return Some((file.parent()?.to_path_buf(), sup.to_string()));
        };
        let import = facts.imports.iter().find(|i| i.local_name == pkg)?;
        // The longest tail of the import path a loaded package's directory ends with.
        let tail = |d: &Path| {
            (d.iter().rev().zip(import.module_path.rsplit('/')))
                .take_while(|(a, b)| a.to_str() == Some(*b))
                .count()
        };
        let homes = self.files.iter().filter(|(_, f)| f.lang == LangId::Go);
        (homes.filter(|(_, f)| f.types.iter().any(|t| t.name == sup)))
            .filter_map(|(p, _)| p.parent())
            .filter(|d| tail(d) > 0)
            .max_by_key(|d| tail(d))
            .map(|d| (d.to_path_buf(), sup.to_string()))
    }

    /// The methods of an interface with those of the interfaces it embeds; false when one of them
    /// is not known (`io.Reader`).
    fn go_interface_methods(
        &mut self,
        file: &Path,
        iface: &str,
        depth: usize,
        out: &mut Vec<GoMethod>,
    ) -> Result<bool, String> {
        let Some(facts) = self.files.get(file) else {
            return Ok(false);
        };
        let Some(t) = facts.types.iter().find(|t| t.name == iface).cloned() else {
            return Ok(false);
        };
        if t.kind != TypeKind::Interface || depth > 4 {
            return Ok(false);
        }
        out.extend(
            (facts.symbols.iter().enumerate())
                .filter(|(_, s)| s.owner_type.as_deref() == Some(iface))
                .filter(|(_, s)| {
                    // A diff's old spec, put back by `impact`, sits on line 0.
                    s.span.start_line == 0
                        || (t.span.start_byte..=t.span.end_byte).contains(&s.span.start_byte)
                })
                .map(|(i, _)| (file.to_path_buf(), i)),
        );
        let body = (self.sources.get(file))
            .and_then(|s| s.get(t.span.start_byte..t.span.end_byte))
            .unwrap_or_default()
            .to_string();
        let mut known = true;
        for sup in &t.supertypes {
            self.go_load(&format!(r"\b{}\b.*\binterface\b", regex_escape(sup)))?;
            let home = self.go_embedded_home(file, &body, sup);
            let at = home.and_then(|h| self.go_type(&h).map(|(p, _)| p.clone()));
            known &= match at {
                Some(at) => self.go_interface_methods(&at, sup, depth + 1, out)?,
                None => false,
            };
        }
        Ok(known)
    }

    /// The method `name` a value of the type has: its own, else the one an embedded type gives at
    /// the least depth; none where two do at that depth, or a field has the name.
    fn go_method_of(
        &self,
        key: &GoType,
        name: &str,
        by_type: &HashMap<GoType, Vec<GoMethod>>,
    ) -> Option<GoMethod> {
        let mut level = vec![key.clone()];
        let mut seen: HashSet<GoType> = HashSet::new();
        for _ in 0..5 {
            let (mut found, mut next) = (Vec::new(), Vec::new());
            let mut field = false;
            for key in &level {
                let own = by_type.get(key).into_iter().flatten().find(|(p, i)| {
                    let f = self.files.get(p);
                    f.and_then(|f| f.symbols.get(*i))
                        .is_some_and(|s| s.name == name)
                });
                found.extend(own.cloned());
                let Some((file, t)) = self.go_type(key).filter(|_| own.is_none()) else {
                    continue;
                };
                field |= t.fields.iter().any(|f| f.name == name);
                let body = (self.sources.get(file))
                    .and_then(|s| s.get(t.span.start_byte..t.span.end_byte))
                    .unwrap_or_default();
                let homes = (t.supertypes.iter())
                    .filter_map(|sup| self.go_embedded_home(file, body, sup))
                    .filter(|home| !seen.contains(home));
                next.extend(homes);
            }
            if field || !found.is_empty() {
                return found.pop().filter(|_| !field && found.is_empty());
            }
            seen.extend(level);
            level = next;
        }
        None
    }

    /// A method's parameter and result types, each name with its package (`context.Context`,
    /// `store.Item` for `Item` in package `store`), so equal texts are equal types.
    fn go_signature(&self, file: &Path, s: &SymbolDef) -> String {
        let imports = self.files.get(file).map_or(&[][..], |f| &f.imports);
        let dir = file.parent().map_or_else(String::new, slashed);
        let ty = |raw: &str| {
            go_type_text(raw, |pkg| {
                let path = match pkg {
                    Some(p) => {
                        (imports.iter().find(|i| i.local_name == p)).map_or(p, |i| &i.module_path)
                    }
                    None => &dir,
                };
                assumed_name(path).to_string()
            })
        };
        let params: Vec<String> = (s.params.iter())
            .map(|p| {
                let dots = if p.is_variadic { "..." } else { "" };
                let raw = p.type_ref.as_ref().map_or("", |t| t.raw.as_str());
                format!("{dots}{}", ty(raw.trim_start_matches("...")))
            })
            .collect();
        let results = go_results(s.return_type.as_ref().map_or("", |t| t.raw.as_str()));
        let results: Vec<String> = results.into_iter().map(ty).collect();
        format!("{};{}", params.join(","), results.join(","))
    }
}

/// Go: each result type of `(T, error)`, `(a, b T, err error)` or `T`.
fn go_results(raw: &str) -> Vec<&str> {
    let t = raw.trim();
    let Some(inner) = t.strip_prefix('(').and_then(|r| r.strip_suffix(')')) else {
        return (!t.is_empty()).then_some(t).into_iter().collect();
    };
    let parts: Vec<&str> = split_top_level(inner, ',')
        .into_iter()
        .map(str::trim)
        .filter(|p| !p.is_empty())
        .collect();
    let named = |p: &&str| -> Option<usize> {
        let (n, _) = p.split_once(' ')?;
        let keyword = matches!(n, "chan" | "func" | "map" | "struct" | "interface");
        let word = n.chars().all(|c| c.is_alphanumeric() || c == '_');
        (word && !keyword).then_some(n.len())
    };
    if !parts.iter().any(|p| named(p).is_some()) {
        return parts;
    }
    // `a, b T`: a name alone has the next written type.
    let mut last = "";
    let mut out: Vec<&str> = (parts.iter().rev())
        .map(|p| {
            if let Some(at) = named(p) {
                last = p[at..].trim();
            }
            last
        })
        .collect();
    out.reverse();
    out
}

/// Go: a type's text with every name put in its package (`home` of the qualifier, or of none).
fn go_type_text(raw: &str, home: impl Fn(Option<&str>) -> String) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '.';
    let (mut out, mut rest) = (String::new(), raw.trim());
    while let Some(c) = rest.chars().next() {
        if c.is_whitespace() {
            rest = rest.trim_start();
            continue;
        }
        let end = match word(c) {
            true => rest.find(|c: char| !word(c)).unwrap_or(rest.len()),
            false => c.len_utf8(),
        };
        let (w, tail) = rest.split_at(end);
        rest = tail;
        if !word(c) {
            out.push(c);
            continue;
        }
        if out.ends_with(word) {
            out.push(' ');
        }
        match w.split_once('.') {
            Some((p, n)) if !p.is_empty() => out.push_str(&format!("{}.{n}", home(Some(p)))),
            _ => match w {
                "byte" => out.push_str("uint8"),
                "rune" => out.push_str("int32"),
                "error" | "any" | "func" | "map" | "chan" | "struct" | "interface" => {
                    out.push_str(w)
                }
                _ if GO_BASIC.contains(&w)
                    || !w.starts_with(|c: char| c.is_alphabetic() || c == '_') =>
                {
                    out.push_str(w)
                }
                _ => out.push_str(&format!("{}.{w}", home(None))),
            },
        }
    }
    out.replace("interface{}", "any")
}
