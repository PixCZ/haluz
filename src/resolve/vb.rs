//! VB.NET names the call matcher cannot read off the syntax: a `Module`'s members named without
//! the module, and calls written without `()`.

use std::collections::HashSet;
use std::path::{Path, PathBuf};

use super::calls::{CallScope, CallVerdict};
use super::infer::find_visible_local;
use super::{
    Confidence, MatchedCall, MatchedDef, QuerySession, UNKNOWN_RECEIVER, eq_name, is_ident,
};
use crate::ir::{
    CallSite, FileFacts, LangId, MOD_MODULE_MEMBER, MOD_PRIVATE, REF_WRITE, ReceiverExpr,
    SymbolDef, SymbolKind, normalize_type_name,
};

/// The module that declares `s`: an extension's owner is the type it extends.
fn module_of(s: &SymbolDef) -> Option<&str> {
    if !s.decl.has(MOD_MODULE_MEMBER) || s.decl.has(MOD_PRIVATE) {
        return None;
    }
    s.trait_name.as_deref().or(s.owner_type.as_deref())
}

/// Whether a use with `given` arguments can be one of `s`.
fn takes(s: &SymbolDef, given: usize) -> bool {
    let must = (s.params.iter()).filter(|p| !p.is_optional && !p.is_variadic);
    s.kind == SymbolKind::Variable
        || must.count() <= given
            && (given <= s.params.len() || s.params.iter().any(|p| p.is_variadic))
}

impl QuerySession {
    /// The other files of a class that `near` holds a part of, as WinForms splits it:
    /// `Form1.Designer.vb` beside `Form1.vb`.
    // shortcut: a part in a file named otherwise, or in another directory, stays unseen.
    fn vb_parts(&self, near: &[PathBuf], base: &str) -> Vec<PathBuf> {
        let part = |p: &&PathBuf| {
            let stem = p.file_name().and_then(|n| n.to_str());
            stem.and_then(|n| n.split_once('.'))
                .is_some_and(|(n, rest)| eq_name(n, base, true) && rest.contains('.'))
        };
        let dirs: HashSet<&Path> = near.iter().filter_map(|p| p.parent()).collect();
        (dirs.iter())
            .filter_map(|d| self.files_by_dir.get(d))
            .flat_map(|files| files.iter().filter(part).cloned())
            .collect()
    }

    /// Whether code in `facts` at `line` sees the members of `module`, declared in `home`, by
    /// their bare names: from its own namespace or one inside it, or by an `Imports`.
    fn vb_module_in_sight(
        &self,
        facts: &FileFacts,
        line: usize,
        home: &Path,
        module: &str,
    ) -> bool {
        let Some(space) = (self.files.get(home))
            .and_then(|f| f.types.iter().find(|t| t.name == module))
            .and_then(|t| t.schema.as_deref())
        else {
            return true;
        };
        // `whole` is `part`, or goes on behind it.
        let within = |whole: &str, part: &str| {
            let (whole, part) = (whole.to_lowercase(), part.to_lowercase());
            whole
                .strip_prefix(&part)
                .is_some_and(|r| r.is_empty() || r.starts_with('.'))
        };
        // The project's root namespace is written in an `Imports` only.
        let named = |path: &str, space: &str| {
            let (path, space) = (path.to_lowercase(), space.to_lowercase());
            path.strip_suffix(&space)
                .is_some_and(|r| r.is_empty() || r.ends_with('.'))
        };
        (facts.types.iter())
            .filter(|t| t.span.start_line <= line && line <= t.span.end_line)
            .any(|t| t.schema.as_deref().is_some_and(|own| within(own, space)))
            || (facts.imports.iter())
                .filter(|i| i.local_name == i.original_name)
                .any(|i| {
                    named(&i.module_path, space)
                        || named(&i.module_path, &format!("{space}.{module}"))
                })
    }

    /// What `name` is on `ty` or its nearest supertype that has it, and whether the search met a
    /// type the repo does not declare (which may have it too).
    fn vb_member(&mut self, facts: &FileFacts, ty: &str, name: &str) -> (Option<SymbolKind>, bool) {
        let mut queue = vec![normalize_type_name(ty)];
        let mut seen: HashSet<String> = HashSet::new();
        let mut external = false;
        let mut at = 0;
        while let Some(base) = queue.get(at).cloned() {
            at += 1;
            if !seen.insert(base.to_lowercase()) {
                continue;
            }
            let mut files = self.files_for_type(&base, facts);
            files.push(facts.path.clone());
            files.extend(self.vb_parts(&files, &base));
            self.load_files_parallel(&files);
            let method = (self.named_members(name)).find(|(_, s)| {
                (s.owner_type.as_deref()).is_some_and(|o| eq_name(o, &base, true))
                    && eq_name(&s.name, name, true)
            });
            if let Some((_, s)) = method {
                return (Some(s.kind), external);
            }
            let types = self.named_type_defs(&base);
            if (types.iter().flat_map(|(_, t)| &t.fields)).any(|f| eq_name(&f.name, name, true)) {
                return (Some(SymbolKind::Variable), external);
            }
            external |= types.is_empty();
            queue.extend(
                (types.iter().flat_map(|(_, t)| &t.supertypes)).map(|s| normalize_type_name(s)),
            );
        }
        (None, external)
    }

    /// A bare name in a type that has no such member means the one of a `Module` among `defs`:
    /// how sure that is, and the module.
    pub(super) fn vb_module_member(
        &mut self,
        facts: &FileFacts,
        site: &CallSite,
        defs: &[MatchedDef],
    ) -> Option<(Confidence, String)> {
        if facts.lang != LangId::VisualBasic || !matches!(site.receiver, Some(ReceiverExpr::This)) {
            return None;
        }
        let (home, module) =
            (defs.iter()).find_map(|d| Some((d.path.clone(), module_of(&d.def)?.to_string())))?;
        let head = (self.sources.get(&facts.path))
            .and_then(|s| s.get(..site.byte_offset))
            .map_or("", str::trim_end);
        if head.ends_with('.') {
            return None;
        }
        // `AddressOf Save` passes no arguments.
        let group = (head.rsplit(|c: char| !is_ident(c)).next())
            .is_some_and(|w| w.eq_ignore_ascii_case("AddressOf"));
        let fits = group
            || (defs.iter().map(|d| &d.def))
                .any(|s| module_of(s) == Some(&module) && takes(s, site.args.len()));
        let in_sight = self.vb_module_in_sight(facts, site.line, &home, &module);
        let ci = facts.lang.is_case_insensitive();
        let local = (site.enclosing_symbol.and_then(|i| facts.symbols.get(i))).is_some_and(|s| {
            find_visible_local(&s.locals, &site.callee_name, site.byte_offset, ci).is_some()
                || (s.params.iter()).any(|p| eq_name(&p.name, &site.callee_name, ci))
        });
        if local {
            return None;
        }
        // The type and the ones it is nested in.
        let line = site.line;
        let around: Vec<String> = (facts.types.iter())
            .filter(|t| t.span.start_line <= line && line <= t.span.end_line)
            .map(|t| t.name.clone())
            .collect();
        let mut external = false;
        for ty in around {
            let (member, unseen) = self.vb_member(facts, &ty, &site.callee_name);
            if member.is_some() {
                return None;
            }
            external |= unseen;
        }
        let rival = (self.named_members(&site.callee_name)).any(|(f, s)| {
            f.lang == LangId::VisualBasic
                && module_of(s).is_some_and(|o| !eq_name(o, &module, true))
        });
        let sure = match external || rival || !fits || !in_sight {
            true => Confidence::Probable,
            false => Confidence::Exact,
        };
        Some((sure, format!("module {module}")))
    }

    /// The methods of `scope` named without `(`: `svc.Save`, `AddressOf svc.Save`,
    /// `NameOf(svc.Save)`. Returns, as for calls, how many bind elsewhere and where the receiver
    /// has no known type.
    pub(super) fn match_vb_refs(
        &mut self,
        candidates: &[PathBuf],
        symbol: &str,
        scope: &CallScope,
        ext_types: &[&str],
        calls: &mut Vec<MatchedCall>,
    ) -> (usize, Vec<MatchedCall>) {
        let mut out = (0, Vec::new());
        if !(scope.defs.iter()).any(|d| d.def.kind != SymbolKind::Variable) {
            return out;
        }
        for path in candidates {
            let Some(facts) = (self.files.get(path))
                .filter(|f| f.lang == LangId::VisualBasic)
                .filter(|f| (f.method_refs.iter()).any(|r| eq_name(&r.callee_name, symbol, true)))
                .cloned()
            else {
                continue;
            };
            let mut listed: HashSet<usize> = (calls.iter())
                .filter(|c| c.path == *path)
                .map(|c| c.line)
                .collect();
            for r in &facts.method_refs {
                if !eq_name(&r.callee_name, symbol, true)
                    || r.ref_args == REF_WRITE
                    || listed.contains(&r.line)
                {
                    continue;
                }
                if self.vb_module_member(&facts, r, scope.defs).is_none()
                    && let Some(recv) = &r.receiver
                    && let Some((ty, _)) = self.resolve_receiver_type(path, &facts, r, recv, 0)
                {
                    match self.vb_member(&facts, &ty, symbol) {
                        // A field or a property is no use of a method.
                        (Some(SymbolKind::Variable), _) | (None, false) => continue,
                        // A library type's own member, unless an extension reaches it.
                        (None, true) if ext_types.is_empty() => {
                            out.0 += 1;
                            continue;
                        }
                        _ => {}
                    }
                }
                let head = (self.sources.get(path)).and_then(|s| s.get(..r.byte_offset));
                let head = head.map_or("", |h| {
                    h.trim_end_matches(|c: char| is_ident(c) || c == '.')
                        .trim_end()
                });
                let follows = |w: &str| {
                    (head.len().checked_sub(w.len()).and_then(|i| head.get(i..)))
                        .is_some_and(|t| t.eq_ignore_ascii_case(w))
                };
                let (nameof, group) = (follows("NameOf("), follows("AddressOf"));
                match self.match_one_call(scope, path, &facts, r, ext_types) {
                    CallVerdict::Keep(mut c) => {
                        // Not a call with no arguments: an overload is not told by their count.
                        c.arity = None;
                        if nameof {
                            c.confidence = Confidence::Unresolved;
                            c.reason = "nameof operand".to_string();
                        } else if group {
                            c.reason = format!("method ref: {}", c.reason);
                        }
                        listed.insert(c.line);
                        calls.push(c);
                    }
                    CallVerdict::Drop(unresolved) => {
                        out.0 += 1;
                        if unresolved {
                            let reason = UNKNOWN_RECEIVER.to_string();
                            let row = self.call_row(&facts, r, Confidence::Unresolved, reason);
                            out.1.push(MatchedCall { arity: None, ..row });
                        }
                    }
                }
            }
        }
        out
    }
}
