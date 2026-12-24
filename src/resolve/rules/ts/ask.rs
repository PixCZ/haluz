//! The types of receivers asked for outside a caller query: a callee's, a method value's.

use std::collections::HashSet;
use std::path::PathBuf;

use super::judge::Bind;
use super::{At, Binds, Need, Ts, Ty, lib, text};
use crate::ir::{FileFacts, ReceiverExpr};
use crate::resolve::rules::Ask;

/// Where the type of an answer is declared.
#[derive(Clone)]
pub(in crate::resolve) enum Place {
    /// The type `.1` of a file.
    Type(PathBuf, usize),
    /// The language, its library or a package.
    Library,
    Unknown,
}

/// The type of an asked receiver.
#[derive(Clone)]
pub(in crate::resolve) struct Answer {
    pub(in crate::resolve) name: String,
    /// `<A, B>` or nothing.
    pub(in crate::resolve) args: String,
    pub(in crate::resolve) place: Place,
    pub(in crate::resolve) how: String,
}

/// What a written name (`errors.NotFound`, `new Svc`, `save` as a value) stands for.
#[derive(Clone)]
pub(in crate::resolve) enum Meant {
    /// Classes and functions of the repository: the file and the start of each.
    Decl(Vec<(PathBuf, usize)>),
    /// Something else for sure: a package's, the runtime's, a value.
    Other,
    /// A variable or parameter of unknown value.
    Local,
    /// An import that leads to no declaration in sight.
    Unknown,
    /// Nothing in sight binds the name.
    Unbound,
}

/// A round over `asks`: an answer for each and what the round lacked. `done` keeps the answers
/// that lacked nothing.
pub(in crate::resolve) type Round<T> = for<'a> fn(
    &'a [(&'a FileFacts, &'a str)],
    &'a Binds,
    &'a HashSet<String>,
    &'a [Ask],
    &mut [Option<Option<T>>],
) -> (Vec<Option<T>>, HashSet<Need>);

/// What the receivers of `asks` stand for.
pub(in crate::resolve) fn meanings<'a>(
    files: &'a [(&'a FileFacts, &'a str)],
    binds: &'a Binds,
    asked: &'a HashSet<String>,
    asks: &'a [Ask],
    done: &mut [Option<Option<Meant>>],
) -> (Vec<Option<Meant>>, HashSet<Need>) {
    let mut ts = Ts::new(files, binds, asked, "");
    let mut out = Vec::new();
    for ((path, site), done) in asks.iter().zip(done) {
        if done.is_none() {
            let before = ts.lacked;
            let a = (site.receiver.as_ref())
                .zip(ts.index.get(path.as_path()).copied())
                .map(|(e, fi)| {
                    let at = ts.stands(fi, site);
                    ts.meant_by(e, at)
                });
            if ts.lacked > before {
                out.push(a);
                continue;
            }
            *done = Some(a);
        }
        out.push(done.clone().flatten());
    }
    (out, ts.needs)
}

/// Types the receivers of `asks`, each with the member its site names (none: the value's own
/// type), and says what the round lacked. `done` keeps the answers that lacked nothing.
pub(in crate::resolve) fn types<'a>(
    files: &'a [(&'a FileFacts, &'a str)],
    binds: &'a Binds,
    asked: &'a HashSet<String>,
    asks: &'a [Ask],
    done: &mut [Option<Option<Answer>>],
) -> (Vec<Option<Answer>>, HashSet<Need>) {
    let mut ts = Ts::new(files, binds, asked, "");
    let mut out = Vec::new();
    for ((path, site), done) in asks.iter().zip(done) {
        if let Some(a) = done {
            out.push(a.clone());
            continue;
        }
        let before = ts.lacked;
        let a = (site.receiver.as_ref())
            .zip(ts.index.get(path.as_path()).copied())
            .and_then(|(recv, fi)| {
                let at = ts.stands(fi, site);
                (ts.expr(recv, at))
                    .and_then(|(ty, how)| ts.answer(&ty, recv, &site.callee_name, how))
                    .or_else(|| ts.outside_name(recv, at))
            });
        if ts.lacked == before {
            *done = Some(a.clone());
        }
        out.push(a);
    }
    (out, ts.needs)
}

impl Ts<'_> {
    fn meant_by(&mut self, e: &ReceiverExpr, at: At) -> Meant {
        let (root, made) = match e {
            ReceiverExpr::Ident(n) => (n.as_str(), false),
            ReceiverExpr::FieldChain(v) => (v.first().map_or("", String::as_str), false),
            ReceiverExpr::Constructed(t) => (t.split(['.', '<']).next().unwrap_or(t), true),
            _ => return Meant::Local,
        };
        if let Some((t, _)) = self.expr(e, at) {
            let parts = match self.norm(&t) {
                Ty::Union(v) | Ty::Computed(v) | Ty::Inter(v) => v,
                t => vec![t],
            };
            let mut found = Vec::new();
            let mut unknown = false;
            for p in parts {
                match self.norm(&p) {
                    // A class is named, an instance is made.
                    Ty::Static(d) if !made => found.extend(self.places(d)),
                    Ty::Inst(d, _) if made => found.extend(self.places(d)),
                    Ty::Fun(f, s, _) => {
                        let s = &self.facts(f).symbols[s];
                        found.push((self.facts(f).path.clone(), s.span.start_byte));
                    }
                    Ty::Any | Ty::Foreign(_) => unknown = true,
                    _ => {}
                }
            }
            if !found.is_empty() {
                return Meant::Decl(found);
            }
            if !unknown {
                return Meant::Other;
            }
        }
        match self.bound(root, at) {
            Bind::Local => Meant::Local,
            Bind::External | Bind::Import => match self.import(at.f, root) {
                Some((spec, orig)) if self.bind(at.f, spec, orig).foreign => Meant::Other,
                _ => Meant::Unknown,
            },
            // A module-level variable of unknown value.
            Bind::None if self.value(root, at).is_some() => Meant::Local,
            Bind::None if lib::is_value(root) || lib::is_global(root) => Meant::Other,
            Bind::None => Meant::Unbound,
        }
    }

    /// Where the parts of a declaration are written.
    fn places(&self, d: usize) -> Vec<(PathBuf, usize)> {
        (self.decls[d].parts.iter())
            .map(|(f, i)| {
                let f = self.facts(*f);
                (f.path.clone(), f.types[*i].span.start_byte)
            })
            .collect()
    }

    /// `import { fireEvent } from "pkg"`: known by its name only.
    fn outside_name(&mut self, recv: &ReceiverExpr, at: At) -> Option<Answer> {
        let ReceiverExpr::Ident(n) = recv else {
            return None;
        };
        let outside = match self.bound(n, at) {
            Bind::External => true,
            Bind::None => lib::is_value(n),
            _ => false,
        };
        outside.then(|| Answer {
            name: n.clone(),
            args: String::new(),
            place: Place::Library,
            how: "import".to_string(),
        })
    }

    fn answer(&mut self, t: &Ty, recv: &ReceiverExpr, member: &str, how: String) -> Option<Answer> {
        // An alias of a type without a name (`type Ctx = A & B`) names it.
        let alias = match t {
            Ty::Ref(_, _, n, v) => Some((n.clone(), self.shown_args(v, 0))),
            _ => None,
        };
        let t = self.norm(t);
        let said = |name: &str, args: String, place| Answer {
            name: name.to_string(),
            args,
            place,
            how: how.clone(),
        };
        Some(match &t {
            Ty::Inst(d, _) | Ty::Static(d) => {
                let d = &self.decls[*d];
                let place = match d.parts.first() {
                    Some(&(f, i)) => Place::Type(self.files[f].0.path.clone(), i),
                    None => Place::Unknown,
                };
                said(d.name, String::new(), place)
            }
            Ty::Lib(n, v) => {
                let args = self.shown_args(v, 0);
                said(n.trim_start_matches("typeof "), args, Place::Library)
            }
            Ty::Foreign(n) => said(n, String::new(), Place::Library),
            Ty::Array(_) | Ty::Tuple(_) => {
                let e = self.element(&t);
                let args = self.shown_args(&[e], 0);
                said("Array", args, Place::Library)
            }
            // `import * as m`, a namespace: known by the name it is used under.
            Ty::Module(..) | Ty::Space(..) => match recv {
                ReceiverExpr::Ident(n) => said(n, String::new(), Place::Unknown),
                ReceiverExpr::FieldChain(v) => said(v.last()?, String::new(), Place::Unknown),
                _ => return None,
            },
            _ => {
                let part = self.part_with(&t, member);
                if let Some(a) = part.and_then(|p| self.answer(&p, recv, member, how.clone())) {
                    return Some(a);
                }
                let (n, args) = alias?;
                said(&n, args, Place::Unknown)
            }
        })
    }

    /// The part of a composed type that has the member: a repository's first.
    fn part_with(&mut self, t: &Ty, member: &str) -> Option<Ty> {
        let (Ty::Union(v) | Ty::Inter(v) | Ty::Computed(v)) = t else {
            return None;
        };
        let mut other = None;
        for p in v.iter().filter(|_| !member.is_empty()) {
            match self.member(p, member) {
                Some(m) if !m.syms.is_empty() => return Some(p.clone()),
                Some(_) if other.is_none() => other = Some(p.clone()),
                _ => {}
            }
        }
        other
    }

    fn shown_args(&mut self, args: &[Ty], nest: u8) -> String {
        if args.is_empty() {
            return String::new();
        }
        let v: Vec<String> = args.iter().map(|a| self.shown(a, nest)).collect();
        format!("<{}>", v.join(", "))
    }

    /// The text of a type argument, by the name it is written with.
    fn shown(&mut self, t: &Ty, nest: u8) -> String {
        if nest > 2 {
            return "any".to_string();
        }
        if let Ty::Ref(_, _, n, v) = t {
            return n.to_string() + &self.shown_args(v, nest + 1);
        }
        match self.norm(t) {
            Ty::Inst(d, v) => self.decls[d].name.to_string() + &self.shown_args(&v, nest + 1),
            Ty::Static(d) => format!("typeof {}", self.decls[d].name),
            Ty::Lib(n, v) => n.to_string() + &self.shown_args(&v, nest + 1),
            Ty::Foreign(n) | Ty::Var(n, _) => n.to_string(),
            Ty::Array(e) => match self.shown(&e, nest + 1) {
                e if e.chars().all(text::ident) => format!("{e}[]"),
                e => format!("Array<{e}>"),
            },
            Ty::Union(v) => {
                let v: Vec<String> = v.iter().map(|p| self.shown(p, nest + 1)).collect();
                match v.iter().any(|p| p == "any") {
                    true => "any".to_string(),
                    false => v.join(" | "),
                }
            }
            Ty::Nil => "undefined".to_string(),
            _ => "any".to_string(),
        }
    }
}
