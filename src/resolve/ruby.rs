//! Ruby: what a call reaches on the class itself and on its instances, and the uses that only
//! name a method.

use super::*;
use crate::ir::MOD_STATIC;

/// The classes and modules around byte `at` of `f`, dotted; for a type that starts there
/// (`class Admin::PostsController`), the ones its own name writes too.
// shortcut: a name inside `class Admin::X` is looked up in `Admin` as well, which Ruby skips.
pub(super) fn home(f: &FileFacts, at: usize) -> Option<String> {
    let mut around: Vec<&TypeDef> = (f.types.iter())
        .filter(|t| t.span.start_byte <= at && at < t.span.end_byte)
        .collect();
    around.sort_by_key(|t| t.span.start_byte);
    let mut names: Vec<&str> = Vec::new();
    for t in around {
        let start = t.span.start_byte;
        let outer = f.generics.ruby_outer.iter().find(|(b, _)| *b == start);
        names.extend(outer.map(|(_, o)| o.as_str()));
        names.extend((start < at).then_some(t.name.as_str()));
    }
    // From the outermost: a name no module around declares is looked up at the top.
    (!names.is_empty()).then(|| format!("{}.{}", twins::GLOBAL, names.join(".")))
}

/// Whether `t` is declared as `class owner::X`.
pub(super) fn written_in(f: &FileFacts, t: &TypeDef, owner: &str) -> bool {
    (f.generics.ruby_outer.iter())
        .any(|(b, o)| *b == t.span.start_byte && o.rsplit('.').next() == Some(owner))
}

impl QuerySession {
    /// The supertypes of `ty` as written: whether each gives its methods to the class itself.
    fn ruby_supers(&self, ty: &str) -> Vec<(String, bool)> {
        (self.named_type_defs(ty).into_iter())
            .filter(|(f, t)| f.lang == LangId::Ruby && t.name == ty)
            .flat_map(|(f, t)| {
                t.supertypes.iter().map(|s| {
                    let edge = |(a, b): &(String, String)| a == ty && b == s;
                    (s.clone(), f.generics.ruby_extends.iter().any(edge))
                })
            })
            .collect()
    }

    fn ruby_module(&self, ty: &str) -> bool {
        (self.named_type_defs(ty).iter()).any(|(_, t)| t.name == ty && t.kind == TypeKind::Trait)
    }

    /// Where a call on `ty`, the class itself or an instance, finds its method: each type, and
    /// whether its class-level (`def self.m`) methods are meant.
    fn ruby_reach(&self, ty: &str, class_side: bool) -> Vec<(String, bool)> {
        let mut line = vec![ty.to_string()];
        let mut extended = Vec::new();
        let mut at = 0;
        while let Some(t) = line.get(at).cloned() {
            at += 1;
            let module = at > 1 && self.ruby_module(&t);
            for (s, extends) in self.ruby_supers(&t) {
                if !extends && !line.contains(&s) {
                    line.push(s);
                // An included module brings along only a concern's `ClassMethods`.
                } else if extends && (!module || s == "ClassMethods") {
                    extended.push(s);
                }
            }
        }
        if !class_side {
            return line.into_iter().map(|t| (t, false)).collect();
        }
        line.retain(|t| t == ty || !self.ruby_module(t));
        let mixed = (extended.iter()).flat_map(|m| self.ruby_reach(m, false));
        line.into_iter().map(|t| (t, true)).chain(mixed).collect()
    }

    /// Whether the class `ty` itself has the methods of the module `module`, or of the
    /// `ClassMethods` in it.
    pub(super) fn ruby_extended(&self, ty: &str, module: &str) -> bool {
        let brings = self.ruby_supers(module);
        let brings = |t: &String| brings.iter().any(|(s, extends)| *extends && s == t);
        (self.ruby_reach(ty, true).iter()).any(|(t, own)| !own && (t == module || brings(t)))
    }

    /// Whether a call is on a class (`Post.m`, `self` in `def self.m`) or on an instance; `None`
    /// where the source does not say (a class body's block may run as either).
    fn ruby_class_side(&self, path: &Path, facts: &FileFacts, call: &CallSite) -> Option<bool> {
        match call.receiver.as_ref()? {
            ReceiverExpr::This => {
                let on_class = (self.sources.get(path))
                    .and_then(|s| s.get(call.byte_offset..))
                    .is_some_and(|s| s.starts_with("self.class"));
                let sym = facts.symbols.get(call.enclosing_symbol?)?;
                (sym.kind != SymbolKind::Test).then(|| on_class || sym.decl.has(MOD_STATIC))
            }
            ReceiverExpr::Ident(n) => Some(starts_uppercase(n)),
            ReceiverExpr::Constructed(_) | ReceiverExpr::FieldChain(_) => Some(false),
            _ => None,
        }
    }

    /// The label of a Ruby call the matcher kept as `row`: weaker where the source only names
    /// the method or the queried one is on the other side (`def self.m` against `def m`);
    /// `None` when it cannot be the queried one. Other languages' rows stay.
    pub(super) fn ruby_judge(
        &mut self,
        path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        (owner, defs): (Option<&str>, &[MatchedDef]),
        (confidence, reason): (Confidence, String),
    ) -> Option<(Confidence, String)> {
        if facts.lang != LangId::Ruby {
            return Some((confidence, reason));
        }
        if facts.generics.ruby_named.contains(&call.byte_offset) {
            return Some((Confidence::Probable, format!("named by a symbol, {reason}")));
        }
        let Some(owner) = owner else {
            // A constant found through the modules around the use, or a bare name of a script or
            // spec, where nothing says whose method it is.
            let constant = confidence == Confidence::Unresolved
                && matches!(call.receiver, Some(ReceiverExpr::Unknown));
            let free = defs.iter().any(|d| d.def.owner_type.is_none());
            let nobody = call.receiver.is_none() && call.args.is_empty() && !free;
            return Some(match constant || nobody {
                true if !defs.is_empty() => (Confidence::Probable, "name only".to_string()),
                _ => (confidence, reason),
            });
        };
        let Some(class_side) = self.ruby_class_side(path, facts, call) else {
            return Some((confidence, reason));
        };
        let recv = call.receiver.as_ref()?;
        let Some((ty, _)) = self.resolve_receiver_type(path, facts, call, recv, 0) else {
            return Some((confidence, reason));
        };
        let base = normalize_type_name(&ty);
        // `module_function`, `extend self`: a module's methods are on both sides.
        if defs.is_empty() || class_side && self.ruby_module(&base) {
            return Some((confidence, reason));
        }
        let reach = self.ruby_reach(&base, class_side);
        let reaches = |r: &[(String, bool)], t: &str| r.iter().any(|(x, _)| x == t);
        if !class_side && !reaches(&reach, owner) && self.ruby_extended(&base, owner) {
            return None;
        }
        let right_side = defs.iter().any(|d| {
            let on_class = d.def.decl.has(MOD_STATIC);
            let Some(o) = d.def.owner_type.as_deref() else {
                return false;
            };
            // Constants are neither.
            d.def.kind == SymbolKind::Variable
                || reach.iter().any(|(t, c)| t == o && *c == on_class)
                // An override in a subclass of the receiver's type.
                || (on_class == class_side && reaches(&self.ruby_reach(o, class_side), &base))
        });
        // ActionMailer runs `UserMailer.welcome` as the instance method.
        let mailer = class_side && reach.iter().any(|(t, _)| t.ends_with("Mailer"));
        if right_side || mailer {
            return Some((confidence, reason));
        }
        let side = if class_side { "class" } else { "instance" };
        Some((
            confidence.max(Confidence::Probable),
            format!("{reason}, called on the {side}"),
        ))
    }
}
