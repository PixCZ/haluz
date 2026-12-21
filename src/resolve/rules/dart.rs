//! Dart-specific heritage, import combinator, and dispatch helpers.

use std::collections::HashMap;

use datafrog::Relation;

use super::facts::{Id, get};
use crate::ir::normalize_type_name;

/// Dart: the types a declaration's header (`class X extends A with M, N implements I`, `mixin M
/// on A`, `class X = A with M`) inherits bodies from: its superclass or `on` types, then its
/// mixins in order; an interface gives none. Names as `normalize_type_name` has them.
pub(super) fn dart_heritage(head: &str) -> (Vec<String>, Vec<String>) {
    let mut flat = String::new();
    let mut depth = 0usize;
    for ch in head.chars() {
        match ch {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => flat.push(' '),
            _ if depth == 0 => flat.push(ch),
            _ => {}
        }
    }
    let (mut bases, mut mixins, mut at) = (Vec::new(), Vec::new(), 0u8);
    for w in flat.split_whitespace() {
        match w {
            "extends" | "on" | "=" => at = 1,
            "with" => at = 2,
            "implements" => at = 0,
            w if at == 1 => bases.push(normalize_type_name(w)),
            w if at == 2 => mixins.push(normalize_type_name(w)),
            _ => {}
        }
    }
    (bases, mixins)
}

/// Dart: supertype `sup` as a declaration's header `head` writes it with an import prefix
/// (`p.Base`), if it does.
pub(super) fn dart_written<'s>(head: &'s str, sup: &str) -> Option<&'s str> {
    (head.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$' || c == '.')))
        .find(|w| (w.strip_suffix(sup)).is_some_and(|q| q.len() > 1 && q.ends_with('.')))
}

/// Dart: the combinators of one directive, `show:A,b;hide:A` (see `dart_directive`), as what
/// they show (all, or the names) and hide: a name passes when every one of them lets it.
pub(in crate::resolve) fn dart_combinator(c: &str) -> (Option<Vec<String>>, Vec<String>) {
    let (mut show, mut hide): (Option<Vec<String>>, Vec<String>) = (None, Vec::new());
    for c in c.split(';') {
        let names = |l: &str| l.split(',').map(str::to_string).collect::<Vec<_>>();
        match c.split_once(':') {
            Some(("show", l)) => {
                let l = names(l);
                show = Some(match show {
                    Some(s) => s.into_iter().filter(|n| l.contains(n)).collect(),
                    None => l,
                });
            }
            Some(("hide", l)) => hide.extend(names(l)),
            _ => {}
        }
    }
    (show, hide)
}

/// Dart: what `Runs(t, _)` holds (see `solve`), `t` reached at `depth` up the heritage.
pub(super) fn dart_runs(
    t: Id,
    her: &HashMap<Id, (Vec<Id>, Vec<Id>)>,
    supers: &Relation<(Id, Id)>,
    defines: &dyn Fn(Id) -> bool,
    depth: u8,
) -> Vec<Id> {
    if defines(t) {
        return vec![t];
    }
    if depth > 32 {
        return Vec::new();
    }
    let up: Vec<Id> = match her.get(&t) {
        Some((bases, mixins)) => match mixins.iter().rev().find(|&&y| defines(y)) {
            Some(&y) => return vec![y],
            None => bases.clone(),
        },
        None => get(supers, t).collect(),
    };
    (up.into_iter())
        .flat_map(|b| dart_runs(b, her, supers, defines, depth + 1))
        .collect()
}
