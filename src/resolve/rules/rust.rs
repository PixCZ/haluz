//! Rust: module scope of names.

use crate::ir::{FileFacts, Import};

/// The smallest inline `mod` of `f` holding byte `at`; `None` is the file's own module.
pub(super) fn mod_at(f: &FileFacts, at: usize) -> Option<(usize, usize)> {
    (f.generics.rust_mods.iter())
        .filter(|&&(s, e)| s <= at && at < e)
        .min_by_key(|&&(s, e)| e - s)
        .copied()
}

/// The imports written in the module that holds byte `at` (not those of modules nested in it).
pub(super) fn mod_imports(f: &FileFacts, at: usize) -> impl Iterator<Item = &Import> {
    let here = mod_at(f, at);
    (f.generics.rust_use_at.iter())
        .filter(move |&&(_, u)| mod_at(f, u) == here)
        .filter_map(|&(i, _)| f.imports.get(i))
}
