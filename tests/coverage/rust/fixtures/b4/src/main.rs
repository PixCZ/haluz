#![allow(dead_code, unused)]
#[macro_use]
extern crate b4dep as dep;
#[path = "../../hit.rs"]
mod hit;
use hit::hit;
#[path = "storage_impl.rs"]
mod storage;

mod a {
    pub fn helper() { crate::hit("a.helper") }
}
mod b {
    pub fn helper() { crate::hit("b.helper") }
}
mod shadow {
    use crate::a::*;
    use crate::b::helper;
    pub fn run() {
        // @@ name-glob-vs-explicit
        helper(); // @ b.helper=exact a.helper=absent
    }
}
mod local {
    use crate::a::*;
    fn helper() { crate::hit("local.helper") }
    pub fn run() {
        // @@ name-glob-vs-local
        helper(); // @ local.helper=exact a.helper=absent
    }
}
mod my {
    pub struct Vec;
    impl Vec {
        pub fn new() -> Vec { crate::hit("Vec.new#my"); Vec }
    }
}
mod uses_my {
    use crate::my::Vec;
    pub fn run() {
        // @@ prel-std-shadow
        let v = Vec::new(); // @ Vec.new#my=exact
    }
}
mod uses_prelude {
    pub fn run() {
        // @@ prel-std-shadow
        let v: Vec<u8> = Vec::new(); // @ Vec.new#my=absent
    }
}

#[cfg(unix)]
fn platform() { hit("platform#unix") }
#[cfg(windows)]
fn platform() { hit("platform#windows") }
#[cfg(feature = "fast")]
fn speed() { hit("speed#fast") }
#[cfg(not(feature = "fast"))]
fn speed() { hit("speed#slow") }

macro_rules! touch {
    ($r:expr) => {
        // @@ mbe-fragment-expr
        $r.save() // @ Store.save=probable
    };
}

fn main() {
    // @@ extern-crate-rename
    dep::Engine.start(); // @ Engine.start#core=exact Engine.start#alt=absent
    dep::inner::Engine.start(); // @ Engine.start#core=exact Engine.start#alt=absent
    dep::alt::Engine.start(); // @ Engine.start#alt=exact Engine.start#core=absent
    // @@ prel-extern
    b4dep::alt::Engine.start(); // @ Engine.start#alt=exact Engine.start#core=absent
    // @@ mod-path-attribute
    storage::Store.save(); // @ Store.save=exact Repo.save#core=absent
    shadow::run();
    local::run();
    uses_my::run();
    uses_prelude::run();
    // @@ cfg-attribute
    platform(); // @ platform#unix=probable platform#windows=probable
    speed(); // @ speed#fast=probable speed#slow=probable
    // @@ macro-export-path
    save_it!(dep::inner::Repo); // @ Repo.save#core=exact Store.save=absent
    save_it!(storage::Store); // @ Store.save=exact Repo.save#core=absent
    touch!(storage::Store); // @ Store.save=exact Repo.save#core=absent
}
