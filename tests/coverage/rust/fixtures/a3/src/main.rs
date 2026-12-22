#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

struct Repo {
    name: String,
}
impl Repo {
    fn save(&self) { hit("Repo.save") }
    fn rename(&mut self) { hit("Repo.rename") }
    fn id(&self) -> u32 { hit("Repo.id"); 1 }
}

struct Wrapper(Repo);
impl Deref for Wrapper {
    type Target = Repo;
    fn deref(&self) -> &Repo { hit("Wrapper.deref"); &self.0 }
}
impl DerefMut for Wrapper {
    fn deref_mut(&mut self) -> &mut Repo { hit("Wrapper.deref_mut"); &mut self.0 }
}
impl Wrapper {
    fn id(&self) -> u32 { hit("Wrapper.id"); 2 }
}

struct Outer(Wrapper);
impl Deref for Outer {
    type Target = Wrapper;
    fn deref(&self) -> &Wrapper { hit("Outer.deref"); &self.0 }
}

fn takes(r: &Repo) {}

fn repo() -> Repo {
    Repo { name: String::from("r") }
}

fn main() {
    let mut w = Wrapper(repo());
    // @@ mc-autoderef
    w.save(); // @ Repo.save=exact Wrapper.deref=exact Wrapper.deref_mut=absent
    // @@ mc-autoderef-mut
    w.rename(); // @ Repo.rename=exact Wrapper.deref_mut=exact Wrapper.deref=absent
    // @@ mc-autoderef-inherent-first
    w.id(); // @ Wrapper.id=exact Repo.id=absent Wrapper.deref=absent
    // @@ op-deref-explicit
    (*w).id(); // @ Repo.id=exact Wrapper.deref=exact Wrapper.id=absent
    // @@ coerce-deref
    takes(&w); // @ Wrapper.deref=exact
    // @@ field-autoderef
    w.name.len(); // @ Wrapper.deref=exact
    w.name = String::from("n"); // @ Wrapper.deref_mut=exact Wrapper.deref=absent
    let r = &w;
    // @@ mc-autoderef
    r.save(); // @ Repo.save=exact Wrapper.deref=exact
    let o = Outer(Wrapper(repo()));
    o.save(); // @ Repo.save=exact Outer.deref=exact Wrapper.deref=exact
    o.id(); // @ Wrapper.id=exact Outer.deref=exact Repo.id=absent Wrapper.deref=absent
    let b = Box::new(repo());
    // @@ special-box-rc
    b.save(); // @ Repo.save=exact Wrapper.deref=absent
    let shared = Rc::new(Wrapper(repo()));
    // @@ special-box-rc
    shared.save(); // @ Repo.save=exact Wrapper.deref=exact
    shared.id(); // @ Wrapper.id=exact Repo.id=absent
}
