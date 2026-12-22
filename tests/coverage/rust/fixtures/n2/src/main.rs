#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;

mod shapes;
#[path = "odd_name.rs"]
mod renamed;

mod a {
    use crate::hit::hit;
    pub fn f() { hit("a.f") }
    pub fn g() { hit("a.g") }
    pub mod deep {
        use crate::hit::hit;
        pub fn dfun() { hit("deep.dfun") }
        pub struct S;
        impl S {
            pub fn go(&self) { hit("S.go") }
        }
    }
    pub trait Hello {
        fn hello(&self) { hit("Hello.hello") }
    }
    impl Hello for u8 {}
}
mod b {
    use crate::hit::hit;
    pub fn bfun() { hit("b.bfun") }
    pub fn bother() { hit("b.bother") }
}
mod reexp {
    pub use crate::a::deep::dfun as deepf;
    pub use crate::b::*;
    pub use crate::a::deep::S;
}

mod use_rename {
    use crate::a::f as renamed_f;
    pub fn run() {
        // @@ use-as-rename
        renamed_f(); // @ a.f=exact a.g=absent
    }
}
mod use_brace {
    use crate::a::{self, g, deep::{self as d, S}};
    pub fn run() {
        // @@ use-brace-self
        g(); // @ a.g=exact a.f=absent
        a::f(); // @ a.f=exact a.g=absent
        d::dfun(); // @ deep.dfun=exact b.bfun=absent
        S.go(); // @ S.go=exact
    }
}
mod use_glob {
    use crate::b::*;
    pub fn run() {
        // @@ use-glob
        bfun(); // @ b.bfun=exact b.bother=absent
    }
}
mod use_reexport {
    use crate::reexp::*;
    pub fn run() {
        // @@ use-pub-reexport
        deepf(); // @ deep.dfun=exact
        bother(); // @ b.bother=exact b.bfun=absent
        S.go(); // @ S.go=exact
    }
}
mod use_underscore {
    use crate::a::Hello as _;
    pub fn run() {
        // @@ use-underscore-trait
        7u8.hello(); // @ Hello.hello=exact
    }
}
mod use_extern {
    use crate::hit::hit;
    pub fn run() {
        // @@ path-simple-absolute
        crate::a::f(); // @ a.f=exact a.g=absent
        self::local();  // @ local=exact
    }
    fn local() { hit("local") }
}

fn main() {
    // @@ mod-file-layout
    shapes::area(); // @ shapes.area=exact circle.area=absent
    shapes::circle::area(); // @ circle.area=exact shapes.area=absent
    shapes::circle::Circle.radius(); // @ Circle.radius=exact
    shapes::via_super();
    shapes::circle::up();
    // @@ mod-path-attribute
    renamed::custom(); // @ renamed.custom=exact
    use_rename::run();
    use_brace::run();
    use_glob::run();
    use_reexport::run();
    use_underscore::run();
    use_extern::run();
}
