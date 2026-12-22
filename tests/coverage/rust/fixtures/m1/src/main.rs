#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;

struct Order;
struct Invoice;
impl Order {
    fn total(&self) { hit("Order.total") }
    fn make() -> Order { hit("Order.make"); Order }
}
impl Invoice {
    fn total(&self) { hit("Invoice.total") }
    fn make() -> Invoice { hit("Invoice.make"); Invoice }
}
fn show() { hit("show#fn") }
fn helper2() { hit("helper2") }

macro_rules! show { () => { hit("show#macro") }; }
// @@ mbe-fragment-expr
macro_rules! total_of {
    ($o:expr) => {
        $o.total() // @ Order.total=probable Invoice.total=probable
    };
}
macro_rules! make_via {
    ($t:ty) => {
        <$t>::make()
    };
}
macro_rules! make_fn {
    ($n:ident) => {
        fn $n() { hit(stringify!($n)) }
    };
}
macro_rules! twice {
    ($e:expr) => {{ $e; $e }};
}
macro_rules! each {
    ($($o:expr),*) => { $( $o.total(); )* };
}
make_fn!(gen_one); // @ gen_one=def

fn main() {
    // @@ macro-namespace
    show(); // @ show#fn=exact
    show!(); // @ show#fn=absent
    // @@ mbe-fragment-expr
    total_of!(Order); // @ Order.total=exact Invoice.total=absent
    total_of!(Invoice); // @ Invoice.total=exact Order.total=absent
    // @@ mbe-fragment-ty
    make_via!(Order); // @ Order.make=exact Invoice.make=absent
    make_via!(Invoice); // @ Invoice.make=exact Order.make=absent
    // @@ mbe-generated-def
    gen_one(); // @ gen_one=exact
    // @@ mbe-args-calls
    twice!(helper2()); // @ helper2=exact
    // @@ mbe-repetition
    each!(Order, Invoice); // @ Order.total=exact Invoice.total=exact
}
