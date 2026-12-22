#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;

struct Order;
impl Order {
    fn total(&self) { hit("Order.total") }
}
struct Invoice;
trait Tr {
    fn total(&self); // #def Tr.total impls=Invoice.total#Tr
}
impl Tr for Invoice {
    fn total(&self) { hit("Invoice.total#Tr") }
}

fn helper() { hit("helper#outer") }
fn make() { hit("make#free") }

fn scope_item() {
    fn helper() { hit("helper#inner") }
    // @@ sc-item
    helper(); // @ helper#inner=exact helper#outer=absent
}

fn scope_block_item() {
    {
        fn helper() { hit("helper#block") }
        // @@ sc-item-block
        helper(); // @ helper#block=exact helper#outer=absent
    }
    helper(); // @ helper#outer=exact helper#block=absent
}

fn scope_let() {
    // @@ sc-pattern-shadow
    let helper = || hit("helper#closure");
    helper(); // @ helper#outer=absent helper#inner=absent helper#block=absent
}

// the generic parameter named Order shadows struct Order in this fn
fn scope_generic<Order: Tr>(o: Order) {
    // @@ sc-generic-shadow
    o.total(); // @ Tr.total=hierarchy Order.total=absent
}

// @@ ns-value-type
mod clock {
    use crate::hit::hit;
    pub fn now() { hit("clock.now") }
}
fn clock() { hit("clock#fn") }
struct Meter(i32);
fn meter_user() {
    clock::now(); // @ clock.now=exact clock#fn=absent
    clock(); // @ clock#fn=exact clock.now=absent
}

// @@ ns-assoc-self
impl Order {
    fn make() -> Order { hit("Order.make"); Order }
    fn twice(&self) {
        // @@ sc-assoc-not-lexical
        make(); // @ make#free=exact Order.make=absent
        // @@ ns-assoc-self
        Self::make(); // @ Order.make=exact
        self.total(); // @ Order.total=exact Tr.total=absent
    }
}

mod outer {
    use crate::hit::hit;
    // @@ sc-local-fn-vs-import
    pub fn helper() { hit("outer.helper") }
    pub fn go() {
        helper(); // @ outer.helper=exact helper#outer=absent
    }
}

fn main() {
    scope_item();
    scope_block_item();
    scope_let();
    scope_generic(Invoice);
    meter_user();
    Order.twice();
    outer::go();
}
