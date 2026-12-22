#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;
use std::fmt::{self, Display};

trait Show {
    fn show(&self) -> String; // #def Show.show impls=Show.show#blanket,Order.show
}
impl<T: Display> Show for T {
    fn show(&self) -> String { hit("Show.show#blanket"); self.to_string() }
}

struct Order;
impl Show for Order {
    fn show(&self) -> String { hit("Order.show"); String::from("order") }
}

struct Price(i64);
impl Display for Price {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "{}", self.0) }
}

trait Describe: Show {
    // @@ impl-blanket-bound
    fn describe(&self) -> String { hit("Describe.describe"); self.show() } // @ Show.show=hierarchy Show.show#blanket=probable Order.show=probable
}
impl<T: Show> Describe for T {}

fn via<S: Show>(s: &S) -> String {
    // @@ impl-blanket-bound
    s.show() // @ Show.show=hierarchy Show.show#blanket=probable Order.show=probable
}
fn via_dyn(s: &dyn Show) -> String {
    s.show() // @ Show.show=hierarchy Show.show#blanket=probable Order.show=probable
}

fn main() {
    // @@ impl-blanket-concrete
    5.show(); // @ Show.show#blanket=exact Show.show=hierarchy Order.show=absent
    Price(3).show(); // @ Show.show#blanket=exact Show.show=hierarchy Order.show=absent
    "text".show(); // @ Show.show#blanket=exact Show.show=hierarchy Order.show=absent
    Order.show(); // @ Order.show=exact Show.show=hierarchy Show.show#blanket=absent
    Order.describe(); // @ Describe.describe=exact
    Price(4).describe(); // @ Describe.describe=exact
    via(&Order);
    via(&Price(5));
    via_dyn(&Order);
    via_dyn(&7u8);
    let p = Price(6);
    // @@ impl-blanket-concrete
    p.to_string(); // @ Show.show#blanket=absent Show.show=absent
}
