#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;

mod traits {
    pub trait Describe {
        fn describe(&self); // #def Describe.describe impls=Order.describe#Describe
    }
    pub trait Label {
        fn name(&self); // #def Label.name impls=Order.name#Label
    }
    pub trait Tag {
        fn name(&self); // #def Tag.name impls=Order.name#Tag
    }
    pub trait Go {
        fn go(&self); // #def Go.go impls=Order.go#Go
    }
}
use traits::{Describe, Go};

pub struct Order;
impl Order {
    fn describe(&self) { hit("Order.describe#inherent") }
    fn go(&mut self) { hit("Order.go#inherent") }
}
impl traits::Describe for Order {
    fn describe(&self) { hit("Order.describe#Describe") }
}
impl traits::Label for Order {
    fn name(&self) { hit("Order.name#Label") }
}
impl traits::Tag for Order {
    fn name(&self) { hit("Order.name#Tag") }
}
impl traits::Go for Order {
    fn go(&self) { hit("Order.go#Go") }
}

mod only_label {
    use crate::traits::Label;
    pub fn run(o: &crate::Order) {
        // @@ mc-trait-in-scope
        o.name(); // @ Order.name#Label=exact Label.name=hierarchy Order.name#Tag=absent Tag.name=absent
    }
}
mod only_tag {
    use crate::traits::Tag as _;
    pub fn run(o: &crate::Order) {
        o.name(); // @ Order.name#Tag=exact Tag.name=hierarchy Order.name#Label=absent Label.name=absent
    }
}
mod both {
    use crate::traits::{Label, Tag};
    pub fn run(o: &crate::Order) {
        // @@ call-disambiguate
        Label::name(o); // @ Order.name#Label=exact Order.name#Tag=absent
        <crate::Order as Tag>::name(o); // @ Order.name#Tag=exact Order.name#Label=absent
    }
}

fn main() {
    let mut o = Order;
    // @@ mc-inherent-first
    o.describe(); // @ Order.describe#inherent=exact Order.describe#Describe=absent Describe.describe=absent
    // @@ call-disambiguate
    Describe::describe(&o); // @ Order.describe#Describe=exact Describe.describe=hierarchy Order.describe#inherent=absent
    <Order as Describe>::describe(&o); // @ Order.describe#Describe=exact Order.describe#inherent=absent
    Order::describe(&o); // @ Order.describe#inherent=exact Order.describe#Describe=absent
    // @@ mc-autoref-order
    o.go(); // @ Order.go#Go=exact Go.go=hierarchy Order.go#inherent=absent
    (&mut o).go(); // @ Order.go#inherent=exact Order.go#Go=absent
    // @@ mc-autoref-order
    Order::go(&mut o); // @ Order.go#inherent=exact Order.go#Go=absent
    only_label::run(&o);
    only_tag::run(&o);
    both::run(&o);
}
