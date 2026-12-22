#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;
use std::fmt;

struct Order;
struct Invoice;
impl Order {
    fn total(&self) -> i32 { hit("Order.total"); 1 }
    fn bump(&self) { hit("Order.bump") }
}
impl Invoice {
    fn total(&self) -> i32 { hit("Invoice.total"); 2 }
}
struct Holder {
    o: Order,
    b: Box<Order>,
    v: Vec<Order>,
    t: (Order, Invoice),
}
#[derive(Clone)]
struct Derived;
impl Derived {
    fn id(&self) { hit("Derived.id") }
}
struct Manual;
impl Clone for Manual {
    fn clone(&self) -> Manual { hit("Manual.clone"); Manual }
}
impl Manual {
    fn id(&self) { hit("Manual.id") }
}
struct Guard;
impl Drop for Guard {
    fn drop(&mut self) { hit("Guard.drop") }
}
impl fmt::Display for Order {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { hit("Order.fmt"); write!(f, "o") }
}
struct MyErr;
impl From<std::num::ParseIntError> for MyErr {
    fn from(_: std::num::ParseIntError) -> MyErr { hit("MyErr.from"); MyErr }
}
fn plus(o: &Order) { hit("plus") }
fn minus(o: &Order) { hit("minus") }
fn parse(s: &str) -> Result<i32, MyErr> {
    // @@ op-try-from
    let n = s.parse::<i32>()?; // @ MyErr.from=listed
    Ok(n)
}
fn takes_order(o: Order) -> Order { o }

fn main() {
    let order = Order;
    let inv = Invoice;
    // @@ call-closure
    let f = |o: &Order| o.total(); // @ Order.total=exact Invoice.total=absent
    f(&order); // @ Order.total=absent plus=absent
    // @@ call-fn-pointer
    let fp: fn(&Order) = plus;
    fp(&order); // @ plus=probable minus=probable
    // @@ expr-path-as-value
    let v = vec![Order, Order];
    v.iter().for_each(Order::bump); // @ Order.bump=listed
    // @@ expr-field-types
    let h = Holder { o: Order, b: Box::new(Order), v: vec![Order], t: (Order, Invoice) };
    h.o.total(); // @ Order.total=exact Invoice.total=absent
    h.b.total(); // @ Order.total=exact Invoice.total=absent
    h.v[0].total(); // @ Order.total=exact Invoice.total=absent
    // @@ expr-tuple-index
    h.t.0.total(); // @ Order.total=exact Invoice.total=absent
    h.t.1.total(); // @ Invoice.total=exact Order.total=absent
    // @@ expr-call-return-chain
    takes_order(Order).total(); // @ Order.total=exact Invoice.total=absent
    // @@ derive-clone
    Derived.clone().id(); // @ Derived.id=exact Manual.clone=absent Manual.id=absent
    Manual.clone().id(); // @ Manual.clone=exact Manual.id=exact Derived.id=absent
    // @@ trait-drop
    let g = Guard;
    drop(g); // @ Guard.drop=listed
    // @@ trait-display-format
    let s = format!("{}", order); // @ Order.fmt=listed
    let s2 = order.to_string(); // @ Order.fmt=listed
    // @@ macro-std-args
    println!("{}", order.total()); // @ Order.total=exact Invoice.total=absent
    let w = vec![inv.total(), order.total()]; // @ Order.total=exact Invoice.total=exact
    assert_eq!(order.total(), 1); // @ Order.total=exact
    // @@ expr-return-struct-init
    let o2 = if true { Order } else { Order };
    o2.total(); // @ Order.total=exact Invoice.total=absent
    parse("1");
}
