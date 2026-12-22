#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;

struct Order(u32);
impl Order {
    fn total(&self) -> u32 { hit("Order.total"); self.0 }
}
struct Invoice;
impl Invoice {
    fn total(&self) -> u32 { hit("Invoice.total"); 0 }
}

struct OrderIter(u32);
impl Iterator for OrderIter {
    type Item = Order;
    fn next(&mut self) -> Option<Self::Item> { hit("OrderIter.next"); if self.0 == 0 { None } else { self.0 -= 1; Some(Order(self.0 + 1)) } }
}
struct Orders(u32);
impl IntoIterator for Orders {
    type Item = Order;
    type IntoIter = OrderIter;
    fn into_iter(self) -> OrderIter { hit("Orders.into_iter"); OrderIter(self.0) }
}

trait Make {
    type Output;
    fn make(&self) -> Self::Output; // #def Make.make impls=OrderMaker.make,InvoiceMaker.make
}
struct OrderMaker;
impl Make for OrderMaker {
    type Output = Order;
    fn make(&self) -> Order { hit("OrderMaker.make"); Order(7) }
}
struct InvoiceMaker;
impl Make for InvoiceMaker {
    type Output = Invoice;
    fn make(&self) -> Invoice { hit("InvoiceMaker.make"); Invoice }
}

fn via_bound<M: Make<Output = Order>>(m: &M) -> u32 {
    // @@ assoc-type-projection
    m.make().total() // @ Order.total=exact Invoice.total=absent Make.make=hierarchy
}
fn proj<I: Iterator>(mut i: I) -> Option<<I as Iterator>::Item> {
    // @@ assoc-type-bound
    i.next() // @ OrderIter.next=hierarchy
}
fn out<M: Make>(m: &M) -> M::Output {
    m.make() // @ Make.make=hierarchy OrderMaker.make=probable InvoiceMaker.make=probable
}

fn main() {
    let mut it = OrderIter(3);
    // @@ assoc-type-concrete
    let o = it.next().unwrap(); // @ OrderIter.next=exact
    o.total(); // @ Order.total=exact Invoice.total=absent
    // @@ expr-for-loop
    for o in Orders(2) { // @ Orders.into_iter=exact OrderIter.next=exact
        o.total(); // @ Order.total=exact Invoice.total=absent
    }
    // @@ assoc-type-concrete
    OrderMaker.make().total(); // @ OrderMaker.make=exact Order.total=exact Invoice.total=absent InvoiceMaker.make=absent
    InvoiceMaker.make().total(); // @ InvoiceMaker.make=exact Invoice.total=exact Order.total=absent
    via_bound(&OrderMaker);
    // @@ assoc-type-bound
    proj(OrderIter(1)).unwrap().total(); // @ Order.total=exact Invoice.total=absent
    out(&InvoiceMaker).total(); // @ Invoice.total=exact Order.total=absent
    out(&OrderMaker).total(); // @ Order.total=exact Invoice.total=absent
    // @@ expr-closure-infer
    OrderIter(2).map(|o| o.total()).count(); // @ Order.total=exact OrderIter.next=listed Invoice.total=absent
    OrderIter(3).filter(|o| o.total() > 1).last().unwrap().total(); // @ Order.total=exact OrderIter.next=listed
}
