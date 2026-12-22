#![allow(dead_code, unused, irrefutable_let_patterns)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;

struct Order(u32);
impl Order {
    fn total(&self) -> u32 { hit("Order.total"); self.0 }
    fn bump(&mut self) { hit("Order.bump") }
}
struct Invoice;
impl Invoice {
    fn total(&self) -> u32 { hit("Invoice.total"); 0 }
}
enum Event {
    Created { order: Order },
    Paid(Order, Invoice),
    Refund(Invoice),
}
struct Pair {
    order: Order,
    invoice: Invoice,
}

fn handle(ev: Event) {
    match ev {
        Event::Created { order } => {
            // @@ pat-struct
            order.total(); // @ Order.total=exact Invoice.total=absent
        }
        Event::Paid(o, inv) => {
            // @@ pat-tuple-struct
            inv.total(); // @ Invoice.total=exact Order.total=absent
        }
        Event::Refund(i) => {}
    }
}
fn by_ref(ev: &Event) -> u32 {
    if let Event::Created { order: o } = ev {
        // @@ pat-default-binding
        o.total(); // @ Order.total=exact Invoice.total=absent
    }
    match ev {
        // @@ pat-or
        Event::Created { order: x } | Event::Paid(x, _) => x.total(), // @ Order.total=exact Invoice.total=absent
        Event::Refund(r) => r.total(), // @ Invoice.total=exact Order.total=absent
    }
}

fn main() {
    handle(Event::Created { order: Order(1) });
    handle(Event::Paid(Order(2), Invoice));
    by_ref(&Event::Created { order: Order(3) });
    by_ref(&Event::Paid(Order(4), Invoice));
    by_ref(&Event::Refund(Invoice));
    // @@ pat-struct-let
    let Pair { order, .. } = Pair { order: Order(5), invoice: Invoice };
    order.total(); // @ Order.total=exact Invoice.total=absent
    // @@ pat-tuple
    let (a, b) = (Invoice, Order(6));
    a.total(); // @ Invoice.total=exact Order.total=absent
    let ((x, _), y) = ((Order(7), 0), Invoice);
    y.total(); // @ Invoice.total=exact Order.total=absent
    let mut p = Pair { order: Order(8), invoice: Invoice };
    // @@ pat-binding-mode
    let Pair { order: ref mut om, ref invoice } = p;
    om.bump(); // @ Order.bump=exact
    invoice.total(); // @ Invoice.total=exact Order.total=absent
    // @@ pat-identifier-at
    let whole @ Order(_) = Order(9);
    whole.total(); // @ Order.total=exact Invoice.total=absent
    // @@ pat-let-else
    let Some(found) = Some(Invoice) else { return };
    found.total(); // @ Invoice.total=exact Order.total=absent
    let list = [Order(1), Order(2), Order(3)];
    // @@ pat-slice
    if let [first, .., last] = &list {
        last.total(); // @ Order.total=exact Invoice.total=absent
    }
    let pairs = vec![(Invoice, Order(4))];
    // @@ pat-closure-param
    pairs.iter().for_each(|(i, o)| {
        o.total(); // @ Order.total=exact Invoice.total=absent
    });
    // @@ pat-nested
    if let Some(Pair { invoice: inv, .. }) = Some(Pair { order: Order(1), invoice: Invoice }) {
        inv.total(); // @ Invoice.total=exact Order.total=absent
    }
}
