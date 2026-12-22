#![allow(dead_code, unused, unused_assignments)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;
use std::str::FromStr;

struct Order(u32);
impl Order {
    fn total(&self) -> u32 { hit("Order.total"); self.0 }
}
impl Default for Order {
    fn default() -> Order { hit("Order.default"); Order(1) }
}
struct Invoice;
impl Invoice {
    fn total(&self) -> u32 { hit("Invoice.total"); 0 }
}
impl Default for Invoice {
    fn default() -> Invoice { hit("Invoice.default"); Invoice }
}
struct Port(u16);
impl Port {
    fn number(&self) -> u16 { hit("Port.number"); self.0 }
}
impl FromStr for Port {
    type Err = ();
    fn from_str(s: &str) -> Result<Port, ()> { hit("Port.from_str"); s.parse().map(Port).map_err(|_| ()) }
}
struct Host;
impl FromStr for Host {
    type Err = ();
    fn from_str(s: &str) -> Result<Host, ()> { hit("Host.from_str"); Ok(Host) }
}

fn use_order(_: &Order) {}
fn build() -> Vec<Order> {
    let mut out = Vec::new();
    // @@ type-inferred-expected
    out.push(Default::default()); // @ Order.default=exact Invoice.default=absent
    out
}

fn main() {
    let mut v = Vec::new();
    v.push(Order(1));
    for o in &v {
        o.total(); // @ Order.total=exact Invoice.total=absent
    }
    v[0].total(); // @ Order.total=exact Invoice.total=absent
    // @@ type-inferred-later-use
    let x = Default::default(); // @ Order.default=exact Invoice.default=absent
    use_order(&x);
    x.total(); // @ Order.total=exact Invoice.total=absent
    let y: Invoice = Default::default(); // @ Invoice.default=exact Order.default=absent
    let all: Vec<Order> = vec![Order(2)].into_iter().collect();
    all[0].total(); // @ Order.total=exact Invoice.total=absent
    // @@ type-inferred-parse
    let p: Port = "80".parse().unwrap(); // @ Port.from_str=listed Host.from_str=absent
    p.number(); // @ Port.number=exact
    let q = "81".parse::<Port>().unwrap(); // @ Port.from_str=listed Host.from_str=absent
    q.number(); // @ Port.number=exact
    let h = "x".parse::<Host>(); // @ Host.from_str=listed Port.from_str=absent
    let r = Port::from_str("82").unwrap(); // @ Port.from_str=exact Host.from_str=absent
    let mut later = None;
    if v.len() > 5 {
        later = None;
    }
    // @@ type-inferred-deferred
    later = Some(Invoice::default()); // @ Invoice.default=exact
    later.unwrap().total(); // @ Invoice.total=exact Order.total=absent
    // @@ expr-call-return-chain
    build()[0].total(); // @ Order.total=exact Invoice.total=absent
}
