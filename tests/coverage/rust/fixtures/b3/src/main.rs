#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;

struct Order(u32);
impl Order {
    fn new() -> Order { hit("Order.new"); Order(1) }
    fn total(&self) -> u32 { hit("Order.total"); self.0 }
}
struct Invoice;
impl Invoice {
    fn total(&self) -> u32 { hit("Invoice.total"); 0 }
}
impl Default for Order {
    fn default() -> Order { hit("Order.default"); Order(2) }
}
impl Default for Invoice {
    fn default() -> Invoice { hit("Invoice.default"); Invoice }
}

struct Boxed<T>(T);
impl<T> Boxed<T> {
    fn wrap(t: T) -> Boxed<T> { hit("Boxed.wrap"); Boxed(t) }
    fn get(&self) -> &T { hit("Boxed.get"); &self.0 }
}
impl Boxed<Order> {
    fn special(&self) { hit("Boxed.special#Order") }
}
impl Boxed<Invoice> {
    fn special(&self) { hit("Boxed.special#Invoice") }
}

fn make<T: Default>() -> T {
    // @@ bound-assoc-fn
    T::default() // @ Order.default=probable Invoice.default=probable
}

fn main() {
    let mut v = Vec::<Order>::new();
    // @@ type-relative-path
    v.push(Order::new()); // @ Order.new=exact
    v[0].total(); // @ Order.total=exact Invoice.total=absent
    let w = std::iter::once(Order(3)).collect::<Vec<Order>>();
    w[0].total(); // @ Order.total=exact Invoice.total=absent
    <Order as Default>::default().total(); // @ Order.default=exact Order.total=exact Invoice.default=absent Invoice.total=absent
    // @@ qpath-type-only
    <Order>::new(); // @ Order.new=exact
    // @@ generic-turbofish
    make::<Invoice>().total(); // @ Invoice.total=exact Order.total=absent
    make::<Order>().total(); // @ Order.total=exact Invoice.total=absent
    // @@ generic-turbofish
    Boxed::<Order>::wrap(Order(4)).special(); // @ Boxed.wrap=exact Boxed.special#Order=exact Boxed.special#Invoice=absent
    Boxed::wrap(Invoice).special(); // @ Boxed.wrap=exact Boxed.special#Invoice=exact Boxed.special#Order=absent
    Boxed::<Invoice>::get(&Boxed(Invoice)).total(); // @ Boxed.get=exact Invoice.total=exact Order.total=absent
    let b: Boxed<Order> = Boxed(Order(5));
    b.special(); // @ Boxed.special#Order=exact Boxed.special#Invoice=absent
    b.get().total(); // @ Boxed.get=exact Order.total=exact Invoice.total=absent
}
