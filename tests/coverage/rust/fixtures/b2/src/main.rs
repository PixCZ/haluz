#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;

struct Cents(i64);
struct Euros(i64);
struct Money(i64);
impl From<Cents> for Money {
    fn from(c: Cents) -> Money { hit("Money.from#Cents"); Money(c.0) }
}
impl From<Euros> for Money {
    fn from(e: Euros) -> Money { hit("Money.from#Euros"); Money(e.0 * 100) }
}
impl From<Money> for Cents {
    fn from(m: Money) -> Cents { hit("Cents.from#Money"); Cents(m.0) }
}

fn pay(_: Money) {}
fn generic<T>(t: T) -> Money
where
    Money: From<T>,
{
    // @@ trait-generic-multi-impl
    Money::from(t) // @ Money.from#Cents=probable Money.from#Euros=probable
}

fn main() {
    Money::from(Cents(5)); // @ Money.from#Cents=exact Money.from#Euros=absent Cents.from#Money=absent
    Money::from(Euros(2)); // @ Money.from#Euros=exact Money.from#Cents=absent
    let c = Cents(1);
    Money::from(c); // @ Money.from#Cents=exact Money.from#Euros=absent
    // @@ trait-from-into
    let m: Money = Cents(3).into(); // @ Money.from#Cents=listed Money.from#Euros=absent Cents.from#Money=absent
    pay(Euros(4).into()); // @ Money.from#Euros=listed Money.from#Cents=absent
    let back: Cents = Money(1).into(); // @ Cents.from#Money=listed Money.from#Cents=absent Money.from#Euros=absent
    // @@ qpath-trait-generic
    let n: Money = From::from(Euros(1)); // @ Money.from#Euros=exact Money.from#Cents=absent
    let k = <Money as From<Cents>>::from(Cents(9)); // @ Money.from#Cents=exact Money.from#Euros=absent
    generic(Cents(6));
    generic(Euros(7));
}
