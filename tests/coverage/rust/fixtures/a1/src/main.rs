#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;
use std::cmp::Ordering;
use std::ops::{Add, AddAssign, Deref, Index, IndexMut, Neg, Not};

#[derive(Clone, Copy)]
struct Money(i64);
struct Other(i64);
struct Flag(bool);
struct Ledger(Vec<Money>);
struct Slot(Money);

impl Add for Money {
    type Output = Money;
    fn add(self, o: Money) -> Money { hit("Money.add#Money"); Money(self.0 + o.0) }
}
impl Add<i64> for Money {
    type Output = Money;
    fn add(self, o: i64) -> Money { hit("Money.add#i64"); Money(self.0 + o) }
}
impl Add for Other {
    type Output = Other;
    fn add(self, o: Other) -> Other { hit("Other.add"); Other(self.0 + o.0) }
}
impl AddAssign for Money {
    fn add_assign(&mut self, o: Money) { hit("Money.add_assign"); self.0 += o.0 }
}
impl Neg for Money {
    type Output = Money;
    fn neg(self) -> Money { hit("Money.neg"); Money(-self.0) }
}
impl Not for Flag {
    type Output = Flag;
    fn not(self) -> Flag { hit("Flag.not"); Flag(!self.0) }
}
impl PartialEq for Money {
    fn eq(&self, o: &Money) -> bool { hit("Money.eq"); self.0 == o.0 }
}
impl PartialOrd for Money {
    fn partial_cmp(&self, o: &Money) -> Option<Ordering> { hit("Money.partial_cmp"); self.0.partial_cmp(&o.0) }
}
impl Index<usize> for Ledger {
    type Output = Money;
    fn index(&self, i: usize) -> &Money { hit("Ledger.index"); &self.0[i] }
}
impl IndexMut<usize> for Ledger {
    fn index_mut(&mut self, i: usize) -> &mut Money { hit("Ledger.index_mut"); &mut self.0[i] }
}
impl Deref for Slot {
    type Target = Money;
    fn deref(&self) -> &Money { hit("Slot.deref"); &self.0 }
}

fn main() {
    let a = Money(1);
    let b = Money(2);
    // @@ op-arith
    let _s = a + b; // @ Money.add#Money=exact Money.add#i64=absent Other.add=absent
    let _s = a + 5; // @ Money.add#i64=exact Money.add#Money=absent
    let _s = Other(1) + Other(2); // @ Other.add=exact Money.add#Money=absent
    let _s = 1 + 2; // @ Money.add#Money=absent Money.add#i64=absent
    let mut c = a;
    // @@ op-compound-assign
    c += b; // @ Money.add_assign=exact Money.add#Money=absent
    // @@ op-unary
    let _s = -a; // @ Money.neg=exact
    let _s = !Flag(true); // @ Flag.not=exact
    // @@ op-eq
    let _s = a == b; // @ Money.eq=exact
    let _s = a != b; // @ Money.eq=listed
    // @@ op-ord
    let _s = a < b; // @ Money.partial_cmp=listed
    // @@ mc-concrete-receiver
    let _s = a.partial_cmp(&b); // @ Money.partial_cmp=exact
    let mut l = Ledger(vec![a, b]);
    // @@ op-index
    let _s = l[0]; // @ Ledger.index=exact Ledger.index_mut=absent
    // @@ op-index-mut
    l[1] = a; // @ Ledger.index_mut=exact Ledger.index=absent
    l[0] += b; // @ Ledger.index_mut=exact Money.add_assign=exact Ledger.index=absent
    // @@ op-index
    let r = &l[1]; // @ Ledger.index=exact Ledger.index_mut=absent
    // @@ op-index-mut
    let m = &mut l[0]; // @ Ledger.index_mut=exact Ledger.index=absent
    let v = vec![1, 2];
    // @@ op-index
    let _s = v[0]; // @ Ledger.index=absent
    let s = Slot(a);
    // @@ op-deref
    let _s = *s; // @ Slot.deref=exact
    let _s = *s + b; // @ Slot.deref=exact Money.add#Money=exact
}
