use crate::hit::hit;
pub mod circle;
pub fn area() { hit("shapes.area") }
pub fn via_super() {
    // @@ path-qualifier-self
    self::area(); // @ shapes.area=exact circle.area=absent
}
