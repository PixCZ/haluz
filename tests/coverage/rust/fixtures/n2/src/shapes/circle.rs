use crate::hit::hit;
pub fn area() { hit("circle.area") }
pub struct Circle;
impl Circle {
    pub fn radius(&self) { hit("Circle.radius") }
}
pub fn up() {
    // @@ path-qualifier-super
    super::area(); // @ shapes.area=exact circle.area=absent
    // @@ path-qualifier-crate
    crate::shapes::area(); // @ shapes.area=exact circle.area=absent
}
