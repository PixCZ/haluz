#![allow(dead_code, unused)]
#[path = "../../hit.rs"]
mod hit;
use hit::hit;

trait Shape {
    fn area(&self) -> f64; // #def Shape.area impls=Circle.area,Square.area
    fn describe(&self) {
        hit("Shape.describe");
        // @@ trait-default-self-call
        self.area(); // @ Shape.area=hierarchy Circle.area=probable Square.area=probable
    }
}
trait Named: Shape {
    fn name(&self) -> String { hit("Named.name"); String::new() } // #def Named.name impls=Named.name
}
struct Circle;
struct Square;
impl Circle {
    fn new() -> Circle { hit("Circle.new"); Circle }
}
impl Shape for Circle {
    fn area(&self) -> f64 { hit("Circle.area"); 1.0 }
}
impl Shape for Square {
    fn area(&self) -> f64 { hit("Square.area"); 2.0 }
    fn describe(&self) { hit("Square.describe") }
}
impl Named for Circle {}

fn gen<T: Shape>(x: &T) {
    // @@ bound-generic-param
    x.area(); // @ Shape.area=hierarchy Circle.area=probable Square.area=probable
}
fn gen_where<T>(x: &T) where T: Shape {
    // @@ bound-where-clause
    x.area(); // @ Shape.area=hierarchy Circle.area=probable Square.area=probable
}
fn dyn_ref(x: &dyn Shape) {
    // @@ type-trait-object
    x.area(); // @ Shape.area=hierarchy Circle.area=probable Square.area=probable
}
fn dyn_box(x: Box<dyn Shape>) {
    // @@ type-trait-object-box
    x.area(); // @ Shape.area=hierarchy Circle.area=probable Square.area=probable
}
fn impl_arg(x: impl Shape) {
    // @@ type-impl-trait-arg
    x.area(); // @ Shape.area=hierarchy Circle.area=probable Square.area=probable
}
fn make() -> impl Shape { Circle }
fn supertrait<T: Named>(x: &T) {
    // @@ trait-supertrait
    x.area(); // @ Shape.area=hierarchy Circle.area=probable Square.area=probable
    x.name(); // @ Named.name=hierarchy
}
type Round = Circle;
enum Kind { Plain, Fancy(Circle) }
impl Kind {
    fn new() -> Kind { hit("Kind.new"); Kind::Plain }
    fn label(&self) { hit("Kind.label") }
}
extern "C" {
    fn abs(x: i32) -> i32; // #def abs impls=
}

fn main() {
    gen(&Circle);
    gen(&Square);
    gen_where(&Circle);
    gen_where(&Square);
    dyn_ref(&Circle);
    dyn_ref(&Square);
    dyn_box(Box::new(Circle));
    dyn_box(Box::new(Square));
    impl_arg(Circle);
    impl_arg(Square);
    supertrait(&Circle);
    // @@ trait-default-method
    Circle.describe(); // @ Shape.describe=exact Square.describe=absent
    Square.describe(); // @ Square.describe=exact Shape.describe=absent
    // @@ trait-impl-method-static
    Circle.area(); // @ Circle.area=exact Square.area=absent
    // @@ type-impl-trait-return
    make().area(); // @ Shape.area=hierarchy Circle.area=probable Square.area=probable
    // @@ type-alias
    Round::new(); // @ Circle.new=exact
    // @@ enum-impl
    Kind::new().label(); // @ Kind.new=exact Kind.label=exact
    // @@ ext-extern-block
    unsafe { abs(-1) }; // @ abs=exact
    // @@ coerce-unsize-box-dyn
    let b: Box<dyn Shape> = Box::new(Square);
    b.area(); // @ Shape.area=hierarchy Square.area=probable Circle.area=probable
    // @@ coerce-ref-to-dyn
    let r: &dyn Shape = &Circle;
    r.area(); // @ Shape.area=hierarchy Circle.area=probable Square.area=probable
}
