import { h } from "./hit";

interface Greeter { greet(): void; }
interface Named { name(): string; }

class Base implements Greeter {
  constructor(public tag: string = "b") { h("Base"); } // @ cls-paramprop Base.tag=def
  m(): void { h("Base.m"); }
  n(): void { h("Base.n"); }
  greet(): void { h("Base.greet"); }
  static s(): void { h("Base.s"); }
  protected p(): void { h("Base.p"); }
  private q(): void { h("Base.q"); }
  #r(): void { h("Base.#r"); }
  get g(): number { h("Base.g"); return 1; }
  set g(v: number) { h("Base.g="); }
  useSelf(): void {
    this.m(); // @ cls-this Base.m=exact
    this.p(); // @ cls-protected Base.p=exact
    this.q(); // @ cls-private Base.q=exact
    this.#r(); // @ cls-hash-private Base.#r=exact
  }
  chain(): this { h("Base.chain"); return this; }
  static { Base.s(); } // @ cls-static-block Base.s=exact
}

class Derived extends Base {
  constructor() { super("d"); h("Derived"); } // @ cls-super-ctor Base=exact
  m(): void { h("Derived.m"); super.m(); } // @ cls-super-method Base.m=exact
  override n(): void { h("Derived.n"); }
  only(): void { h("Derived.only"); }
}

class Other extends Base {
  m(): void { h("Other.m"); }
  static s(): void { h("Other.s"); }
}

const d = new Derived(); // @ cls-new Derived=exact Base=absent
d.n(); // @ cls-override Derived.n=exact Base.n=absent
d.greet(); // @ cls-inherit Base.greet=exact Derived.greet=hierarchy
d.only(); // @ cls-own Derived.only=exact
const b: Base = new Derived(); // @ cls-new Derived=exact
b.m(); // @ ty-var-annotation Base.m=exact cls-virtual Base.m=exact Derived.m=hierarchy Other.m=absent
Derived.s(); // @ cls-static-inherit Base.s=exact Other.s=absent
Other.s(); // @ cls-static Other.s=exact Base.s=absent
d.chain().only(); // @ cls-this-type Derived.only=exact Base.chain=exact
const g1 = d.g; // @ cls-accessor Base.g=listed
d.g = 2; // @ cls-accessor Base.g=listed

// implements / interface dispatch
class Dog implements Greeter, Named {
  greet(): void { h("Dog.greet"); }
  name(): string { h("Dog.name"); return "dog"; }
}
function hello(x: Greeter): void {
  x.greet(); // @ cls-implements Greeter.greet=exact Dog.greet=hierarchy Base.greet=hierarchy
}
hello(new Dog());
hello(new Base());

// abstract classes
abstract class Shape {
  abstract area(): number;
  describe(): void { h("Shape.describe"); this.area(); } // @ cls-abstract Shape.area=exact Circle.area=hierarchy
}
class Circle extends Shape {
  area(): number { h("Circle.area"); return 3; }
}
class Square extends Shape {
  area(): number { h("Square.area"); return 4; }
}
const sh: Shape = new Circle();
sh.describe(); // @ cls-abstract Shape.describe=exact

// generic classes
class Box<T> {
  constructor(private item: T) {}
  get(): T { h("Box.get"); return this.item; }
  map<U>(f: (t: T) => U): Box<U> { h("Box.map"); return new Box(f(this.item)); }
}
const bx = new Box<Dog>(new Dog());
bx.get().greet(); // @ cls-generic Box.get=exact Dog.greet=exact Base.greet=absent
bx.map(x => x.name()).get().length; // @ cls-generic-map Box.map=exact Dog.name=exact

// class expressions, static blocks, arrow fields
const Ex = class { run(): void { h("Ex.run"); } };
new Ex().run(); // @ cls-class-expr Ex.run=exact
class Holder {
  helper: Base = new Base();
  useHelper(): void { this.helper.m(); } // @ cls-field Base.m=exact
  handler = () => { this.hit(); }; // @ cls-arrow-field Holder.hit=exact
  hit(): void { h("Holder.hit"); }
}
new Holder().useHelper();
new Holder().handler(); // @ cls-arrow-field Holder.handler=exact

// this parameter
function viaThis(this: Base): void { this.m(); } // @ cls-this-param Base.m=exact
viaThis.call(new Base());

// mixins
type Ctor<T = {}> = new (...args: any[]) => T;
function Timestamped<TBase extends Ctor>(B: TBase) {
  return class extends B { stamp(): void { h("Timestamped.stamp"); } };
}
class Stamped extends Timestamped(Base) {}
new Stamped().stamp(); // @ cls-mixin Timestamped.stamp=exact
new Stamped().m(); // @ cls-mixin Base.m=exact

// constructor-only parameter property is a field
class Pt { constructor(readonly x: number, private y: number) {} sum(): number { h("Pt.sum"); return this.x + this.y; } }
new Pt(1, 2).sum(); // @ cls-paramprop Pt.sum=exact

// getter-style static factory and new on generics
class Reg { static create(): Reg { h("Reg.create"); return new Reg(); } use(): void { h("Reg.use"); } } // @ cls-new Reg=exact
Reg.create().use(); // @ cls-static Reg.create=exact Reg.use=exact

// decorators (TC39 standard decorators, TS 5)
function logged<T extends Function>(target: T, ctx: ClassMethodDecoratorContext | ClassDecoratorContext) { h("logged"); return target; }
class Dec { @logged run(): void { h("Dec.run"); } } // @ cls-decorator logged=exact
new Dec().run(); // @ cls-decorator Dec.run=exact
