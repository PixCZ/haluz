import { h, ghost } from "./hit";

class A { a(): void { h("A.a"); } m(): void { h("A.m"); } }
class B { b(): void { h("B.b"); } m(): void { h("B.m"); } }
class C extends A { c(): void { h("C.c"); } }

// interfaces: extension, merging, aliases
interface IA { ia(): void; }
interface IB extends IA { ib(): void; }
interface IB { extra(): void; }
class Impl implements IB {
  ia(): void { h("Impl.ia"); }
  ib(): void { h("Impl.ib"); }
  extra(): void { h("Impl.extra"); }
}
function viaIface(x: IB): void {
  x.ib(); // @ ty-iface-own IB.ib=exact Impl.ib=hierarchy
  x.ia(); // @ ty-iface-extends IA.ia=exact Impl.ia=hierarchy
  x.extra(); // @ ty-iface-merge IB.extra=exact Impl.extra=hierarchy
}
viaIface(new Impl());

// type aliases to object types, classes, and aliases of aliases
type Fn1 = { f(): void };
type Alias1 = A;
type Alias2 = Alias1;
const fn1: Fn1 = { f() { h("Fn1.f"); } };
fn1.f(); // @ ty-alias-object Fn1.f=exact
const al: Alias2 = new A();
al.a(); // @ ty-alias-class A.a=exact B.b=absent

// intersection and union
type AB = A & B;
function inter(v: AB): void {
  v.a(); // @ ty-intersection A.a=exact B.b=absent
  v.b(); // @ ty-intersection B.b=exact A.a=absent
}
inter(ghost<AB>());
function uni(v: A | B): void {
  v.m(); // @ ty-union A.m=probable B.m=probable
}
uni(new A());
uni(new B());

// type parameters: constraints, inference, defaults
function viaBound<T extends A>(t: T): void {
  t.a(); // @ ty-tparam-bound A.a=exact B.b=absent
}
viaBound(new C());
function id<T>(x: T): T { return x; }
id(new A()).a(); // @ ty-generic-infer A.a=exact
id<B>(new B()).b(); // @ ty-generic-explicit B.b=exact A.a=absent
function first<T>(xs: T[]): T { return xs[0]; }
first([new C()]).c(); // @ ty-generic-array C.c=exact
function pick<K extends keyof A>(o: A, k: K): A[K] { return o[k]; }
interface Wrapper<T = A> { value: T; }
const wd: Wrapper = { value: new A() };
wd.value.a(); // @ ty-generic-default A.a=exact
function lengthy<T extends { a(): void }>(t: T) {
  t.a(); // @ ty-constraint-literal A.a=probable
}
lengthy(new A());

// index signatures, tuples, arrays
const rec: Record<string, A> = { k: new A() };
rec["k"].a(); // @ ty-index-signature A.a=exact
const dict: { [key: string]: B } = { k: new B() };
dict.k.b(); // @ ty-index-signature B.b=exact
const tup: [A, B] = [new A(), new B()];
tup[0].a(); // @ ty-tuple A.a=exact B.b=absent
tup[1].b(); // @ ty-tuple B.b=exact
const arr: A[] = [new A()];
arr[0].a(); // @ ty-array A.a=exact
const [t0, t1] = tup;
t1.b(); // @ ty-tuple-destructure B.b=exact A.a=absent

function create<T>(c: new () => T): T { return new c(); }
create(A).a(); // @ ty-class-type-generic A.a=exact

// call and construct signatures
interface Maker { (x: number): A; }
interface Builder { new (): B; }
const mk: Maker = ghost();
const Bld: Builder = ghost();
mk(1).a(); // @ ty-call-signature A.a=exact
new Bld().b(); // @ ty-construct-signature B.b=exact
type FnType = (n: number) => B;
const ft: FnType = ghost();
ft(1).b(); // @ ty-function-type B.b=exact

// typeof, keyof, indexed access
const inst = new A();
type Inst = typeof inst;
const ti: Inst = ghost();
ti.a(); // @ ty-typeof A.a=exact
interface Holder { inner: A; list: B[]; }
type Inner = Holder["inner"];
type ListItem = Holder["list"][number];
const hi: Inner = ghost();
const li: ListItem = ghost();
hi.a(); // @ ty-indexed-access A.a=exact
li.b(); // @ ty-indexed-access B.b=exact
const hv: Holder = ghost();
hv.inner.a(); // @ ty-property-chain A.a=exact
hv.list[0].b(); // @ ty-property-chain B.b=exact

// mapped, conditional, template-literal types are type-level computation
type Wrap<T> = { [K in keyof T]: T[K] };
const wr: Wrap<A> = ghost();
wr.a(); // @ ty-mapped A.a=probable
type Elem<T> = T extends (infer U)[] ? U : T;
const el: Elem<A[]> = ghost();
el.a(); // @ ty-conditional A.a=probable
type Opt = Partial<A>;
const po: Opt = ghost();
po.a?.(); // @ ty-utility-partial A.a=exact

// assertions, non-null, optional chaining, satisfies
const unk: unknown = ghost();
(unk as A).a(); // @ ty-assertion A.a=exact
(<B>unk).b(); // @ ty-assertion B.b=exact
const maybe: A | undefined = ghost();
maybe!.a(); // @ ty-non-null A.a=exact
maybe?.a(); // @ ty-optional-chain A.a=exact
const sat = { s() { h("sat.s"); } } satisfies { s(): void };
sat.s(); // @ ty-satisfies sat.s=exact

// literal and enum-like object types, function types as members
interface Ops { run(n: number): A; stop: () => B; }
const ops: Ops = ghost();
ops.run(1).a(); // @ ty-method-signature Ops.run=exact A.a=exact
ops.stop().b(); // @ ty-property-function Ops.stop=exact B.b=exact

// type compatibility: structurally compatible, unrelated nominal types
interface HasM { m(): void; }
function structural(x: HasM): void {
  x.m(); // @ ty-structural HasM.m=exact A.m=hierarchy B.m=hierarchy
}
structural(new A());
structural(new B());

// this types and polymorphic fluent return in interfaces
interface Fluent { next(): this; end(): void; }
const fl: Fluent = ghost();
fl.next().end(); // @ ty-this-type Fluent.next=exact Fluent.end=exact
