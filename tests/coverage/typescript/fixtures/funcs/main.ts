import { h } from "./hit";

class A { a(): void { h("A.a"); } m(): void { h("A.m"); } }
class B { b(): void { h("B.b"); } m(): void { h("B.m"); } }

// declarations, hoisting, expressions, arrows
hoisted(); // @ fn-hoisting hoisted=exact
function hoisted(): void { h("hoisted"); }
const expr = function (): void { h("expr"); };
expr(); // @ fn-expression expr=exact
const named = function inner(): void { h("inner"); };
named(); // @ fn-name-inference named=listed
const arrow = (): void => { h("arrow"); };
arrow(); // @ fn-arrow arrow=exact
const concise = (n: number) => { h("concise"); return n; };
concise(1); // @ fn-arrow concise=exact
(function (): void { hoisted(); })(); // @ fn-iife hoisted=exact
(() => { hoisted(); })(); // @ fn-iife hoisted=exact
let reassigned = (): void => { h("reassigned.1"); };
reassigned(); // @ fn-reassigned reassigned=exact
export const exported = (): void => { h("exported"); };
exported(); // @ fn-arrow exported=exact

// shadowing and scope
function shadow(): void { h("shadow"); }
function useParam(shadow: A): void {
  shadow.a(); // @ fn-param-annotation A.a=exact fn-shadow-param A.a=exact shadow=absent
}
useParam(new A());
function localFn(): void {
  function shadow(): void { h("localFn.shadow"); }
  shadow(); // @ fn-shadow-local shadow=exact
}
localFn();
function blockScope(): void {
  const x = new A();
  {
    const x = new B();
    x.b(); // @ fn-block-scope B.b=exact A.a=absent
  }
  x.a(); // @ fn-block-scope A.a=exact B.b=absent
}
blockScope();
function varScope(): void {
  if (true) { var v = new A(); }
  v.a(); // @ fn-var-scope A.a=exact
  try { var w = new B(); } finally { }
  w.b(); // @ fn-var-scope B.b=exact
}
varScope();
function closure(): () => void {
  const inner = new A();
  return () => { inner.a(); }; // @ fn-closure A.a=exact
}
closure()(); // @ fn-closure-call closure=exact

// overloads
function over(x: string): A;
function over(x: number): B;
function over(x: string | number): A | B { h("over"); return typeof x === "string" ? new A() : new B(); }
over("s").a(); // @ fn-overload over=exact A.a=exact
over(1).b(); // @ fn-overload over=exact B.b=exact
class Ov {
  put(x: string): void;
  put(x: number, y: number): void;
  put(x: string | number, y?: number): void { h("Ov.put"); }
}
new Ov().put("s"); // @ fn-method-overload Ov.put=exact
new Ov().put(1, 2); // @ fn-method-overload Ov.put=exact

// parameters: optional, default, rest, destructuring
function opt(a: number, b?: number): void { h("opt"); }
opt(1); // @ fn-optional-param opt=exact
opt(1, 2); // @ fn-optional-param opt=exact
function rest(...xs: number[]): void { h("rest"); }
rest(); // @ fn-rest rest=exact
rest(1, 2, 3); // @ fn-rest rest=exact
rest(...[1, 2]); // @ fn-spread rest=exact
function destr({ a, b }: { a: A; b: B }): void { a.a(); b.b(); } // @ fn-destructure-param A.a=exact B.b=exact
destr({ a: new A(), b: new B() });
function tupleParam([x, y]: [A, B]): void { x.a(); y.b(); } // @ fn-destructure-param A.a=exact B.b=exact
tupleParam([new A(), new B()]);
function defaulted(x: A = new A()): void { x.a(); } // @ fn-default-param A.a=exact
defaulted();
const { oa, ob: renamed } = { oa: new A(), ob: new B() };
oa.a(); // @ fn-destructure-local A.a=exact B.b=absent
renamed.b(); // @ fn-destructure-rename B.b=exact A.a=absent
const [ar0, ...arRest] = [new A(), new A()];
ar0.a(); // @ fn-destructure-local A.a=exact
arRest[0].a(); // @ fn-destructure-local A.a=exact

// callbacks and higher-order functions
const list: A[] = [new A()];
list.forEach(x => x.a()); // @ fn-callback-param A.a=exact
list.map((x: A) => { x.a(); return 1; }); // @ fn-callback-param A.a=exact
function twice(f: () => void): void { f(); f(); }
twice(hoisted); // @ fn-callback-ref hoisted=listed
twice(() => hoisted()); // @ fn-callback-ref hoisted=exact
function compose<T, U>(x: T, f: (t: T) => U): U { return f(x); }
compose(new A(), x => x.a()); // @ fn-callback-infer A.a=exact
compose(new B(), (x) => x.m()); // @ fn-callback-infer B.m=exact A.m=absent

// generators, async
function* gen(): Generator<A> { yield new A(); }
for (const g of gen()) { g.a(); } // @ fn-generator A.a=exact
gen().next().value.a(); // @ fn-generator gen=exact
async function load(): Promise<A> { h("load"); return new A(); }
async function useLoad(): Promise<void> {
  (await load()).a(); // @ fn-async load=exact A.a=exact
  load().then(x => x.a()); // @ fn-async-then load=exact A.a=exact
}
useLoad();

const aa = async (): Promise<A> => new A();
async function useAa(): Promise<void> {
  (await aa()).a(); // @ fn-async-arrow aa=exact A.a=exact
}
useAa();
async function* ag(): AsyncGenerator<A> { h("ag"); yield new A(); }
async function useAg(): Promise<void> {
  for await (const x of ag()) { x.a(); } // @ fn-async-generator ag=exact A.a=exact
}
useAg();

// object literals, computed names, optional calls, tagged templates
const obj = {
  om(): void { h("obj.om"); },
  oarrow: (): void => { h("obj.oarrow"); },
  child: { deep(): void { h("obj.child.deep"); } },
};
obj.om(); // @ fn-object-method obj.om=exact
obj.oarrow(); // @ fn-object-method obj.oarrow=exact
obj.child.deep(); // @ fn-object-nested obj.child.deep=exact
const key = "om";
obj[key](); // @ fn-computed-key obj.om=probable
const maybeFn: (() => void) | undefined = hoisted;
maybeFn?.(); // @ fn-optional-call maybeFn=listed
function tag(s: TemplateStringsArray, ...v: number[]): string { h("tag"); return s[0]; }
tag`x${1}y`; // @ fn-tagged-template tag=exact
function inst<T>(x: T): T { return x; }
const instStr = inst<string>; // @ fn-instantiation-expression inst=listed
instStr("s");
function fluent() { return { go() { h("fluent.go"); return this; } }; }
fluent().go().go(); // @ fn-return-object fluent=exact

// this parameter and call/apply
function withThis(this: A, n: number): void { this.a(); } // @ fn-this-param A.a=exact
withThis.call(new A(), 1);
const bound = withThis.bind(new A());
bound(1); // @ fn-bind withThis=probable

// new.target, arguments object do not bind names; function as constructor value
class Factory { make(): A { h("Factory.make"); return new A(); } }
const make = new Factory().make; // @ fn-method-reference Factory.make=listed
const fac = new Factory();
fac.make().a(); // @ fn-return-class Factory.make=exact A.a=exact

// try/catch, for-of bindings
try { throw new A(); } catch (e) { (e as A).a(); } // @ fn-catch-binding A.a=exact
for (const item of [new B()]) { item.b(); } // @ fn-for-of-binding B.b=exact
for (const k in { x: 1 }) { k.length; }
const m2 = new Map<string, A>([["k", new A()]]);
for (const [mk, mv] of m2) { mv.a(); } // @ fn-for-of-binding A.a=exact
m2.get("k")!.a(); // @ fn-generic-lib A.a=exact
