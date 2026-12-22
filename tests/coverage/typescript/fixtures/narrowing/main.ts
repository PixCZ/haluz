import { h } from "./hit";

class A { m(): void { h("A.m"); } onlyA(): void { h("A.onlyA"); } }
class B { m(): void { h("B.m"); } onlyB(): void { h("B.onlyB"); } }
interface Circle { kind: "circle"; r(): void; }
interface Square { kind: "square"; s(): void; }
type Shape = Circle | Square;

function inst(x: A | B): void {
  if (x instanceof A) {
    x.m(); // @ nar-instanceof A.m=exact B.m=absent
  } else {
    x.m(); // @ nar-instanceof B.m=exact A.m=absent
  }
}
inst(new A());
inst(new B());

function typeofGuard(x: A | string): void {
  if (typeof x === "string") { x.length; } else { x.m(); } // @ nar-typeof A.m=exact
}
typeofGuard(new A());

function inOp(x: A | B): void {
  if ("onlyA" in x) {
    x.onlyA(); // @ nar-in A.onlyA=exact B.onlyB=absent
  } else {
    x.onlyB(); // @ nar-in B.onlyB=exact A.onlyA=absent
  }
}
inOp(new A());
inOp(new B());

function disc(s: Shape): void {
  if (s.kind === "circle") {
    s.r(); // @ nar-discriminated Circle.r=exact Square.s=absent
  } else {
    s.s(); // @ nar-discriminated Square.s=exact Circle.r=absent
  }
}
disc({ kind: "circle", r() { h("Circle.r"); } });
disc({ kind: "square", s() { h("Square.s"); } });
function discSwitch(s: Shape): void {
  switch (s.kind) {
    case "circle": s.r(); break; // @ nar-switch Circle.r=exact Square.s=absent
    case "square": s.s(); break; // @ nar-switch Square.s=exact Circle.r=absent
  }
}
discSwitch({ kind: "square", s() { h("Square.s"); } });

function isA(x: A | B): x is A { return x instanceof A; }
function viaPredicate(x: A | B): void {
  if (isA(x)) { x.onlyA(); } // @ nar-predicate A.onlyA=exact B.onlyB=absent
  else { x.onlyB(); } // @ nar-predicate B.onlyB=exact A.onlyA=absent
}
viaPredicate(new B());
function assertIsB(x: A | B): asserts x is B { if (!(x instanceof B)) throw new Error("no"); }
function viaAssert(x: A | B): void {
  assertIsB(x);
  x.onlyB(); // @ nar-assertion B.onlyB=exact A.onlyA=absent
}
viaAssert(new B());

function nullable(x: A | null | undefined): void {
  if (x) { x.m(); } // @ nar-truthiness A.m=exact
  if (x != null) { x.m(); } // @ nar-equality A.m=exact
  if (x !== undefined && x !== null) { x.onlyA(); } // @ nar-equality A.onlyA=exact
}
nullable(new A());
function earlyReturn(x: A | undefined): void {
  if (!x) return;
  x.m(); // @ nar-control-flow A.m=exact
}
earlyReturn(new A());
function assigned(): void {
  let x: A | B = new A();
  x.m(); // @ nar-assignment A.m=exact B.m=absent
  x = new B();
  x.m(); // @ nar-assignment B.m=exact A.m=absent
}
assigned();
function neverExhaust(s: Shape): void {
  if (s.kind === "circle") return s.r(); // @ nar-never Circle.r=exact
  if (s.kind === "square") return s.s(); // @ nar-never Square.s=exact
  const n: never = s;
}
neverExhaust({ kind: "circle", r() { h("Circle.r"); } });
function loop(xs: (A | B)[]): void {
  for (const x of xs) {
    if (x instanceof B) x.onlyB(); // @ nar-control-flow B.onlyB=exact A.onlyA=absent
  }
}
loop([new B()]);
class Guarded {
  isA(): this is { onlyA(): void } { return true; }
  run(): void { h("Guarded.run"); }
}
function thisGuard(g: Guarded): void {
  if (g.isA()) { g.run(); } // @ nar-this-guard Guarded.run=exact
}
thisGuard(new Guarded());
