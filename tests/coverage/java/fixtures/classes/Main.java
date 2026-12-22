import hit.Hit;

public class Main {
  static class C1 { void m() { Hit.h("C1.m"); } }
  static class C2 { void m() { Hit.h("C2.m"); } }

  static class A {
    A() { Hit.h("A.A()"); }
    A(int x) { Hit.h("A.A(int)"); }
    A(String s) { Hit.h("A.A(String)"); }
    void m() { Hit.h("A.m"); }
    void inh() { Hit.h("A.inh"); }
    static void sm() { Hit.h("A.sm"); }
    void over(int x) { Hit.h("A.over(int)"); }
    void over(String s) { Hit.h("A.over(String)"); }
  }
  static class B extends A {
    B() { super(1); Hit.h("B.B()"); } // @ ctor-1 A.A(int)=exact A.A()=absent A.A(String)=absent
    B(int x) { this(); Hit.h("B.B(int)"); } // @ ctor-1 B.B()=exact
    @Override void m() { Hit.h("B.m"); }
    static void sm() { Hit.h("B.sm"); }
  }
  static class C extends B {}

  static void members() {
    B b = new B(); // @ ctor-2 A.A(int)=absent B.B()=exact B.B(int)=absent
    new B(3); // @ ctor-2 B.B(int)=exact B.B()=absent
    new A("s"); // @ ctor-2 A.A(String)=exact A.A(int)=absent A.A()=absent
    new A(); // @ ctor-2 A.A()=exact A.A(int)=absent
    new C(); // @ ctor-3 C=listed
    b.inh(); // @ inherit-1 A.inh=exact
    new C().inh(); // @ inherit-2 A.inh=exact
    b.m(); // @ override-1 B.m=exact A.m=hierarchy
    A a = b;
    a.m(); // @ override-2 A.m=exact B.m=hierarchy
    B.sm(); // @ hide-1 B.sm=exact A.sm=absent
    A.sm(); // @ hide-1 A.sm=exact B.sm=absent
    C.sm(); // @ hide-1 B.sm=exact A.sm=absent
    b.sm(); // @ static-1 B.sm=exact A.sm=absent
    a.sm(); // @ static-1 A.sm=exact B.sm=absent
    a.over(1); // @ over-1 A.over(int)=exact A.over(String)=absent
    a.over("s"); // @ over-1 A.over(String)=exact A.over(int)=absent
  }

  // 8.4.3.1 abstract methods
  abstract static class Shape {
    abstract double area();
    void desc() { area(); } // @ abstract-1 Shape.area=exact Sq.area=hierarchy
  }
  static class Sq extends Shape { double area() { Hit.h("Sq.area"); return 1; } }
  static void abstracts() {
    Shape s = new Sq();
    s.area(); // @ abstract-1 Shape.area=exact Sq.area=hierarchy
    s.desc();
  }

  // 8.4.5 method result types drive the next receiver
  static class Chain {
    Chain self() { Hit.h("Chain.self"); return this; }
    C1 c1() { return new C1(); }
    C1[] arr() { return new C1[] {new C1()}; }
  }
  static void chains() {
    new Chain().self().self().c1().m(); // @ result-1 C1.m=exact C2.m=absent Chain.self=exact
    new Chain().arr()[0].m(); // @ result-1 C1.m=exact C2.m=absent
  }

  // 8.4.4 generic methods, 15.12.2.6 inferred invocation type
  static <T> T id(T t) { return t; }
  static void generics() {
    id(new C1()).m(); // @ infer-1 C1.m=exact C2.m=absent
    Main.<C2>id(new C2()).m(); // @ gen-1 C2.m=exact C1.m=absent
  }
  // 8.1.2 type parameter with a bound inside a generic class
  static class Cell<T extends C1> {
    T t;
    void go() { t.m(); } // @ cell-1 C1.m=exact C2.m=absent
  }

  // 8.1.3 inner classes
  static class Outer {
    void om() { Hit.h("Outer.om"); }
    class In {
      In() { Hit.h("In.In"); }
      void t() { Outer.this.om(); } // @ qthis-1 Outer.om=exact
    }
  }
  static void inner() {
    Outer o = new Outer();
    Outer.In in = o.new In(); // @ inner-1 In.In=exact encl-1 In.In=exact
    in.t(); // @ inner-1 In.t=exact
  }

  // 8.1.5 default method inherited from a superinterface, 8.4.8.4 class method wins
  interface DI { default void dm() { Hit.h("DI.dm"); } }
  static class K implements DI {}
  static class CW { public void dm() { Hit.h("CW.dm"); } }
  static class CX extends CW implements DI {}
  static void defaults() {
    new K().dm(); // @ isuper-1 DI.dm=exact
    new CX().dm(); // @ equiv-1 CW.dm=exact DI.dm=absent
  }

  // 8.1.6 permitted subclasses
  sealed interface Sh permits Ci, Re { double ar(); } // @ sealed-2 Ci=listed Re=listed
  record Ci(double r) implements Sh { public double ar() { Hit.h("Ci.ar"); return r; } }
  record Re(double w) implements Sh { public double ar() { Hit.h("Re.ar"); return w; } }
  static void sealed() {
    Sh s = new Ci(1);
    s.ar(); // @ sealed-1 Sh.ar=exact Ci.ar=hierarchy Re.ar=hierarchy
  }

  // 8.3.1.1 static fields, 8.3.2 field initializers, 8.6 / 8.7 initializers
  static class Cfg {
    static C1 K1 = new C1();
    static C2 K2;
    static { K2 = sinit(); } // @ init-s Cfg.sinit=exact
    static C2 sinit() { Hit.h("Cfg.sinit"); return new C2(); }
    C1 f1 = ifn(); // @ init-f Cfg.ifn=exact
    C1 ifn() { Hit.h("Cfg.ifn"); return new C1(); }
    { iinit(); } // @ init-i Cfg.iinit=exact
    void iinit() { Hit.h("Cfg.iinit"); }
  }
  static void fields() {
    Cfg.K1.m(); // @ field-1 C1.m=exact C2.m=absent
    Cfg.K2.m(); // @ field-1 C2.m=exact C1.m=absent
    new Cfg().f1.m(); // @ field-1 C1.m=exact C2.m=absent
  }

  // 8.4.1 variable arity parameters
  static void va(C1... cs) { cs[0].m(); } // @ varargs-1 C1.m=exact C2.m=absent
  static void varargs() {
    va(new C1(), new C1()); // @ varargs-1 Main.va=exact
  }

  // 8.5 member classes
  static class Nest { static void ns() { Hit.h("Nest.ns"); } }
  static void nested() {
    Main.Nest.ns(); // @ member-1 Nest.ns=exact
  }

  // 8.9 enums
  enum Op {
    ADD("+") { int ap(int x, int y) { Hit.h("Op.ADD.ap"); return x + y; } }, // @ enum-4 Op.Op=exact
    MUL("*") { int ap(int x, int y) { Hit.h("Op.MUL.ap"); return x * y; } }; // @ enum-4 Op.Op=exact
    Op(String s) { Hit.h("Op.Op"); }
    abstract int ap(int x, int y);
    int twice(int x) { return ap(x, x); } // @ enum-2 Op.ap=exact
  }
  static void enums() {
    Op.ADD.ap(1, 2); // @ enum-1 Op.ap=exact
    Op.valueOf("MUL").ap(1, 2); // @ enum-3 Op.ap=exact
    Op.values()[0].ap(1, 2); // @ enum-3 Op.ap=exact
    Op.ADD.twice(2);
  }

  // 8.10 records
  record Pt(C1 c, int k) {
    Pt { Hit.h("Pt.Pt"); } // @ rec-3 Pt.Pt=def
    C1 first() { return c; }
    void go() { c.m(); } // @ rec-1 C1.m=exact C2.m=absent
  }
  record Q2(C1 c) { public C1 c() { Hit.h("Q2.c"); return c; } }
  static void records() {
    Pt p = new Pt(new C1(), 3); // @ rec-3 Pt.Pt=exact
    p.c().m(); // @ rec-2 C1.m=exact C2.m=absent
    p.first().m(); // @ rec-2 C1.m=exact C2.m=absent
    p.go();
    new Q2(new C1()).c().m(); // @ rec-4 Q2.c=exact C1.m=exact
  }

  public static void main(String[] args) {
    members();
    abstracts();
    chains();
    generics();
    Cell<C1> cl = new Cell<>();
    cl.t = new C1();
    cl.go();
    inner();
    defaults();
    sealed();
    fields();
    varargs();
    nested();
    enums();
    records();
  }
}
