import hit.Hit;

public class Main {
  static class C1 { void m() { Hit.h("C1.m"); } C1() {} C1(int x) {} }
  static class C2 { void m() { Hit.h("C2.m"); } int length() { Hit.h("C2.length"); return 0; } }
  static class A {
    A() { Hit.h("A.A()"); }
    void m() { Hit.h("A.m"); }
    void n() { Hit.h("A.n"); }
  }
  static class B extends A {
    void m() { Hit.h("B.m"); super.m(); } // @ super-1 A.m=exact B.m=absent
    void bonly() { Hit.h("B.bonly"); }
  }
  static void n() { Hit.h("Main.n"); }
  interface Cons<T> { void acc(T t); }
  interface Fn<T, R> { R ap(T t); }

  // 15.8.1 / 15.8.2 / 15.8.5 / 15.16
  static void primaries() {
    "abc".length(); // @ lit-1 C2.length=absent
    String cname = C1.class.getName(); // @ clit-1 C1=listed
    Object o = new B();
    ((B) o).bonly(); // @ cast-1 B.bonly=exact A.m=absent
    ((A) o).m(); // @ cast-1 A.m=exact B.m=hierarchy
    A a = new B();
    (a).m(); // @ paren-1 A.m=exact B.m=hierarchy
    new B().m(); // @ new-1 B.m=exact A.m=hierarchy
  }
  C1 c = new C1();
  void inst() { Hit.h("Main.inst"); }
  void thisCalls() {
    this.inst(); // @ this-1 Main.inst=exact
    this.c.m(); // @ this-1 C1.m=exact C2.m=absent
  }

  // 15.9.3 choosing the constructor, 15.9.5 anonymous classes
  static class P2 {
    P2(int x) { Hit.h("P2.P2(int)"); }
    P2(String s) { Hit.h("P2.P2(String)"); }
    P2(int... xs) { Hit.h("P2.P2(int...)"); }
  }
  static void creation() {
    new P2(1); // @ ctor-4 P2.P2(int)=exact P2.P2(String)=absent P2.P2(int...)=absent
    new P2("s"); // @ ctor-4 P2.P2(String)=exact P2.P2(int)=absent
    new P2(1, 2); // @ ctor-4 P2.P2(int...)=exact P2.P2(int)=absent
    new A() { void x() { n(); } }.x(); // @ anon-1 A.n=exact Main.n=absent
    new P2(7) { }; // @ anonctor-1 P2.P2(int)=exact P2.P2(String)=absent
    new A() { void m() { Hit.h("anon.m"); } }.m(); // @ anon-2 A.m=hierarchy
  }

  // 15.10 arrays
  static C1[] mk() { return new C1[] {new C1()}; }
  static void arrays() {
    new C1[] {new C1()}[0].m(); // @ arr-2 C1.m=exact C2.m=absent
    mk()[0].m(); // @ arr-3 C1.m=exact C2.m=absent
    (mk())[0].m(); // @ arr-3 C1.m=exact C2.m=absent
  }

  // 15.11 field access
  static class FA { C1 f = new C1(); }
  static class FB extends FA {
    C2 f = new C2();
    void s() { super.f.m(); } // @ field-2 C1.m=exact C2.m=absent
  }
  static FB getFb() { return new FB(); }
  static void fields() {
    FB fb = new FB();
    fb.f.m(); // @ pfield-1 C2.m=exact C1.m=absent
    ((FA) fb).f.m(); // @ pfield-1 C1.m=exact C2.m=absent
    getFb().f.m(); // @ pfield-1 C2.m=exact C1.m=absent
    fb.s();
  }

  // 15.12.1 type to search
  static class Sta { static void sm() { Hit.h("Sta.sm"); } }
  static void search() {
    Sta.sm(); // @ search-1 Sta.sm=exact
    new Sta().sm(); // @ search-1 Sta.sm=exact
  }

  // 15.12.2 overload resolution
  static void ar(int a) { Hit.h("Main.ar(int)"); }
  static void ar(int a, int b) { Hit.h("Main.ar(int,int)"); }
  static void st(long a) { Hit.h("Main.st(long)"); }
  static void st(Integer a) { Hit.h("Main.st(Integer)"); }
  static void lo(Object a) { Hit.h("Main.lo(Object)"); }
  static void lo(Integer a) { Hit.h("Main.lo(Integer)"); }
  static void vr(int... a) { Hit.h("Main.vr(int...)"); }
  static void vr(Object a) { Hit.h("Main.vr(Object)"); }
  static void ms(A a) { Hit.h("Main.ms(A)"); }
  static void ms(B b) { Hit.h("Main.ms(B)"); }
  static void overloads() {
    ar(1); // @ arity-1 Main.ar(int)=exact Main.ar(int,int)=absent
    ar(1, 2); // @ arity-1 Main.ar(int,int)=exact Main.ar(int)=absent
    st(1); // @ strict-1 Main.st(long)=exact Main.st(Integer)=absent
    lo(1); // @ loose-1 Main.lo(Integer)=exact Main.lo(Object)=absent
    vr(1, 2, 3); // @ varar-1 Main.vr(int...)=exact Main.vr(Object)=absent
    vr(1); // @ varar-1 Main.vr(Object)=exact Main.vr(int...)=absent
    ms(new B()); // @ specific-1 Main.ms(B)=exact Main.ms(A)=absent
    A a = new B();
    ms(a); // @ specific-1 Main.ms(A)=exact Main.ms(B)=absent
    ms(null); // @ specific-1 Main.ms(B)=exact Main.ms(A)=absent
  }

  // 15.12.4.4 run-time dispatch reaches every implementation
  interface Q { void q(); }
  static class Q1 implements Q { public void q() { Hit.h("Q1.q"); } }
  static class Q2 implements Q { public void q() { Hit.h("Q2.q"); } }
  static class Q3 { public void q() { Hit.h("Q3.q"); } }
  static void dispatch() {
    for (Q q : new Q[] {new Q1(), new Q2()}) q.q(); // @ dispatch-1 Q.q=exact Q1.q=hierarchy Q2.q=hierarchy Q3.q=absent
  }

  // 15.13 method references
  static void sref() { Hit.h("Main.sref"); }
  void iref() { Hit.h("Main.iref"); }
  void mrefs() {
    Runnable r1 = new C1()::m; // @ mref-1 C1.m=exact C2.m=absent
    Cons<C2> r2 = C2::m; // @ mref-1 C2.m=exact C1.m=absent
    Runnable r3 = Main::sref; // @ mref-1 Main.sref=exact
    Runnable r4 = this::iref; // @ mref-2 Main.iref=exact
    java.util.function.Supplier<C1> r5 = C1::new; // @ mref-3 C1.C1=exact
    r1.run();
    r3.run();
  }

  // 15.20.2 instanceof patterns
  record Pt(C1 c, int k) {}
  static void patterns(Object o) {
    if (o instanceof C1 c1) c1.m(); // @ inst-1 C1.m=exact C2.m=absent
    if (o instanceof Pt(C1 c, int k)) c.m(); // @ inst-2 C1.m=exact C2.m=absent
    if (o instanceof Pt(var c, var k)) c.m(); // @ inst-2 C1.m=exact C2.m=absent
  }

  // 15.25 conditional, 15.26 assignment
  static void cond(boolean flag) {
    (flag ? new B() : new A()).m(); // @ cond-1 A.m=exact B.m=hierarchy
    (flag ? new C1() : new C1()).m(); // @ cond-1 C1.m=exact C2.m=absent
    A x;
    x = new B();
    x.m(); // @ assign-1 A.m=exact B.m=hierarchy
    C1 y;
    (y = new C1()).m(); // @ assign-1 C1.m=exact C2.m=absent
  }

  // 15.27 lambdas
  static <T> void each(T t, Cons<T> k) { k.acc(t); }
  static void run(Cons<C1> k) { k.acc(new C1()); }
  void lambdas() {
    Cons<C1> l1 = c -> c.m(); // @ lam-1 C1.m=exact C2.m=absent
    Cons<C2> l2 = (C2 c) -> c.m(); // @ lam-1 C2.m=exact C1.m=absent
    Cons<A> l3 = (var z) -> z.m(); // @ lam-1 A.m=exact C1.m=absent
    l1.acc(new C1());
    l2.acc(new C2());
    l3.acc(new A());
    Runnable l4 = () -> { this.inst(); this.c.m(); }; // @ lam-2 Main.inst=exact C1.m=exact
    l4.run();
    run(c -> c.m()); // @ lam-3 C1.m=exact C2.m=absent
    each(new C2(), c -> c.m()); // @ lam-3 C2.m=exact C1.m=absent
    Fn<C1, C2> f = c -> new C2();
    f.ap(new C1()).m(); // @ lam-4 C2.m=exact C1.m=absent
  }

  // 15.28 switch expressions
  static void switches(Object o, int k) {
    var r = switch (k) { case 1 -> new C1(); default -> new C1(); };
    r.m(); // @ swx-1 C1.m=exact C2.m=absent
    switch (o) { case C1 c -> c.m(); default -> { } } // @ swx-2 C1.m=exact C2.m=absent
  }

  public static void main(String[] args) {
    primaries();
    Main mm = new Main();
    mm.thisCalls();
    creation();
    arrays();
    fields();
    search();
    overloads();
    dispatch();
    mm.mrefs();
    patterns(new C1());
    patterns(new Pt(new C1(), 1));
    cond(true);
    cond(false);
    mm.lambdas();
    switches(new C1(), 1);
  }
}
