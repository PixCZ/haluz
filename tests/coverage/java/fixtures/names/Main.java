import hit.Hit;

public class Main {
  static class C1 { void m() { Hit.h("C1.m"); } }
  static class C2 { void m() { Hit.h("C2.m"); } }
  static class Other { static void m() { Hit.h("Other.m"); } }
  static class Thread { void start() { Hit.h("Thread.start"); } }

  static C2 x = new C2();
  C2 fld = new C2();
  C1 ctx = new C1();
  C2 ctx() { return new C2(); }

  // 6.3 the scope of a local starts at its declaration
  static void scope() {
    x.m(); // @ scope-1 C2.m=exact C1.m=absent
    C1 x = new C1();
    x.m(); // @ scope-1 C1.m=exact C2.m=absent
    { C1 y = new C1(); y.m(); } // @ scope-2 C1.m=exact
    { C2 y = new C2(); y.m(); } // @ scope-2 C2.m=exact
  }
  // 6.4.1 a parameter shadows a field
  void shadow(C1 fld) {
    fld.m(); // @ shadow-1 C1.m=exact C2.m=absent
    this.fld.m(); // @ shadow-1 C2.m=exact C1.m=absent
  }
  // 6.2 a field and a method may share a name
  void spaces() {
    ctx.m(); // @ space-1 C1.m=exact C2.m=absent
    ctx().m(); // @ space-1 C2.m=exact C1.m=absent
  }
  // 6.4.2 a variable obscures a type of the same name
  static void obscure() {
    C1 Other = new C1();
    Other.m(); // @ obscure-1 C1.m=exact Other.m=absent
  }
  // 6.5.5.1 a member type shadows a java.lang type
  static void types() {
    new Thread().start(); // @ simpletype-1 Thread.start=exact
    java.lang.Thread real = new java.lang.Thread(() -> {});
    real.start(); // @ simpletype-1 Thread.start=absent
  }
  // 6.5.6 expression names
  static class Holder {
    Inner inner = new Inner();
    static class Inner {
      C1 leaf = new C1();
      static void make() { Hit.h("Inner.make"); }
    }
  }
  static void chains() {
    Holder h = new Holder();
    h.inner.leaf.m(); // @ expr-2 C1.m=exact C2.m=absent
    Holder.Inner.make(); // @ qtype-1 Inner.make=exact pot-1 Inner.make=exact
    C1 cap = new C1();
    Runnable r = () -> cap.m(); // @ expr-1 C1.m=exact C2.m=absent
    r.run();
  }
  // 6.5.3 / 6.7 package-qualified and fully qualified names
  static void packages() {
    util.Util.f(); // @ qpkg-1 Util.f=exact fqn-1 Util.f=exact
    util.deep.Deep.g(); // @ qpkg-2 Deep.g=exact
    util.deep.Deep.Nest.k(); // @ qpot-1 Nest.k=exact
  }
  // 6.5.7.1 simple method names: the innermost class that has a member of that name
  static class Base { void hm() { Hit.h("Base.hm"); } }
  void hm() { Hit.h("Main.hm"); }
  void om() { Hit.h("Main.om"); }
  class Inner extends Base {
    void t() {
      hm(); // @ meth-1 Base.hm=exact Main.hm=absent
      om(); // @ meth-1 Main.om=exact
    }
  }
  // 6.6.1 a private method is not inherited
  static class P {
    private void pv() { Hit.h("P.pv"); }
    void callPv() { pv(); } // @ access-1 P.pv=exact Q.pv=absent
  }
  static class Q extends P { void pv() { Hit.h("Q.pv"); } }
  static void access() {
    Q q = new Q();
    q.pv(); // @ access-1 Q.pv=exact P.pv=absent
    q.callPv();
  }
  public static void main(String[] args) {
    scope();
    new Main().shadow(new C1());
    new Main().spaces();
    obscure();
    types();
    chains();
    packages();
    new Main().new Inner().t();
    access();
  }
}
