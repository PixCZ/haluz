import hit.Hit;
import java.util.function.Supplier;

public class Main {
  static class C1 { void m() { Hit.h("C1.m"); } }
  static class C2 { void m() { Hit.h("C2.m"); } }
  interface I { void im(); }
  interface J { void jm(); }
  static class A {
    void m() { Hit.h("A.m"); }
    void n() { Hit.h("A.n"); }
    @Override public String toString() { Hit.h("A.toString"); return "A"; }
  }
  static class B extends A { @Override void m() { Hit.h("B.m"); } }
  static class AJ extends A implements I, J {
    public void im() { Hit.h("AJ.im"); }
    public void jm() { Hit.h("AJ.jm"); }
  }
  static class Box<T> {
    T item;
    Box(T t) { item = t; }
    T get() { return item; }
    <R> Box<R> map(R r) { return new Box<>(r); }
  }

  // 4.4 type variable: members come from the bound
  static <T extends A> void tv(T t) {
    t.n(); // @ tvar-1 A.n=exact C1.m=absent
  }
  // 4.9 intersection type: members of every bound
  static <T extends A & J> void inter(T t) {
    t.jm(); // @ inter-1 J.jm=exact AJ.jm=hierarchy
    t.n(); // @ inter-1 A.n=exact
  }
  static void params() {
    Box<C1> b1 = new Box<>(new C1());
    b1.get().m(); // @ parm-1 C1.m=exact C2.m=absent
    Box<C2> b2 = new Box<C2>(new C2());
    b2.get().m(); // @ parm-1 C2.m=exact C1.m=absent
    b2.item.m(); // @ parm-2 C2.m=exact C1.m=absent
    b1.map(new C2()).get().m(); // @ parm-3 C2.m=exact C1.m=absent
  }
  static void subtyping() {
    A a = new B();
    a.m(); // @ sub-1 A.m=exact B.m=hierarchy C1.m=absent
    B b = new B();
    b.n(); // @ sub-1 A.n=exact
    AJ aj = new AJ();
    I i = aj;
    i.im(); // @ sub-2 I.im=exact AJ.im=hierarchy
    J j = aj;
    j.jm(); // @ sub-2 J.jm=exact AJ.jm=hierarchy
    Object o = new Object();
    o.toString(); // @ sub-3 A.toString=absent
    a.toString(); // @ sub-3 A.toString=exact
  }
  static void arrays() {
    A[] as = {new A()};
    as[0].m(); // @ arr-1 A.m=exact C1.m=absent
    C1[][] grid = {{new C1()}};
    grid[0][0].m(); // @ arr-1 C1.m=exact C2.m=absent
    new C2[] {new C2()}[0].m(); // @ arr-1 C2.m=exact C1.m=absent
  }
  static C1 sfield = new C1();
  C2 ifield = new C2();
  void kinds(C1 param) {
    param.m(); // @ vars-1 C1.m=exact C2.m=absent
    C1 local = new C1();
    local.m(); // @ vars-1 C1.m=exact C2.m=absent
    sfield.m(); // @ vars-1 C1.m=exact C2.m=absent
    ifield.m(); // @ vars-1 C2.m=exact C1.m=absent
    this.ifield.m(); // @ vars-1 C2.m=exact C1.m=absent
    C1[] comp = {new C1()};
    comp[0].m(); // @ vars-1 C1.m=exact
  }
  // 4.11 where types are used: each use of A is a listed usage of the type
  static class Uses extends A implements Supplier<A> { // @ uses-1 A=listed
    A field; // @ uses-1 A=listed
    public A get() { return field; } // @ uses-1 A=listed
    void use(Object o, A p) throws RuntimeException { // @ uses-1 A=listed
      A c = (A) o; // @ uses-1 A=listed
      if (o instanceof A) { c.n(); } // @ uses-1 A=listed
      Class<?> k = A.class; // @ uses-1 A=listed
      java.util.List<A> l = new java.util.ArrayList<A>(); // @ uses-1 A=listed
      A[] arr = new A[1]; // @ uses-1 A=listed
    }
  }
  public static void main(String[] args) {
    tv(new B());
    inter(new AJ());
    params();
    subtyping();
    arrays();
    new Main().kinds(new C1());
    new Uses().use(new A(), new A());
  }
}
