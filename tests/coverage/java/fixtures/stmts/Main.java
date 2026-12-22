import hit.Hit;
import java.util.List;

public class Main {
  static class C1 { void m() { Hit.h("C1.m"); } }
  static class C2 { void m() { Hit.h("C2.m"); } }
  static class Ex extends Exception { void diag() { Hit.h("Ex.diag"); } }
  static class Res implements AutoCloseable {
    void use() { Hit.h("Res.use"); }
    public void close() { }
  }
  static C1 make() { return new C1(); }

  public static void main(String[] args) throws Exception {
    var v = new C1();
    v.m(); // @ out-var-1 C1.m=exact C2.m=absent
    var w = make();
    w.m(); // @ out-var-1 C1.m=exact C2.m=absent
    C1[] arr = {new C1()};
    for (C1 c : arr) c.m(); // @ out-for-1 C1.m=exact C2.m=absent
    for (var c : arr) c.m(); // @ out-for-1 C1.m=exact C2.m=absent
    List<C2> list = List.of(new C2());
    for (C2 c : list) c.m(); // @ out-for-1 C2.m=exact C1.m=absent
    for (var c : list) c.m(); // @ out-for-2 C2.m=exact C1.m=absent
    try { throw new Ex(); } catch (Ex e) { e.diag(); } // @ out-catch-1 Ex.diag=exact
    try (Res r = new Res()) { r.use(); } // @ out-twr-1 Res.use=exact
    try (var r = new Res()) { r.use(); } // @ out-twr-1 Res.use=exact
    class Loc { void lm() { Hit.h("Loc.lm"); } }
    new Loc().lm(); // @ out-local-1 Loc.lm=exact
    record LR(C1 c) { void go() { c.m(); } } // @ out-local-1 C1.m=exact
    new LR(new C1()).go();
  }
}
