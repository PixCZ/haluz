import hit.Hit;

// A pattern variable p shadows the field p: in scope p is a C1, outside it is the field (a C2).
public class Main {
  static class C1 { boolean t() { Hit.h("C1.t"); return true; } }
  static class C2 { boolean t() { Hit.h("C2.t"); return true; } }
  record Pt(C1 a, int k) {}
  static C2 p = new C2();

  // 6.3.1.1 && and 6.3.1.5 instanceof
  static void and(Object o) {
    boolean b = o instanceof C1 p && p.t(); // @ ps-and C1.t=exact C2.t=absent
  }
  // 6.3.1.2 ||
  static void or(Object o) {
    boolean b = !(o instanceof C1 p) || p.t(); // @ ps-or C1.t=exact C2.t=absent
  }
  // 6.3.1.3 !
  static void not(Object o) {
    boolean b = !(o instanceof C1 p) ? p.t() : false; // @ ps-not C2.t=exact C1.t=absent
    boolean c = !(o instanceof C1 p) ? false : p.t(); // @ ps-not C1.t=exact C2.t=absent
  }
  // 6.3.1.4 ?:
  static void cond(Object o) {
    boolean b = o instanceof C1 p ? p.t() : false; // @ ps-cond C1.t=exact C2.t=absent
    boolean c = o instanceof C1 p ? false : p.t(); // @ ps-cond C2.t=exact C1.t=absent
  }
  // 6.3.1.5 / 6.3.1.7 instanceof and parentheses
  static void inst(Object o) {
    if (o instanceof C1 p) p.t(); // @ ps-inst C1.t=exact C2.t=absent
    else p.t(); // @ ps-inst C2.t=exact C1.t=absent
    boolean b = ((o instanceof C1 p)) && p.t(); // @ ps-paren C1.t=exact C2.t=absent
  }
  // 6.3.1.6 switch expressions
  static void swexpr(Object o) {
    boolean b = switch (o) {
      case C1 p -> p.t(); // @ ps-swexpr C1.t=exact C2.t=absent
      default -> p.t(); // @ ps-swexpr C2.t=exact C1.t=absent
    };
  }
  // 6.3.2.1 blocks and 6.3.2.2 if: the variable stays in scope after an if that cannot complete normally
  static void block(Object o) {
    if (!(o instanceof C1 p)) { return; }
    p.t(); // @ ps-if C1.t=exact C2.t=absent
  }
  static void blockEnd(Object o) {
    { if (!(o instanceof C1 p)) { return; } p.t(); } // @ ps-block C1.t=exact C2.t=absent
    p.t(); // @ ps-block C2.t=exact C1.t=absent
  }
  // 6.3.2.3 while
  static void whileLoop(Object o) {
    while (!(o instanceof C1 p)) { o = new C1(); }
    p.t(); // @ ps-while C1.t=exact C2.t=absent
  }
  // 6.3.2.4 do
  static void doLoop(Object o) {
    do { o = new C1(); } while (!(o instanceof C1 p));
    p.t(); // @ ps-do C1.t=exact C2.t=absent
  }
  // 6.3.2.5 for
  static void forLoop(Object o) {
    for (int i = 0; o instanceof C1 p && i < 1; i++) { p.t(); } // @ ps-for C1.t=exact C2.t=absent
    p.t(); // @ ps-for C2.t=exact C1.t=absent
  }
  // 6.3.2.6 switch statements
  static void swstmt(Object o) {
    switch (o) {
      case C1 p: p.t(); break; // @ ps-switch C1.t=exact C2.t=absent
      default: p.t(); // @ ps-switch C2.t=exact C1.t=absent
    }
  }
  // 6.3.2.7 labeled statements
  static void label(Object o) {
    lbl: { if (!(o instanceof C1 p)) break lbl; p.t(); } // @ ps-label C1.t=exact C2.t=absent
  }
  // 6.3.3 case labels: guards and record patterns
  static void guards(Object o) {
    switch (o) {
      case C1 p when p.t() -> { } // @ ps-case C1.t=exact C2.t=absent
      case Pt(C1 p, int k) when p.t() -> { } // @ ps-case C1.t=exact C2.t=absent
      default -> { }
    }
  }
  public static void main(String[] args) {
    for (Object o : new Object[] {new C1(), new C2()}) {
      and(o); or(o); not(o); cond(o); inst(o); swexpr(o);
      block(o instanceof C1 ? o : new C1());
      blockEnd(o instanceof C1 ? o : new C1());
      whileLoop(o); doLoop(o); forLoop(o); swstmt(o); label(o); guards(o);
    }
    guards(new Pt(new C1(), 1));
  }
}
