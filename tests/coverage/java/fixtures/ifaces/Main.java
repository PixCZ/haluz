import hit.Hit;
import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;

public class Main {
  static class C1 { void m() { Hit.h("C1.m"); } }
  static class C2 { void m() { Hit.h("C2.m"); } }

  interface I {
    C1 K = new C1();
    void im();
    default void dm() { Hit.h("I.dm"); }
    static void sm() { Hit.h("I.sm"); }
    private void pm() { Hit.h("I.pm"); }
    default void usePm() { pm(); } // @ priv-1 I.pm=exact
  }
  interface J extends I { void jm(); }
  interface JJ extends I { default void dm() { Hit.h("JJ.dm"); } }
  static class Impl implements J, JJ {
    public void im() { Hit.h("Impl.im"); }
    public void jm() { Hit.h("Impl.jm"); }
    public void dm() { JJ.super.dm(); } // @ dmeq-1 JJ.dm=exact I.dm=absent
    void k() { K.m(); } // @ const-2 C1.m=exact C2.m=absent
  }
  static void supers() {
    J j = new Impl();
    j.im(); // @ sub-i-1 I.im=exact Impl.im=hierarchy
    j.jm(); // @ sub-i-1 J.jm=exact Impl.jm=hierarchy
    JJ jj = new Impl();
    jj.dm(); // @ ovr-i-1 JJ.dm=exact I.dm=hierarchy
    I.sm(); // @ static-i-1 I.sm=exact
    I.K.m(); // @ const-1 C1.m=exact C2.m=absent
    new Impl().k();
    new Impl().usePm();
  }

  interface Repo<T> { T find(); }
  static class UserRepo implements Repo<C1> { public C1 find() { Hit.h("UserRepo.find"); return new C1(); } }
  static void generic() {
    Repo<C1> r = new UserRepo();
    r.find().m(); // @ gen-i-1 C1.m=exact C2.m=absent Repo.find=exact UserRepo.find=hierarchy
    new UserRepo().find().m(); // @ gen-i-1 C1.m=exact UserRepo.find=exact
  }

  interface Fn<A, R> { R ap(A a); }
  static void functional() {
    Fn<C1, C2> f = c -> new C2();
    f.ap(new C1()).m(); // @ fn-1 Fn.ap=exact C2.m=exact C1.m=absent
  }

  sealed interface S2 { void q(); }
  static final class S2a implements S2 { public void q() { Hit.h("S2a.q"); } }
  static void sealed2() {
    S2 s = new S2a();
    s.q(); // @ sealed-3 S2.q=exact S2a.q=hierarchy
  }

  @Retention(RetentionPolicy.RUNTIME)
  @interface Ann { String value() default ""; int n() default 0; }
  @Ann("v") static class T1 {} // @ ann-3 Ann=listed
  @Ann static class T2 {} // @ ann-2 Ann=listed
  @Ann(n = 1) static class T3 {} // @ ann-1 Ann=listed
  static void annotations() {
    T1.class.getAnnotation(Ann.class).value(); // @ ann-4 Ann.value=exact
  }

  public static void main(String[] args) {
    supers();
    generic();
    functional();
    sealed2();
    annotations();
    I x = new Impl();
    new Impl().dm();
    x.dm();
  }
}
