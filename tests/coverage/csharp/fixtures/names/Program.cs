using System;

class C1 { public void M() { Hit.H("C1.M"); } }
class C2 { public void M() { Hit.H("C2.M"); } }
class Base {
  public int Fld;
  public void Hm() { Hit.H("Base.Hm"); }
  public void Om() { Hit.H("Base.Om"); }
  public virtual void Vm() { Hit.H("Base.Vm"); }
  public static void SBase() { Hit.H("Base.SBase"); }
  public void Over(int x) { Hit.H("Base.Over(int)"); }
}
class Derived : Base {
  public new int Fld;
  public new void Hm() { Hit.H("Derived.Hm"); }
  public override void Vm() { Hit.H("Derived.Vm"); }
  public void Over(object x) { Hit.H("Derived.Over(object)"); }
  public void Run() {
    Hm(); // @ hideinh-1 Derived.Hm=exact Base.Hm=absent
    base.Hm(); // @ hideinh-1 Base.Hm=exact Derived.Hm=absent
    Om(); // @ simple-2 Base.Om=exact
    this.Om(); // @ this-1 Base.Om=exact
    this.Hm(); // @ this-1 Derived.Hm=exact Base.Hm=absent
    base.Vm(); // @ base-1 Base.Vm=exact Derived.Vm=absent
    Vm(); // @ this-2 Derived.Vm=exact Base.Vm=absent
  }
}
class Priv {
  void M(int x) { Hit.H("Priv.M(int)"); }
  public void M(object x) { Hit.H("Priv.M(object)"); }
  public static void SelfCall(Priv p) { p.M(1); } // @ acc-1 Priv.M(int)=exact Priv.M(object)=absent
}
class Sigs {
  public void P(int x) { Hit.H("Sigs.P(int)"); }
  public void P(string x) { Hit.H("Sigs.P(string)"); }
  public void R(int x) { Hit.H("Sigs.R(int)"); }
  public void R(ref int x) { Hit.H("Sigs.R(ref int)"); }
  public void O(out int x) { x = 0; Hit.H("Sigs.O(out int)"); }
  public void O(int x, int y) { Hit.H("Sigs.O(int, int)"); }
  public void G() { Hit.H("Sigs.G()"); }
  public void G<T>() { Hit.H("Sigs.G<T>()"); }
  public void G<T, U>() { Hit.H("Sigs.G<T, U>()"); }
}
class Outer {
  public void Hm() { Hit.H("Outer.Hm"); }
  public void Only() { Hit.H("Outer.Only"); }
  class Dup { public void M() { Hit.H("Outer.Dup.M"); } }
  public class Inner {
    public void Hm() { Hit.H("Inner.Hm"); }
    public void Run() {
      Hm(); // @ hidenest-1 Inner.Hm=exact Outer.Hm=absent
    }
  }
  public void Nest() {
    new Dup().M(); // @ unq-1 Outer.Dup.M=exact Dup.cs+Dup.M=absent
    new Inner().Run();
    new global::Dup().M(); // @ fqn-1 Dup.cs+Dup.M=exact Outer.Dup.M=absent
  }
}
class Shade {
  public static void S() { Hit.H("Shade.S"); }
  public void I() { Hit.H("Shade.I"); }
}
class User {
  public Shade Shade = new Shade();
  public C2 a = new C2();
  public void Colour() {
    Shade.S(); // @ color-1 Shade.S=exact Shade.I=absent
    Shade.I(); // @ color-1 Shade.I=exact Shade.S=absent
  }
  public void Locals(C2 b) {
    C1 a = new C1();
    a.M(); // @ scope-1 C1.M=exact C2.M=absent
    this.a.M(); // @ scope-1 C2.M=exact C1.M=absent
    b.M(); // @ scope-2 C2.M=exact C1.M=absent
    { C1 x = new C1(); x.M(); } // @ scope-3 C1.M=exact C2.M=absent
    { C2 x = new C2(); x.M(); } // @ scope-3 C2.M=exact C1.M=absent
    for (C1 x = new C1(); x != null; x = null) x.M(); // @ scope-3 C1.M=exact C2.M=absent
  }
  public static string NameOf() {
    return nameof(C1.M); // @ nameof-1 C1.M=unresolved
  }
}
static class Program {
  static void Main() {
    var d = new Derived();
    d.Run();
    d.Om(); // @ clsmem-1 Base.Om=exact
    d.Hm(); // @ hide-1 Derived.Hm=exact Base.Hm=absent
    Base b = d;
    b.Hm(); // @ hide-1 Base.Hm=exact Derived.Hm=absent
    b.Vm(); // @ virt-1 Base.Vm=exact Derived.Vm=hierarchy
    Derived.SBase(); // @ membacc-1 Base.SBase=exact
    d.Over(1); // @ ov-derived-1 Derived.Over(object)=exact Base.Over(int)=absent
    Priv.SelfCall(new Priv());
    new Priv().M(1); // @ acc-1 Priv.M(object)=exact Priv.M(int)=absent
    var s = new Sigs(); int n = 0;
    s.P(1); // @ sig-1 Sigs.P(int)=exact Sigs.P(string)=absent
    s.P("a"); // @ sig-1 Sigs.P(string)=exact Sigs.P(int)=absent
    s.R(n); // @ sig-2 Sigs.R(int)=exact Sigs.R(ref+int)=absent
    s.R(ref n); // @ sig-2 Sigs.R(ref+int)=exact Sigs.R(int)=absent
    s.O(out n); // @ sig-2 Sigs.O(out+int)=exact Sigs.O(int,+int)=absent
    s.G(); // @ sig-3 Sigs.G()=exact Sigs.G<T>()=absent
    s.G<int>(); // @ sig-3 Sigs.G<T>()=exact Sigs.G()=absent Sigs.G<T,+U>()=absent
    s.G<int, int>(); // @ sig-3 Sigs.G<T,+U>()=exact Sigs.G<T>()=absent
    new Outer().Nest();
    new User().Colour();
    new User().Locals(new C2());
    User.NameOf();
  }
}
