using System;
using System.Collections.Generic;

class A { public void N() { Hit.H("A.N"); } }
class B : A { }
interface IBase { void BaseM(); }
interface IDer : IBase { void DerM(); }
class Impl : IDer {
  public void BaseM() { Hit.H("Impl.BaseM"); }
  public void DerM() { Hit.H("Impl.DerM"); }
}
interface IEx { void X(); }
class Ex : IEx {
  void IEx.X() { Hit.H("Ex.IEx.X"); }
  public void X() { Hit.H("Ex.X"); }
}
interface IMap { void Mapped(); }
class MapBase { public void Mapped() { Hit.H("MapBase.Mapped"); } }
class MapDer : MapBase, IMap { }
interface IR { void R(); }
class RB : IR { public void R() { Hit.H("RB.R"); } }
class RD : RB, IR { public new void R() { Hit.H("RD.R"); } }
class RD2 : RB { public new void R() { Hit.H("RD2.R"); } }
interface IDef { void D() { Hit.H("IDef.D"); } }
class UsesDef : IDef { }
interface IA { void F() { Hit.H("IA.F"); } }
interface IB : IA { void IA.F() { Hit.H("IB.F"); } }
class CC : IB { }
interface IProd<out T> { T Get(); }
class Prod<T> : IProd<T> { public T V; public T Get() { return V; } }
interface IFoo { void Foo(); }
abstract class AbsI : IFoo { public abstract void Foo(); }
class ConcI : AbsI { public override void Foo() { Hit.H("ConcI.Foo"); } }
struct SImpl : IFoo { public void Foo() { Hit.H("SImpl.Foo"); } }
interface IG { void G<T>(T t); }
class GI : IG { public void G<T>(T t) { Hit.H("GI.G"); } }
static class Pick {
  public static void One(IProd<A> x) { Hit.H("Pick.One(IProd<A>)"); }
  public static void One(IProd<object> x) { Hit.H("Pick.One(IProd<object>)"); }
}
static class Program {
  static void UseTp<T>(T t) where T : IFoo {
    t.Foo(); // @ ifacetp-1 IFoo.Foo=exact SImpl.Foo=hierarchy
  }
  static void Main() {
    IDer d = new Impl();
    d.BaseM(); // @ ibase-1 IBase.BaseM=exact Impl.BaseM=hierarchy
    d.DerM(); // @ ibase-1 IDer.DerM=exact Impl.DerM=hierarchy
    IEx ie = new Ex();
    ie.X(); // @ expl-1 IEx.X=exact Ex.X=absent
    new Ex().X(); // @ expl-2 Ex.X=exact IEx.X=absent
    IMap im = new MapDer();
    im.Mapped(); // @ map-1 IMap.Mapped=exact MapBase.Mapped=hierarchy
    IR r1 = new RD();
    r1.R(); // @ reimpl-1 IR.R=exact RD.R=hierarchy RB.R=absent
    IR r2 = new RD2();
    r2.R(); // @ implinh-1 IR.R=exact RB.R=hierarchy RD2.R=absent
    IDef idf = new UsesDef();
    idf.D(); // @ dim-1 IDef.D=exact
    IA ia = new CC();
    ia.F(); // @ msi-1 IA.F=exact IB.F=hierarchy
    var pb = new Prod<B> { V = new B() };
    IProd<A> pa = pb;
    pa.Get().N(); // @ variance-1 A.N=exact
    Pick.One(pb); // @ variance-2 Pick.One(IProd<A>)=exact Pick.One(IProd<object>)=absent
    IFoo f = new ConcI();
    f.Foo(); // @ abstractimpl-1 IFoo.Foo=exact ConcI.Foo=hierarchy
    IFoo sf = new SImpl();
    sf.Foo(); // @ structimpl-1 IFoo.Foo=exact SImpl.Foo=hierarchy
    UseTp(new SImpl());
    UseTp(new ConcI());
    IG g = new GI();
    g.G(1); // @ genimpl-1 IG.G=exact GI.G=hierarchy
  }
}
