using System;
using System.Collections.Generic;

class C1 { public void M() { Hit.H("C1.M"); } }
class C2 { public void M() { Hit.H("C2.M"); } }
abstract class Shape {
  public abstract void Draw();
  public virtual void Name() { Hit.H("Shape.Name"); }
  public void Render() { Draw(); } // @ abs-1 Shape.Draw=exact Circle.Draw=hierarchy Square.Draw=hierarchy
}
class Circle : Shape {
  public override void Draw() { Hit.H("Circle.Draw"); }
  public override void Name() { Hit.H("Circle.Name"); }
}
class Square : Shape { public override void Draw() { Hit.H("Square.Draw"); } }
sealed class Leaf : Circle { public override void Name() { Hit.H("Leaf.Name"); } }
class Mid : Circle { public sealed override void Draw() { Hit.H("Mid.Draw"); } }
static class Tools {
  public static void Sweep() { Hit.H("Tools.Sweep"); }
  public static void Shout(this C1 c) { Hit.H("Tools.Shout"); }
}
class Base<T> {
  public T Val;
  public T Get() { return Val; }
  public virtual void Hook(T t) { Hit.H("Base<T>.Hook"); }
}
class DerivedA : Base<C1> {
  public DerivedA() { Val = new C1(); }
  public void Run() {
    Get().M(); // @ basegen-1 C1.M=exact C2.M=absent
    Val.M(); // @ basegen-1 C1.M=exact C2.M=absent
  }
  public override void Hook(C1 t) { t.M(); } // @ basegen-2 C1.M=exact C2.M=absent
}
class Crtp<T> where T : Crtp<T> {
  public T Self() { return (T)this; }
  public void Own() { Hit.H("Crtp.Own"); }
}
class Concrete : Crtp<Concrete> { public void Extra() { Hit.H("Concrete.Extra"); } }
partial class Split {
  public void FromA() { Hit.H("Split.FromA"); FromB(); } // @ partial-1 Split.FromB=exact
  partial void Hook();
  public void Fire() { Hook(); } // @ partial-2 Split.Hook=exact
}
class Gen<T> {
  public T Item;
  public void Same() { Hit.H("Gen.Same"); }
  public void CallSelf() { this.Same(); Same(); } // @ inst-1 Gen.Same=exact
  public class Nested { public T Value; public void Use() { } }
  public Nested Make() { return new Nested { Value = Item }; }
}
class Pair<X, Y> { public X First; public Y Second; public Pair(X x, Y y) { First = x; Second = y; } public Pair<Y, X> Swap() { return new Pair<Y, X>(Second, First); } }
class Holder {
  public C2 Field = Make("init"); // @ finit-1 Holder.Make=exact
  public static C1 Shared = MakeS(); // @ finit-2 Holder.MakeS=exact
  static C2 Make(string s) { Hit.H("Holder.Make"); return new C2(); }
  static C1 MakeS() { Hit.H("Holder.MakeS"); return new C1(); }
  public static void Const() { Hit.H("Holder.Const"); }
  public void Inst() { Const(); } // @ static-1 Holder.Const=exact
  public class In { public void Go() { Const(); } } // @ nested-1 Holder.Const=exact
}
class Ctors {
  public Ctors() : this(1) { Hit.H("Ctors.Ctors()"); } // @ ctorinit-1 Ctors.Ctors(int)=exact Ctors.Ctors(string)=absent
  public Ctors(int x) { Hit.H("Ctors.Ctors(int)"); }
  public Ctors(string s) { Hit.H("Ctors.Ctors(string)"); }
}
class CtorBase { public CtorBase(int x) { Hit.H("CtorBase.CtorBase(int)"); } public CtorBase() { Hit.H("CtorBase.CtorBase()"); } }
class CtorDerived : CtorBase { public CtorDerived() : base(3) { } } // @ ctorinit-2 CtorBase.CtorBase(int)=exact CtorBase.CtorBase()=absent
class Implicit { public void M() { Hit.H("Implicit.M"); } }
class Params {
  public void P(params C1[] xs) { Hit.H("Params.P(C1[])"); }
  public void P(C2 x) { Hit.H("Params.P(C2)"); }
}
class Props {
  public C1 Auto { get; set; } = new C1();
  public C2 Expr => new C2();
  public virtual C1 Virt { get { Hit.H("Props.Virt"); return new C1(); } }
  public event Action Changed;
  public void Fire() { Changed?.Invoke(); }
  public C2 this[int i] { get { Hit.H("Props.this[int]"); return new C2(); } }
  public C1 this[string s] { get { Hit.H("Props.this[string]"); return new C1(); } }
  public static Props operator +(Props a, Props b) { Hit.H("Props.op_Addition"); return a; }
}
class PropsD : Props { public override C1 Virt { get { Hit.H("PropsD.Virt"); return new C1(); } } }
static class Program {
  static void Handler() { Hit.H("Program.Handler"); }
  static void Main() {
    Shape s = new Circle();
    s.Render();
    s.Name(); // @ virt-2 Shape.Name=exact Circle.Name=hierarchy
    new Circle().Name(); // @ virt-2 Circle.Name=exact Shape.Name=absent
    new Square().Name(); // @ virt-2 Shape.Name=exact Circle.Name=absent
    Leaf lf = new Leaf();
    lf.Name(); // @ sealed-1 Leaf.Name=exact Circle.Name=absent
    new Mid().Draw(); // @ sealed-2 Mid.Draw=exact Circle.Draw=absent
    Tools.Sweep(); // @ staticcls-1 Tools.Sweep=exact
    new DerivedA().Run();
    new DerivedA().Hook(new C1());
    new DerivedA().Get().M(); // @ basegen-1 C1.M=exact C2.M=absent
    new Concrete().Self().Extra(); // @ basegen-3 Concrete.Extra=exact
    new Concrete().Self().Own(); // @ basegen-3 Crtp.Own=exact
    var sp = new Split(); sp.FromA(); sp.Fire();
    var g = new Gen<C1> { Item = new C1() }; g.CallSelf();
    g.Item.M(); // @ constr-1 C1.M=exact C2.M=absent
    var nested = new Gen<C2>.Nested { Value = new C2() };
    nested.Value.M(); // @ nestgen-1 C2.M=exact C1.M=absent
    g.Make().Value.M(); // @ nestgen-1 C1.M=exact C2.M=absent
    var pr = new Pair<C1, C2>(new C1(), new C2());
    pr.Swap().First.M(); // @ constr-2 C2.M=exact C1.M=absent
    pr.Swap().Second.M(); // @ constr-2 C1.M=exact C2.M=absent
    new Holder().Inst();
    new Holder.In().Go();
    new Ctors();
    new Ctors("a"); // @ ctor-1 Ctors.Ctors(string)=exact Ctors.Ctors(int)=absent
    new Ctors(2); // @ ctor-1 Ctors.Ctors(int)=exact Ctors.Ctors(string)=absent
    new CtorDerived();
    new Implicit().M(); // @ ctor-2 Implicit.M=exact
    var pa = new Params();
    pa.P(new C1(), new C1()); // @ params-1 Params.P(C1[])=exact Params.P(C2)=absent
    pa.P(new C2()); // @ params-1 Params.P(C2)=exact Params.P(C1[])=absent
    var pp = new Props();
    pp.Auto.M(); // @ prop-1 C1.M=exact C2.M=absent
    pp.Expr.M(); // @ prop-1 C2.M=exact C1.M=absent
    pp.Auto = new C1();
    pp.Changed += Handler; // @ event-1 Program.Handler=listed
    pp.Fire();
    pp[1].M(); // @ indexer-1 C2.M=exact C1.M=absent
    pp["k"].M(); // @ indexer-1 C1.M=exact C2.M=absent
    Props pd = new PropsD();
    pd.Virt.M(); // @ prop-2 C1.M=exact
    var sum = pp + pp; // @ operator-1 Props.op_Addition=exact
  }
}
