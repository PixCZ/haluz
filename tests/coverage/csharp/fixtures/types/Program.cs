using System;
using System.Collections.Generic;
using System.Linq.Expressions;

class C1 { public void M() { Hit.H("C1.M"); } }
class C2 { public void M() { Hit.H("C2.M"); } }
interface I { void IM(); }
interface J { void JM(); }
class A {
  public virtual void M() { Hit.H("A.M"); }
  public void N() { Hit.H("A.N"); }
  public int Cnt() { Hit.H("A.Cnt"); return 1; }
  public override string ToString() { Hit.H("A.ToString"); return "A"; }
}
class B : A { public override void M() { Hit.H("B.M"); } }
class AJ : A, I, J {
  public void IM() { Hit.H("AJ.IM"); }
  public void JM() { Hit.H("AJ.JM"); }
}
class Box<T> {
  public T Item;
  public T Prop { get; set; }
  public Box(T t) { Item = t; Prop = t; }
  public T Get() { return Item; }
  public Box<R> Map<R>(R r) { return new Box<R>(r); }
}
struct S : I {
  public void IM() { Hit.H("S.IM"); }
  public void SM() { Hit.H("S.SM"); }
}
class Dyn {
  public void DM(int x) { Hit.H("Dyn.DM(int)"); }
  public void DM(string x) { Hit.H("Dyn.DM(string)"); }
}
class Holder {
  A[] arr = { new A() };
  public ref A RefGet() { return ref arr[0]; }
  public static bool Try(out A a) { a = new A(); return true; }
}

static class Program {
  // 8.4.5 / 8.5: members of a type parameter come from its constraints
  static void Tv<T>(T t) where T : A {
    t.N(); // @ tvar-1 A.N=exact C1.M=absent
  }
  static void Inter<T>(T t) where T : A, J {
    t.JM(); // @ tparam-1 J.JM=exact AJ.JM=hierarchy
    t.N(); // @ tparam-1 A.N=exact
  }
  static void Chain<T, U>(U u) where U : T where T : A {
    u.N(); // @ tvar-2 A.N=exact
  }
  static void Params() {
    var b1 = new Box<C1>(new C1());
    b1.Get().M(); // @ targ-1 C1.M=exact C2.M=absent
    var b2 = new Box<C2>(new C2());
    b2.Get().M(); // @ targ-1 C2.M=exact C1.M=absent
    b2.Item.M(); // @ targ-2 C2.M=exact C1.M=absent
    b2.Prop.M(); // @ targ-2 C2.M=exact C1.M=absent
    b1.Map(new C2()).Get().M(); // @ targ-3 C2.M=exact C1.M=absent
    var nested = new Box<Box<C1>>(b1);
    nested.Get().Get().M(); // @ targ-4 C1.M=exact C2.M=absent
  }
  // 8.3.11 tuples
  static void Tuples() {
    var t = (First: new C1(), Second: new C2());
    t.First.M(); // @ tuple-1 C1.M=exact C2.M=absent
    t.Second.M(); // @ tuple-1 C2.M=exact C1.M=absent
    t.Item2.M(); // @ tuple-2 C2.M=exact C1.M=absent
    (C1 c, C2 d) = (new C1(), new C2());
    d.M(); // @ tuple-2 C2.M=exact C1.M=absent
  }
  // 8.3.12 nullable value types and 8.9.3 nullable reference types
  static void Nullables() {
    S? ns = new S();
    ns.Value.SM(); // @ nullv-1 S.SM=exact
    ns?.SM(); // @ nullv-1 S.SM=exact
    A? na = new A();
    na?.N(); // @ nullref-1 A.N=exact
    na!.N(); // @ nullref-1 A.N=exact
  }
  // 8.2.3 object, 8.2.6 interface types, 8.2.4 dynamic
  static void Kinds() {
    object o = new A();
    o.ToString(); // @ object-1 A.ToString=hierarchy
    I i = new S();
    i.IM(); // @ iface-1 I.IM=exact S.IM=hierarchy
    dynamic d = new Dyn();
    d.DM(1); // @ dyn-1 Dyn.DM(int)=probable Dyn.DM(string)=absent
  }
  // 8.6 expression trees: the lambda body is bound against the delegate type
  static void Trees() {
    Expression<Func<A, int>> ex = a => a.Cnt(); // @ exptree-1 A.Cnt=exact
  }
  // 9.7.1 reference returns, 9.2.9.2 discards
  static void Refs() {
    var h = new Holder();
    h.RefGet().N(); // @ refret-1 A.N=exact
    ref A r = ref h.RefGet();
    r.N(); // @ refret-1 A.N=exact
    Holder.Try(out _); // @ disc-1 Holder.Try=exact
    _ = new A().Cnt(); // @ disc-1 A.Cnt=exact
  }
  // 17.6 array covariance, 17.2.3 arrays and the generic collection interfaces
  static void Arrays() {
    A[] ar = new B[1]; ar[0] = new B();
    ar[0].M(); // @ arrcov-1 A.M=exact B.M=hierarchy
    IList<A> il = new A[1]; il[0] = new A();
    il[0].N(); // @ arrgen-1 A.N=exact
  }
  static void Main() {
    Arrays();
    Tv(new B()); Inter(new AJ()); Chain<A, B>(new B());
    Params(); Tuples(); Nullables(); Kinds(); Trees(); Refs();
  }
}
