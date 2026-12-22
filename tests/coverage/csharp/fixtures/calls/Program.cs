using System;
using System.Collections.Generic;
using Far;

public class A {
  public void N() { Hit.H("A.N"); }
  public int Cnt() { Hit.H("A.Cnt"); return 1; }
  public void Inst() { Hit.H("A.Inst"); }
}
public class B : A { }
public class C : B { }
public class C1 { public void M() { Hit.H("C1.M"); } }
public class C2 { public void M() { Hit.H("C2.M"); } public C1 Make() { return new C1(); } }
namespace Far {
  public static class FarExt { public static void Near(this A a) { Hit.H("FarExt.Near"); } }
}
static class Ov {
  public static void F(object o) { Hit.H("Ov.F(object)"); }
  public static void F(A a) { Hit.H("Ov.F(A)"); }
  public static void F(B b) { Hit.H("Ov.F(B)"); }
  public static void L(int x) { Hit.H("Ov.L(int)"); }
  public static void L(long x) { Hit.H("Ov.L(long)"); }
  public static void L(double x) { Hit.H("Ov.L(double)"); }
  public static void D(long x) { Hit.H("Ov.D(long)"); }
  public static void D(double x) { Hit.H("Ov.D(double)"); }
  public static void Nm(int a, int b) { Hit.H("Ov.Nm(int, int)"); }
  public static void Nm(int a, int c, int d = 0) { Hit.H("Ov.Nm(int, int, int)"); }
  public static void Op(int x) { Hit.H("Ov.Op(int)"); }
  public static void Op(int x, int y = 0) { Hit.H("Ov.Op(int, int)"); }
  public static void Pa(int x) { Hit.H("Ov.Pa(int)"); }
  public static void Pa(params int[] xs) { Hit.H("Ov.Pa(int[])"); }
  public static void Gn<T>(T t) { Hit.H("Ov.Gn<T>(T)"); }
  public static void Gn(A a) { Hit.H("Ov.Gn(A)"); }
  public static void Gs<T>(T t) { Hit.H("Ov.Gs<T>(T)"); }
  public static void Gs<T>(List<T> t) { Hit.H("Ov.Gs<T>(List<T>)"); }
  public static void Act(Action a) { Hit.H("Ov.Act(Action)"); }
  public static void Act(Func<int> f) { Hit.H("Ov.Act(Func<int>)"); }
  public static void Arr(int[] a) { Hit.H("Ov.Arr(int[])"); }
  public static void Arr(string s) { Hit.H("Ov.Arr(string)"); }
}
class GC<T> {
  public void M(T t) { Hit.H("GC.M(T)"); }
  public void M(int i) { Hit.H("GC.M(int)"); }
}
public enum Color { Red, Green }
static class ColorExt { public static void Paint(this Color c) { Hit.H("ColorExt.Paint"); } }
static class SeqExt { public static IEnumerable<R> Sel<T, R>(this IEnumerable<T> xs, Func<T, R> f) { foreach (var x in xs) yield return f(x); } }
static class Ext {
  public static void Hi(this A a) { Hit.H("Ext.Hi(A)"); }
  public static void Hi(this B b) { Hit.H("Ext.Hi(B)"); }
  public static void Inst(this A a) { Hit.H("Ext.Inst"); }
  public static void Seq<T>(this IEnumerable<T> xs) { Hit.H("Ext.Seq"); }
  public static void Prim(this int x) { Hit.H("Ext.Prim"); }
  public static void OnObj(this object o) { Hit.H("Ext.OnObj"); }
}
static class Inf {
  public static T Id<T>(T t) { return t; }
  public static R Map<S, R>(S s, Func<S, R> f) { return f(s); }
  public static T First<T>(List<T> xs) { return xs[0]; }
  public static T Pick<T>(T a, T b) { return a; }
  public static void Apply<T>(T t, Action<T> act) { act(t); }
  public static T Make<T>(Func<T> f) { return f(); }
  public static C1 Conv(A a) { return new C1(); }
}
namespace Scope {
  static class NearExt { public static void Near(this A a) { Hit.H("NearExt.Near"); } }
  class Caller { public void Run() { new A().Near(); } } // @ ext-5 NearExt.Near=exact FarExt.Near=absent
}
static class Program {
  static void Main() {
    var a = new A(); var b = new B(); var c = new C();
    Ov.F(a); // @ ov-1 Ov.F(A)=exact Ov.F(object)=absent Ov.F(B)=absent
    Ov.F(b); // @ ov-1 Ov.F(B)=exact Ov.F(A)=absent
    Ov.F(c); // @ ov-1 Ov.F(B)=exact Ov.F(A)=absent Ov.F(object)=absent
    Ov.F("s"); // @ ov-1 Ov.F(object)=exact Ov.F(A)=absent
    A sb = new B();
    Ov.F(sb); // @ ov-2 Ov.F(A)=exact Ov.F(B)=absent
    Ov.F(null); // @ ov-3 Ov.F(B)=exact Ov.F(A)=absent Ov.F(object)=absent
    Ov.L(1); // @ ov-4 Ov.L(int)=exact Ov.L(long)=absent Ov.L(double)=absent
    Ov.L(1L); // @ ov-4 Ov.L(long)=exact Ov.L(int)=absent
    Ov.L(1.0f); // @ ov-4 Ov.L(double)=exact Ov.L(long)=absent
    Ov.D(1); // @ ov-5 Ov.D(long)=exact Ov.D(double)=absent
    Ov.Nm(1, c: 2); // @ ov-6 Ov.Nm(int,+int,+int)=exact Ov.Nm(int,+int)=absent
    Ov.Nm(1, 2); // @ ov-6 Ov.Nm(int,+int)=exact Ov.Nm(int,+int,+int)=absent
    Ov.Op(1); // @ ov-7 Ov.Op(int)=exact Ov.Op(int,+int)=absent
    Ov.Pa(1); // @ ov-8 Ov.Pa(int)=exact Ov.Pa(int[])=absent
    Ov.Pa(1, 2); // @ ov-8 Ov.Pa(int[])=exact Ov.Pa(int)=absent
    Ov.Gn(a); // @ ov-9 Ov.Gn(A)=exact Ov.Gn<T>(T)=absent
    Ov.Gn(1); // @ ov-9 Ov.Gn<T>(T)=exact Ov.Gn(A)=absent
    Ov.Gs(new List<int>()); // @ ov-10 Ov.Gs<T>(List<T>)=exact Ov.Gs<T>(T)=absent
    Ov.Act(() => 1); // @ ov-11 Ov.Act(Func<int>)=exact Ov.Act(Action)=absent
    Ov.Act(() => { }); // @ ov-11 Ov.Act(Action)=exact Ov.Act(Func<int>)=absent
    Ov.Arr(new int[1]); // @ ov-13 Ov.Arr(int[])=exact Ov.Arr(string)=absent
    new GC<int>().M(1); // @ ov-12 GC.M(int)=exact GC.M(T)=absent
    new GC<string>().M("s"); // @ ov-12 GC.M(T)=exact GC.M(int)=absent
    a.Hi(); // @ ext-1 Ext.Hi(A)=exact Ext.Hi(B)=absent
    b.Hi(); // @ ext-1 Ext.Hi(B)=exact Ext.Hi(A)=absent
    a.Inst(); // @ ext-2 A.Inst=exact Ext.Inst=absent
    new List<int>().Seq(); // @ ext-3 Ext.Seq=exact
    5.Prim(); // @ ext-3 Ext.Prim=exact
    Ext.Hi(a); // @ ext-4 Ext.Hi(A)=exact Ext.Hi(B)=absent
    new Scope.Caller().Run();
    "s".OnObj(); // @ ext-6 Ext.OnObj=exact
    Inf.Id(a).N(); // @ infer-1 A.N=exact
    Inf.Id(new C1()).M(); // @ infer-1 C1.M=exact C2.M=absent
    Inf.Map(a, x => new C2()).M(); // @ infer-2 C2.M=exact C1.M=absent
    Inf.Map(a, x => x.Cnt()); // @ infer-3 A.Cnt=exact
    Inf.First(new List<C1> { new C1() }).M(); // @ infer-4 C1.M=exact C2.M=absent
    Inf.Pick(b, a).N(); // @ infer-5 A.N=exact
    Inf.Apply(new C2(), x => x.M()); // @ infer-3 C2.M=exact C1.M=absent
    Inf.Make(() => new C1()).M(); // @ infer-6 C1.M=exact C2.M=absent
    Inf.Map(a, Inf.Conv).M(); // @ infer-7 C1.M=exact C2.M=absent
    Color.Red.Paint(); // @ enum-1 ColorExt.Paint=exact
    foreach (var r in new List<C2> { new C2() }.Sel(x => x.Make())) r.M(); // @ infer-9 C1.M=exact C2.M=absent
    Inf.Id<C2>(new C2()).M(); // @ infer-8 C2.M=exact
  }
}
