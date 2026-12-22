using System;
using System.Collections.Generic;
using System.Threading.Tasks;

public class C1 { public void M() { Hit.H("C1.M"); } }
public class C2 { public void M() { Hit.H("C2.M"); } }
public class A { public void N() { Hit.H("A.N"); } }
public class B : A { public void OnlyB() { Hit.H("B.OnlyB"); } }
public class Res : IDisposable {
  public void Use() { Hit.H("Res.Use"); }
  public void Dispose() { Hit.H("Res.Dispose"); }
}
public class MyEx : Exception { public void Info() { Hit.H("MyEx.Info"); } }
static class Program {
  static IEnumerable<C1> Gen() { yield return new C1(); }
  static async IAsyncEnumerable<C2> AGen() { await Task.Yield(); yield return new C2(); }
  static C1 Make() { Hit.H("Program.Make"); return new C1(); }
  static async Task Async() {
    await foreach (var x in AGen()) x.M(); // @ awaitforeach-1 C2.M=exact C1.M=absent
  }
  static void Main() {
    foreach (var c in Gen()) c.M(); // @ iter-1 C1.M=exact C2.M=absent
    foreach (var c in new List<C2> { new C2() }) c.M(); // @ foreach-1 C2.M=exact C1.M=absent
    foreach (C1 c in new object[] { new C1() }) c.M(); // @ foreach-1 C1.M=exact C2.M=absent
    using (var r = new Res()) r.Use(); // @ using-1 Res.Use=exact
    using var r2 = new Res();
    r2.Use(); // @ using-1 Res.Use=exact
    try { throw new MyEx(); } catch (MyEx e) { e.Info(); } // @ catch-1 MyEx.Info=exact
    try { throw new MyEx(); } catch (Exception e2) when (e2 is MyEx m) { m.Info(); } // @ catch-1 MyEx.Info=exact
    var v = new C1();
    v.M(); // @ var-1 C1.M=exact C2.M=absent
    var v2 = Make();
    v2.M(); // @ var-1 C1.M=exact C2.M=absent
    void Local() { Hit.H("Program.Local"); }
    Local(); // @ localfn-1 Program.Local=exact
    C2 Adapt(C1 x) { x.M(); return new C2(); } // @ localfn-1 C1.M=exact C2.M=absent
    Adapt(new C1()).M(); // @ localfn-1 C2.M=exact C1.M=absent
    object o = new B();
    switch (o) {
      case B sb: sb.OnlyB(); break; // @ switch-1 B.OnlyB=exact
      case A sa when sa != null: sa.N(); break; // @ switch-1 A.N=exact
    }
    if (o is not A na) { } else { }
    for (var i = new C1(); i != null; i = null) i.M(); // @ for-1 C1.M=exact C2.M=absent
    lock (v) { v.M(); } // @ lock-1 C1.M=exact
    Async().Wait();
  }
}
