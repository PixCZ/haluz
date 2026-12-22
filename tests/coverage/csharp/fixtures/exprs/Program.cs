using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading.Tasks;

public class C1 { public void M() { Hit.H("C1.M"); } public C2 Next() { Hit.H("C1.Next"); return new C2(); } }
public class C2 { public void M() { Hit.H("C2.M"); } public bool Ok() { Hit.H("C2.Ok"); return true; } }
public class A { public int Cnt() { Hit.H("A.Cnt"); return 1; } public virtual void N() { Hit.H("A.N"); } public C1 Prop { get; set; } = new C1(); }
public class B : A { public override void N() { Hit.H("B.N"); } public void OnlyB() { Hit.H("B.OnlyB"); } }
public class Pt {
  public C1 X = new C1(); public C2 Y = new C2();
  public void Deconstruct(out C1 x, out C2 y) { x = X; y = Y; }
  public static implicit operator C2(Pt p) { Hit.H("Pt.op_Implicit"); return p.Y; }
  public static explicit operator C1(Pt p) { Hit.H("Pt.op_Explicit"); return p.X; }
}
public class Num {
  public static Num operator +(Num a, Num b) { Hit.H("Num.op_Addition"); return a; }
  public static Num operator -(Num a) { Hit.H("Num.op_UnaryNegation"); return a; }
  public static bool operator ==(Num a, Num b) { Hit.H("Num.op_Equality"); return true; }
  public static bool operator !=(Num a, Num b) { Hit.H("Num.op_Inequality"); return false; }
  public static Num operator +(Num a, C1 b) { Hit.H("Num.op_Addition(C1)"); return a; }
  public void Ping() { Hit.H("Num.Ping"); }
}
public class Cust<T> {
  public T V;
  public Cust<T> Where(Func<T, bool> p) { Hit.H("Cust.Where"); return this; }
  public Cust<R> Select<R>(Func<T, R> f) { Hit.H("Cust.Select"); return new Cust<R> { V = f(V) }; }
}
public delegate C1 Maker(int x);
public class Host {
  public C1 Make(int x) { Hit.H("Host.Make(int)"); return new C1(); }
  public C2 Make(string x) { Hit.H("Host.Make(string)"); return new C2(); }
  public event Action Evt;
  public void Raise() { if (Evt != null) Evt(); }
}
public class Item { public C1 Child = new C1(); public static Item Nil() { return null; } public Item Inner; }
static class Program {
  static void Handler() { Hit.H("Program.Handler"); }
  static async Task<C1> Fetch() { await Task.Yield(); return new C1(); }
  static C2 MakeC2() { Hit.H("Program.MakeC2"); return new C2(); }
  static void OutP(out C1 c) { c = new C1(); }
  static async Task Awaits() {
    (await Fetch()).M(); // @ await-1 C1.M=exact C2.M=absent
    var r = await Fetch();
    r.M(); // @ await-1 C1.M=exact C2.M=absent
  }
  static void Main() {
    object o = new B();
    A a = new A(); B b = new B();
    // 12.9.8 cast, 12.14.12 is / as
    ((B)o).OnlyB(); // @ cast-1 B.OnlyB=exact
    (o as B).OnlyB(); // @ as-1 B.OnlyB=exact
    if (o is B bb) bb.OnlyB(); // @ is-1 B.OnlyB=exact
    if (o is A) { ((A)o).N(); } // @ cast-2 A.N=exact B.N=hierarchy
    // 11.2 patterns
    if (o is B decl && decl != null) decl.OnlyB(); // @ pat-1 B.OnlyB=exact
    if (b is var v) v.OnlyB(); // @ pat-4 B.OnlyB=exact
    var pt = new Pt();
    if (pt is { X: var px }) px.M(); // @ pat-2 C1.M=exact C2.M=absent
    if (pt is (C1 pc1, C2 pc2)) pc2.M(); // @ pat-3 C2.M=exact C1.M=absent
    if (new A() is { Prop: C1 prop }) prop.M(); // @ pat-2 C1.M=exact
    // 12.7 deconstruction
    var (dx, dy) = pt;
    dx.M(); // @ decon-1 C1.M=exact C2.M=absent
    dy.M(); // @ decon-1 C2.M=exact C1.M=absent
    C1 ex; C2 ey; (ex, ey) = pt;
    ey.M(); // @ decon-3 C2.M=exact
    var (tx, ty) = (new C2(), new C1());
    tx.M(); // @ decon-2 C2.M=exact C1.M=absent
    // 12.17 ??, 12.20 ?:, 12.11 switch expression
    C1 maybe = null;
    (maybe ?? new C1()).M(); // @ coalesce-1 C1.M=exact
    A cond = true ? new B() : new A();
    (true ? new C1() : new C1()).M(); // @ cond-1 C1.M=exact C2.M=absent
    (true ? b : a).N(); // @ cond-2 A.N=exact B.N=hierarchy
    var sw = o switch { B s1 => s1, _ => null };
    sw.OnlyB(); // @ swexpr-1 B.OnlyB=exact
    // 12.19 declaration expressions
    OutP(out var oc);
    oc.M(); // @ outvar-1 C1.M=exact C2.M=absent
    OutP(out C1 oc2);
    oc2.M(); // @ outvar-1 C1.M=exact
    // 12.8.8 null-conditional
    var it = new Item { Inner = new Item() };
    it?.Child.M(); // @ nullcond-1 C1.M=exact C2.M=absent
    it.Inner?.Child.M(); // @ nullcond-1 C1.M=exact
    it?.Child?.Next().M(); // @ nullcond-1 C2.M=exact C1.M=absent
    var arr = new List<C1> { new C1() };
    arr?[0].M(); // @ nullcond-2 C1.M=exact C2.M=absent
    // 12.8.12 element access, 12.8.17 object creation
    C1[] ca = { new C1() };
    ca[0].M(); // @ elem-1 C1.M=exact C2.M=absent
    C2[][] jag = { new[] { new C2() } };
    jag[0][0].M(); // @ elem-1 C2.M=exact C1.M=absent
    var imp = new[] { new C2(), new C2() };
    imp[0].M(); // @ elem-2 C2.M=exact C1.M=absent
    var mat = new C1[1, 1]; mat[0, 0] = new C1();
    mat[0, 0].M(); // @ elem-1 C1.M=exact
    var anon = new { Who = new C1(), What = new C2() };
    anon.Who.M(); // @ anon-1 C1.M=exact C2.M=absent
    anon.What.M(); // @ anon-1 C2.M=exact C1.M=absent
    var oi = new A { Prop = new C1() };
    oi.Prop.M(); // @ objinit-1 C1.M=exact
    var li = new List<C2> { new C2() };
    li[0].M(); // @ objinit-2 C2.M=exact C1.M=absent
    foreach (var e in li) e.M(); // @ foreach-1 C2.M=exact C1.M=absent
    // 12.4 operators, 10.5 user-defined conversions
    var n1 = new Num(); var n2 = new Num();
    var n3 = n1 + n2; // @ op-1 Num.op_Addition=exact
    var n4 = -n1; // @ op-2 Num.op_UnaryNegation=exact
    var n5 = n1 + new C1(); // @ op-3 Num.op_Addition(C1)=exact
    bool same = n1 == n2; // @ op-4 Num.op_Equality=exact Num.op_Inequality=absent
    n3.Ping(); // @ op-1 Num.Ping=exact
    C2 viaImp = pt; // @ udc-1 Pt.op_Implicit=exact
    viaImp.M(); // @ udc-1 C2.M=exact
    C1 viaExp = (C1)pt; // @ udc-2 Pt.op_Explicit=exact
    viaExp.M(); // @ udc-2 C1.M=exact
    var interp = $"{new C1().Next().Ok()}"; // @ interp-1 C2.Ok=exact C1.Next=exact
    Action<C1> am = delegate (C1 c) { c.M(); }; // @ lam-4 C1.M=exact C2.M=absent
    // 12.21 lambdas, 10.7, 10.8 method groups
    Func<A, int> f1 = x => x.Cnt(); // @ lam-1 A.Cnt=exact
    Func<C1, C2> f2 = c => c.Next(); // @ lam-1 C1.Next=exact
    Action<C2> f3 = (C2 c) => c.M(); // @ lam-2 C2.M=exact C1.M=absent
    var cap = new C1();
    Action f4 = () => cap.M(); // @ lam-3 C1.M=exact C2.M=absent
    f4();
    Func<int, C1> f5 = new Host().Make; // @ mgroup-1 Host.Make(int)=listed Host.Make(string)=absent
    Maker mk = new Host().Make; // @ mgroup-1 Host.Make(int)=listed
    var dc = new Maker(new Host().Make); // @ mgroup-2 Host.Make(int)=listed Host.Make(string)=absent
    f5(1).M(); // @ dlg-1 C1.M=exact C2.M=absent
    Func<C2> f6 = MakeC2;
    f6().M(); // @ dlg-1 C2.M=exact C1.M=absent
    var host = new Host();
    host.Evt += Handler; // @ event-2 Program.Handler=listed
    host.Raise();
    // 12.22 queries
    var q1 = from c in new List<C1> { new C1() } where c.Next().Ok() select c.Next(); // @ query-1 C1.Next=exact C2.Ok=exact
    var q2 = from c in new List<C1> { new C1() } let nx = c.Next() where nx.Ok() select nx; // @ query-2 C2.Ok=exact
    var q3 = from c in new Cust<C1> { V = new C1() } where c.Next().Ok() select c; // @ query-3 Cust.Where=listed C2.Ok=exact
    q1.ToList(); q2.ToList();
    Awaits().Wait();
  }
}
