using System;
using System.Collections.Generic;

public class C1 { public void M() { Hit.H("C1.M"); } }
public class C2 { public void M() { Hit.H("C2.M"); } }
public record Person(C1 First, C2 Second);
public record Emp(C1 First, C2 Second, C1 Boss) : Person(First, Second);
public readonly record struct Pair(C1 Left, C2 Right);
public class PC(C1 c, C2 d) {
  public void Go() { c.M(); } // @ primary-1 C1.M=exact C2.M=absent
  public C2 D => d;
}
public class Init { public C1 Inner { get; init; } }
public interface IMake<T> { static abstract T Create(); }
public class Maker : IMake<Maker> {
  public static Maker Create() { Hit.H("Maker.Create"); return new Maker(); }
  public void Ping() { Hit.H("Maker.Ping"); }
}
public class Target { public int Count; }
public static class ExtBlock {
  extension(Target t) {
    public void Bump() { Hit.H("ExtBlock.Bump"); }
  }
}
static class Program {
  static T Build<T>() where T : IMake<T> { return T.Create(); } // @ sabs-1 IMake.Create=exact Maker.Create=hierarchy
  static void Main() {
    var p = new Person(new C1(), new C2());
    p.First.M(); // @ record-1 C1.M=exact C2.M=absent
    p.Second.M(); // @ record-1 C2.M=exact C1.M=absent
    var q = p with { First = new C1() };
    q.First.M(); // @ record-2 C1.M=exact C2.M=absent
    var (f, s) = p;
    f.M(); // @ record-3 C1.M=exact C2.M=absent
    s.M(); // @ record-3 C2.M=exact C1.M=absent
    var e = new Emp(new C1(), new C2(), new C1());
    e.Boss.M(); // @ record-4 C1.M=exact
    e.Second.M(); // @ record-4 C2.M=exact C1.M=absent
    var pr = new Pair(new C1(), new C2());
    pr.Right.M(); // @ recstruct-1 C2.M=exact C1.M=absent
    var pc = new PC(new C1(), new C2());
    pc.Go();
    pc.D.M(); // @ primary-2 C2.M=exact C1.M=absent
    var ini = new Init { Inner = new C1() };
    ini.Inner.M(); // @ init-1 C1.M=exact C2.M=absent
    C1 t = new();
    t.M(); // @ newt-1 C1.M=exact C2.M=absent
    List<C2> cl = [new C2()];
    cl[0].M(); // @ collexpr-1 C2.M=exact C1.M=absent
    Build<Maker>().Ping(); // @ sabs-2 Maker.Ping=exact
    new Target().Bump(); // @ extblock-1 ExtBlock.Bump=exact
    new Fs.Fx().M(); // @ fscoped-1 Fs.Fx.M=exact
    new Gx().M(); // @ globalusing-1 Fs.Gx.M=exact
  }
}
