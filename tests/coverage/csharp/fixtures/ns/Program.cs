using System;
using System.Collections.Generic;
using Alpha;
using Gamma = Beta.Deep;
using AlphaAlias = Alpha;
using static Util.Statics;
using static Util.Kind;

namespace Alpha {
  public class Widget { public void M() { Hit.H("Alpha.Widget.M"); } }
  public class OnlyAlpha { public void M() { Hit.H("Alpha.OnlyAlpha.M"); } }
}
namespace Beta {
  public class Widget { public void M() { Hit.H("Beta.Widget.M"); } }
  namespace Deep { }
}
namespace Beta.Deep {
  public class Tool { public void M() { Hit.H("Beta.Deep.Tool.M"); } }
  public class Widget { public void M() { Hit.H("Beta.Deep.Widget.M"); } }
}
namespace Beta {
  // 14.3: a nested/reopened namespace sees its parents' types without a using
  public class UsesParent {
    public void Run() {
      new Widget().M(); // @ nsrel-1 Beta.Widget.M=exact Alpha.Widget.M=absent
      new Deep.Tool().M(); // @ nsrel-1 Beta.Deep.Tool.M=exact
      new Alpha.OnlyAlpha().M(); // @ nsrel-1 Alpha.OnlyAlpha.M=exact
    }
  }
}
namespace Beta.Deep {
  public class UsesOuter {
    public void Run() {
      new Widget().M(); // @ nsrel-2 Beta.Deep.Widget.M=exact Beta.Widget.M=absent
    }
  }
}
namespace Delta {
  using Beta;
  public class Widget { public void M() { Hit.H("Delta.Widget.M"); } }
  public class UsesUsing {
    public void Run() {
      new Widget().M(); // @ nsdecl-1 Delta.Widget.M=exact Beta.Widget.M=absent Alpha.Widget.M=absent
    }
  }
}
namespace Util {
  public static class Statics {
    public static void Helper() { Hit.H("Util.Statics.Helper"); }
    public static void Ext(this Kind k) { Hit.H("Util.Statics.Ext"); }
  }
  public enum Kind { Red, Green }
}
static class Program {
  static void Main() {
    new OnlyAlpha().M(); // @ usingns-1 Alpha.OnlyAlpha.M=exact
    new Gamma.Tool().M(); // @ alias-1 Beta.Deep.Tool.M=exact
    new AlphaAlias.Widget().M(); // @ alias-2 Alpha.Widget.M=exact Beta.Widget.M=absent
    new Alpha.Widget().M(); // @ fqn-2 Alpha.Widget.M=exact Beta.Widget.M=absent
    new global::Beta.Widget().M(); // @ fqn-2 Beta.Widget.M=exact Alpha.Widget.M=absent
    new AlphaAlias::Widget().M(); // @ alias-3 Alpha.Widget.M=exact Beta.Widget.M=absent
    Helper(); // @ usestatic-1 Util.Statics.Helper=exact
    Red.Ext(); // @ usestatic-2 Util.Statics.Ext=exact
    new Beta.UsesParent().Run();
    new Beta.Deep.UsesOuter().Run();
    new Delta.UsesUsing().Run();
    new Alpha.SameNs().Go();
    new Beta.Widget().M(); // @ dup-1 Beta.Widget.M=exact Alpha.Widget.M=absent
    new Beta.Deep.Widget().M(); // @ dup-1 Beta.Deep.Widget.M=exact Beta.Widget.M=absent
  }
}
