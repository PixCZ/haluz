import hit.Hit;

public class Main {
  public static void main(String[] args) {
    new a.Dup().m(); // @ dup-1 a/Dup.java+Dup.m=exact b/Dup.java+Dup.m=absent
    new app.UsesPkg().run();
    new app.UsesImport().run();
    new app.UsesDemand().run();
    new app.UsesStatic().run();
    new app.UsesStaticDemand().run();
    Local.ls(); // @ unnamed-1 Local.ls=exact
  }
}

class Local {
  static void ls() { Hit.h("Local.ls"); }
}
