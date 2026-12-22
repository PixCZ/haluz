package app;

import static lib.Lib.*;

import hit.Hit;

public class UsesStaticDemand {
  static void sg(int x) { Hit.h("UsesStaticDemand.sg"); }
  public void run() {
    sf(); // @ imp-4 Lib.sf=exact
    sg(2); // @ imp-4 UsesStaticDemand.sg=exact Lib.sg=absent
  }
}
