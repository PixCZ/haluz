package app;

import static lib.Lib.sf;
import static lib.Lib.sg;

import hit.Hit;

public class UsesStatic {
  static void sf(int x) { Hit.h("UsesStatic.sf"); }
  public void run() {
    sf(1); // @ imp-3 UsesStatic.sf=exact Lib.sf=absent
    sg(); // @ imp-3 Lib.sg=exact
  }
}
