package lib;

import hit.Hit;

public class Lib {
  public static void sf() { Hit.h("Lib.sf"); }
  public static void sg() { Hit.h("Lib.sg"); }
  public static class Inner { public static void k() { Hit.h("Inner.k"); } }
}
