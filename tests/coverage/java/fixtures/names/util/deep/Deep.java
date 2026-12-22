package util.deep;

import hit.Hit;

public class Deep {
  public static void g() { Hit.h("Deep.g"); }
  public static class Nest { public static void k() { Hit.h("Nest.k"); } }
}
