package app;

import hit.Hit;

public class Helper {
  public static void h() { Hit.h("Helper.h"); }
}

class Side {
  static void s() { Hit.h("Side.s"); }
}
