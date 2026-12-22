package app;

public class UsesPkg {
  public void run() {
    Helper.h(); // @ pkg-1 Helper.h=exact
    Side.s(); // @ cu-1 Side.s=exact top-1 Side.s=exact
    new Dup().m(); // @ dup-2 app/Dup.java+Dup.m=exact a/Dup.java+Dup.m=absent b/Dup.java+Dup.m=absent
  }
}
