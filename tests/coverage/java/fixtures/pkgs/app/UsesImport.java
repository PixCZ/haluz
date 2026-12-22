package app;

import a.Dup;
import lib.Lib.Inner;

public class UsesImport {
  public void run() {
    new Dup().m(); // @ imp-1 a/Dup.java+Dup.m=exact app/Dup.java+Dup.m=absent
    Inner.k(); // @ imp-1 Inner.k=exact
  }
}
