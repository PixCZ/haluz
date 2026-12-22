package app;

import b.*;

public class UsesDemand {
  public void run() {
    new Dup().m(); // @ imp-2 app/Dup.java+Dup.m=exact b/Dup.java+Dup.m=absent
    new Only().om(); // @ imp-2 Only.om=exact
  }
}
