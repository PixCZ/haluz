// Prints which body ran and from which call site, for check.py.
package hit;

public final class Hit {
  private Hit() {}

  /** Frame 0 is h, 1 the body that called it, 2 its call site. */
  public static void h(String id) {
    StackWalker.getInstance(StackWalker.Option.RETAIN_CLASS_REFERENCE).walk(s -> {
      StackWalker.StackFrame f = s.skip(2).findFirst().orElseThrow();
      String pkg = f.getDeclaringClass().getPackageName();
      String file = (pkg.isEmpty() ? "" : pkg.replace('.', '/') + "/") + f.getFileName();
      System.out.println("HIT " + id + " " + file + ":" + f.getLineNumber());
      return null;
    });
  }
}
