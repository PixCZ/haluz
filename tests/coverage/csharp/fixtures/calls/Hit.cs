// Prints which body ran and from which call site, for check.py.
using System.Diagnostics;

public static class Hit {
  /// Frame 0 is the body that called H, frame 1 its call site.
  public static void H(string id) {
    var f = new StackTrace(1, true).GetFrame(1);
    System.Console.WriteLine("HIT " + id + " " + f.GetFileName() + ":" + f.GetFileLineNumber());
  }
}
