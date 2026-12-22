// 7.4.2 / 14.2: a namespace's members span files; no using needed inside the same namespace.
namespace Alpha {
  public class SameNs { public void Go() { new Widget().M(); } } // @ nsmem-1 Alpha.Widget.M=exact Beta.Widget.M=absent
}
