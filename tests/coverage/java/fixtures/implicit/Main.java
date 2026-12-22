import hit.Hit;

// 8.1.8 implicitly declared class: top-level methods and fields, no class declaration
String name = "x";
Helper h = new Helper();

class Helper {
  void hm() { Hit.h("Helper.hm"); }
}

void helper() { Hit.h("Main.helper"); }

void main() {
  helper(); // @ implicit-1 Main.helper=exact
  this.helper(); // @ implicit-1 Main.helper=exact
  h.hm(); // @ implicit-2 Helper.hm=exact
}
