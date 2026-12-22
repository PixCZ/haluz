import { h } from "./hit";
import { f, g as gee, K, arrow } from "./lib/a";
import { f as bf2 } from "./lib/b";
import Def from "./lib/a";
import * as b from "./lib/b";
import * as barrel from "./lib";
import { bf, BK, DefAgain, bns } from "./lib";
import dflt, { named, renamed } from "./dflt";
import Eq = require("./eq");
import type { Shape } from "./types";
import { Ns } from "./lib/a";
import "./hit";

class Sq implements Shape { area(): number { h("Sq.area"); return 1; } }

f(); // @ mod-named-import lib/a.ts+f=exact lib/b.ts+f=absent
gee(); // @ mod-import-alias lib/a.ts+g=exact lib/b.ts+g=absent
bf2(); // @ mod-import-alias lib/b.ts+f=exact lib/a.ts+f=absent
arrow(); // @ mod-named-import arrow=exact
new K().m(); // @ mod-import-class K.m=exact lib/b.ts+K.m=absent
new Def().dm(); // @ mod-default-import Def.dm=exact
b.f(); // @ mod-namespace-import lib/b.ts+f=exact lib/a.ts+f=absent
b.g(); // @ mod-namespace-import lib/b.ts+g=exact lib/a.ts+g=absent
new b.K().m(); // @ mod-namespace-import lib/b.ts+K.m=exact lib/a.ts+K.m=absent
barrel.f(); // @ mod-export-star lib/a.ts+f=exact lib/b.ts+f=absent
bf(); // @ mod-reexport-alias lib/b.ts+f=exact lib/a.ts+f=absent
new BK().m(); // @ mod-reexport-alias lib/b.ts+K.m=exact lib/a.ts+K.m=absent
new DefAgain().dm(); // @ mod-reexport-default Def.dm=exact
bns.g(); // @ mod-export-namespace lib/b.ts+g=exact lib/a.ts+g=absent
dflt(); // @ mod-default-function dflt=listed
named(); // @ mod-export-clause-alias dflt.named=listed
renamed(); // @ mod-export-clause-alias named=listed
new Eq().m(); // @ mod-export-equals Eq.m=exact
Ns.inner(); // @ mod-exported-namespace Ns.inner=exact
new Sq().area(); // @ mod-type-import Sq.area=exact
function localShadow(f: Sq): void {
  f.area(); // @ mod-import-shadow Sq.area=exact lib/a.ts+f=absent
}
localShadow(new Sq());
async function dyn(): Promise<void> {
  const m = await import("./lib/a");
  m.f(); // @ mod-dynamic-import lib/a.ts+f=exact lib/b.ts+f=absent
  (await import("./lib/b")).g(); // @ mod-dynamic-import lib/b.ts+g=exact lib/a.ts+g=absent
}
dyn();
function neverCalled(): void {
  gfn(); // @ mod-script-global gfn=exact
  new GC().gm(); // @ mod-script-global GC.gm=exact
}
