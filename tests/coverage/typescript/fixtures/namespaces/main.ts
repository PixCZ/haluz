import { h } from "./hit";
import { Target } from "./aug";

namespace Validation {
  export interface Validator { ok(s: string): boolean; }
  export class Letters implements Validator { ok(s: string): boolean { h("Letters.ok"); return true; } }
  export function check(v: Validator): void { v.ok("x"); } // @ ns-member-call Validator.ok=exact Letters.ok=hierarchy
  function hidden(): void { h("Validation.hidden"); }
  export function useHidden(): void { hidden(); } // @ ns-private-member Validation.hidden=exact
  export namespace Inner { export function deep(): void { h("Inner.deep"); } }
}
Validation.check(new Validation.Letters()); // @ ns-qualified-call Validation.check=exact
Validation.Inner.deep(); // @ ns-nested Inner.deep=exact
new Validation.Letters().ok("s"); // @ ns-qualified-class Letters.ok=exact
import Deep = Validation.Inner;
Deep.deep(); // @ ns-import-alias Inner.deep=exact
import Check = Validation.check;
Check(new Validation.Letters()); // @ ns-import-alias Validation.check=exact

// namespace merged across declarations
namespace Merge { export function one(): void { h("Merge.one"); } }
namespace Merge { export function two(): void { h("Merge.two"); one(); } } // @ ns-merge-namespaces Merge.one=exact
Merge.one(); // @ ns-merge-namespaces Merge.one=exact
Merge.two(); // @ ns-merge-namespaces Merge.two=exact

// namespace merged with class, function, enum
class Album { label(): void { h("Album.label"); } }
namespace Album { export function build(): Album { h("Album.build"); return new Album(); } export class Track { play(): void { h("Track.play"); } } }
Album.build().label(); // @ ns-merge-class Album.build=exact Album.label=exact
new Album.Track().play(); // @ ns-merge-class Track.play=exact
function buildLabel(): string { h("buildLabel"); return ""; }
namespace buildLabel { export function suffix(): void { h("buildLabel.suffix"); } }
buildLabel(); // @ ns-merge-function buildLabel=exact
buildLabel.suffix(); // @ ns-merge-function buildLabel.suffix=exact
enum Color { Red, Green } // @ enum-member Color.Red=def
namespace Color { export function parse(s: string): Color { h("Color.parse"); return Color.Red; } }
Color.parse("x"); // @ ns-merge-enum Color.parse=exact
const r = Color.Red;

// interface merging and module augmentation
interface Merged { first(): void; }
interface Merged { second(): void; }
const mg: Merged = { first() { h("Merged.first"); }, second() { h("Merged.second"); } };
mg.first(); // @ merge-interfaces Merged.first=exact
mg.second(); // @ merge-interfaces Merged.second=exact
interface Merged { third?(): void; }
class Mc { own(): void { h("Mc.own"); } }
interface Mc { added(): void; }
Mc.prototype.added = function () { h("Mc.added"); };
const mc = new Mc();
mc.own(); // @ merge-class-interface Mc.own=exact
mc.added(); // @ merge-class-interface Mc.added=exact

declare module "./aug" {
  interface Target { extra(): void; }
}
Target.prototype.extra = function () { h("Target.extra"); };
new Target().extra(); // @ merge-module-augmentation Target.extra=exact
new Target().base(); // @ merge-module-augmentation Target.base=exact

declare global {
  interface String { shout(): void; }
}
String.prototype.shout = function () { h("String.shout"); };
"x".shout(); // @ merge-global-augmentation String.shout=exact

// enums
enum Dir { Up = 1, Down } // @ enum-member Dir.Up=def
enum Str { A = "a", B = "b" } // @ enum-string Str.A=def
const enum CE { X = 1 } // @ enum-const CE.X=def
const dn = Dir.Up;
const sa = Str.A;
const ce = CE.X;
declare enum Amb { Q } // @ enum-ambient Amb.Q=def
function dirName(d: Dir): string { return Dir[d]; }
dirName(Dir.Down); // @ enum-use dirName=exact Dir.Down=exact
const dnUp = Dir.Up; // @ enum-use Dir.Up=exact
const toStr = Str.A.toString();
type DirKeys = keyof typeof Dir;
const ek: DirKeys = "Up";

// the merged-namespace function can call exported members unqualified
namespace Outer { export function a(): void { h("Outer.a"); } export namespace In { export function b(): void { a(); } } } // @ ns-outer-scope Outer.a=exact
Outer.In.b(); // @ ns-nested Outer.In.b=listed
