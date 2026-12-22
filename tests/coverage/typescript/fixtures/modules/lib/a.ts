import { h } from "../hit";

export function f(): void { h("lib.a.f"); }
export function g(): void { h("lib.a.g"); }
export const arrow = (): void => { h("lib.a.arrow"); };
export class K { m(): void { h("K.m"); } }
export default class Def { dm(): void { h("Def.dm"); } }
export function unexported(): void { h("lib.a.unexported"); }
export namespace Ns { export function inner(): void { h("Ns.inner"); } }
