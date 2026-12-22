import { h } from "./hit";

export default function (): void { h("dflt"); }
export const named = (): void => { h("dflt.named"); };
export { named as renamed };
