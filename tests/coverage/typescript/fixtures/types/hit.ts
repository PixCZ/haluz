// Prints which body ran and from which call site, for check.py (tsc source maps give the .ts line).
export function h(id: string): void {
  // stack: [0] Error, [1] h, [2] the body, [3] its call site
  const st = (new Error().stack ?? "").split("\n");
  const m = /\(?([^()\s]+):(\d+):\d+\)?$/.exec(st[3] ?? "");
  console.log("HIT " + id + " " + (m ? m[1] + ":" + m[2] : "?"));
}

// A value of any type whose every property, call and construction yields another ghost: lets a
// fixture type-check and execute lines whose bodies must not run (rows on them are compile-only).
export function ghost<T>(): T {
  const p: any = new Proxy(function () {}, { get: () => p, apply: () => p, construct: () => p });
  return p;
}
