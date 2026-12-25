//! What the rules know of ECMAScript's and TypeScript's own library: how a value held in a
//! collection, a promise or an iterator comes out of it.

use std::rc::Rc;

use super::text::Member;
use super::{At, Sig, Ts, Ty, boxed, ident, named, union};
use crate::ir::{CallSite, PrimitiveType};

/// Types that stand for their first argument: `await` is not kept in an expression, so a
/// promise is what it gives.
/// `Partial` and `NonNullable` keep every member's declaration (tsc lists such a call among the
/// member's references), so a member read through one is the argument's.
const SAME: [&str; 10] = [
    "Promise",
    "PromiseLike",
    "Awaited",
    "Readonly",
    "Required",
    "NoInfer",
    "ThisType",
    "Partial",
    "NonNullable",
    "Ref",
];
/// Types that keep some of their first argument's members or parts: which, only an evaluation
/// tells (`Omit<A, 'save'> & { save(): B }` has the other `save`).
const COMPUTED: [&str; 4] = ["Pick", "Omit", "Extract", "Exclude"];
const MAPS: [&str; 3] = ["Map", "WeakMap", "ReadonlyMap"];
const ITERABLES: [&str; 13] = [
    "Set",
    "WeakSet",
    "ReadonlySet",
    "Iterable",
    "Iterator",
    "IterableIterator",
    "IteratorObject",
    "Generator",
    "AsyncIterable",
    "AsyncIterator",
    "AsyncIterableIterator",
    "AsyncGenerator",
    "ArrayLike",
];

/// Whether a type of this name is the library's unless the repository declares a class so named.
pub(super) fn is_type(name: &str) -> bool {
    SAME[..9].contains(&name)
        || COMPUTED.contains(&name)
        || MAPS.contains(&name)
        || ITERABLES.contains(&name)
        || matches!(
            name,
            "Array"
                | "ReadonlyArray"
                | "Record"
                | "ReturnType"
                | "InstanceType"
                | "Parameters"
                | "ConstructorParameters"
                | "String"
                | "Number"
                | "Boolean"
                | "Function"
                | "Object"
                | "Date"
                | "RegExp"
                | "Error"
                | "WeakRef"
                | "this"
        )
}

pub(super) fn is_value(name: &str) -> bool {
    matches!(
        name,
        "Object"
            | "Array"
            | "Promise"
            | "Map"
            | "Set"
            | "JSON"
            | "Math"
            | "Reflect"
            | "structuredClone"
            | "String"
            | "Number"
            | "Boolean"
            | "Symbol"
            | "Date"
            | "undefined"
            | "console"
            | "require"
    )
}

/// The globals of browsers, Node, Deno and Bun, and of the common test runners.
pub(super) fn is_global(name: &str) -> bool {
    is_value(name)
        || matches!(
            name,
            "window"
                | "document"
                | "globalThis"
                | "self"
                | "localStorage"
                | "sessionStorage"
                | "indexedDB"
                | "navigator"
                | "location"
                | "history"
                | "screen"
                | "crypto"
                | "performance"
                | "caches"
                | "process"
                | "Buffer"
                | "Deno"
                | "Bun"
                | "Intl"
                | "BigInt"
                | "Atomics"
                | "WebAssembly"
                | "URL"
                | "AbortSignal"
                | "Response"
                | "jest"
                | "vi"
                | "expect"
                | "describe"
                | "it"
                | "test"
                | "cy"
                | "Cypress"
        )
}

/// The packages whose hooks are React's.
pub(super) fn is_react(spec: &str) -> bool {
    matches!(spec, "react" | "preact/hooks" | "preact/compat")
}

pub(super) fn iterable(n: &str) -> bool {
    ITERABLES.contains(&n)
}

/// Methods and fields every array has itself: any other member read off an array is read off
/// its elements (the extractor drops `[i]` and the callback of `map(x => x.f)`).
pub(in crate::resolve) fn array_own(name: &str) -> bool {
    matches!(
        name,
        "at" | "concat"
            | "copyWithin"
            | "entries"
            | "every"
            | "fill"
            | "filter"
            | "find"
            | "findIndex"
            | "findLast"
            | "findLastIndex"
            | "flat"
            | "flatMap"
            | "forEach"
            | "includes"
            | "indexOf"
            | "join"
            | "keys"
            | "lastIndexOf"
            | "length"
            | "map"
            | "pop"
            | "push"
            | "reduce"
            | "reduceRight"
            | "reverse"
            | "shift"
            | "slice"
            | "some"
            | "sort"
            | "splice"
            | "toReversed"
            | "toSorted"
            | "toSpliced"
            | "unshift"
            | "values"
            | "with"
    )
}

/// The interface whose members a library type has.
pub(super) fn boxed_name(n: &str) -> &str {
    match n {
        "string" => "String",
        "number" => "Number",
        "boolean" => "Boolean",
        n => n,
    }
}

pub(super) fn literal(p: PrimitiveType) -> Ty {
    match p {
        PrimitiveType::Int | PrimitiveType::Long | PrimitiveType::Float | PrimitiveType::Double => {
            named("number")
        }
        PrimitiveType::String | PrimitiveType::Char => named("string"),
        PrimitiveType::Bool => named("boolean"),
        PrimitiveType::Null => Ty::Nil,
    }
}

pub(super) fn field(n: &str, args: &[Ty], name: &str) -> Option<Ty> {
    match (n, name) {
        ("string", "length") => Some(named("number")),
        ("Error", "message" | "name" | "stack") => Some(named("string")),
        (_, "size") if MAPS.contains(&n) || iterable(n) => Some(named("number")),
        // `it.next().value`.
        ("IteratorResult", "value") => args.first().cloned(),
        _ => None,
    }
}

/// What iterating a library type gives.
pub(super) fn element(n: &str, args: &[Ty]) -> Option<Ty> {
    match args {
        [k, v] if MAPS.contains(&n) => Some(Ty::Tuple(vec![k.clone(), v.clone()])),
        [_, v] if n == "Record" => Some(v.clone()),
        [e, ..] if iterable(n) => Some(e.clone()),
        [] if iterable(n) || MAPS.contains(&n) => Some(Ty::Any),
        _ => None,
    }
}

impl<'a> Ts<'a> {
    /// A type name the repository does not declare.
    pub(super) fn library(&mut self, name: &str, args: Vec<Ty>, at: At) -> Ty {
        let first = args.first().cloned();
        match (name, first) {
            ("Array" | "ReadonlyArray", t) => boxed(t.unwrap_or(Ty::Any)),
            ("this", _) => self.this(at).map_or(Ty::Any, |t| t.0),
            ("String", _) => named("string"),
            ("Number", _) => named("number"),
            ("Boolean", _) => named("boolean"),
            ("WeakRef", Some(t)) => Ty::Lib("WeakRef".into(), vec![t]),
            ("ReturnType", Some(t)) => self.result(&t, None, None),
            ("InstanceType", Some(t)) => self.instance(&t),
            (n, t) if SAME.contains(&n) => t.unwrap_or(Ty::Any),
            (n, Some(t)) if COMPUTED.contains(&n) => Ty::Computed(vec![t]),
            (n, _) if is_type(n) => Ty::Lib(n.into(), args),
            // A React component: a function of its props.
            ("React.FC" | "FC" | "React.FunctionComponent" | "FunctionComponent", Some(t)) => {
                Ty::Sig(Rc::new(Sig {
                    params: vec![t],
                    rest: false,
                    ret: Ty::Any,
                    ctor: false,
                }))
            }
            (n, _) if n.starts_with(ident) && !n.starts_with("typeof") => self.foreign(n, at),
            _ => Ty::Any,
        }
    }

    /// The result of a library method; `site`: its file and call.
    pub(super) fn lib_call(
        &mut self,
        t: &Ty,
        method: &str,
        site: Option<(usize, &'a CallSite)>,
    ) -> Option<Ty> {
        let arg = |s: &mut Self, i: usize| -> Ty { site.map_or(Ty::Any, |(f, c)| s.arg(f, c, i)) };
        let iter = |t: Ty| Ty::Lib("Iterator".into(), vec![t]);
        let pair = |a: Ty, b: Ty| Ty::Tuple(vec![a, b]);
        // Of a promise (its value), `then` gives what the callback does, or the value.
        if matches!(method, "then" | "catch" | "finally") {
            let f = arg(self, 0);
            let r = match method {
                "then" => self.result(&f, None, None),
                _ => t.clone(),
            };
            return Some(r);
        }
        Some(match t {
            Ty::Module(_, spec) if is_react(spec) => self.react(method, site)?,
            Ty::Fun(..) | Ty::Sig(_) if method == "bind" => t.clone(),
            Ty::Fun(..) | Ty::Sig(_) if matches!(method, "call" | "apply") => {
                self.result(t, None, None)
            }
            Ty::Tuple(v) => {
                let all = boxed(union(v.clone()));
                self.lib_call(&all, method, site)?
            }
            Ty::Array(e) => match method {
                "at" | "pop" | "shift" | "find" | "findLast" => (**e).clone(),
                "filter" | "slice" | "concat" | "reverse" | "sort" | "splice" | "toSorted"
                | "toReversed" | "toSpliced" | "with" | "fill" | "copyWithin" => t.clone(),
                "map" => {
                    let f = arg(self, 0);
                    boxed(self.result(&f, None, None))
                }
                "flatMap" => {
                    let f = arg(self, 0);
                    let r = self.result(&f, None, None);
                    boxed(self.element(&r))
                }
                "flat" => boxed(self.element(e)),
                "values" => iter((**e).clone()),
                "entries" => iter(pair(named("number"), (**e).clone())),
                "reduce" | "reduceRight" => match site.and_then(|c| c.1.type_args.first()) {
                    Some(t) => {
                        let (f, c) = site?;
                        let byte = c.byte_offset;
                        self.written(t, At::new(f, byte))
                    }
                    None if site.is_some_and(|c| c.1.args.len() > 1) => arg(self, 1),
                    None => (**e).clone(),
                },
                "join" => named("string"),
                m if array_own(m) => return None,
                // `xs[i].m()`.
                m => {
                    let m = self.member(e, m)?;
                    self.result(&m.ty, site, Some(e))
                }
            },
            Ty::Lib(n, args) => match (&**n, method, &args[..]) {
                (n, "get", [_, v]) if MAPS.contains(&n) => v.clone(),
                (n, "values", [_, v]) if MAPS.contains(&n) => iter(v.clone()),
                (n, "keys", [k, _]) if MAPS.contains(&n) => iter(k.clone()),
                (n, "entries", [k, v]) if MAPS.contains(&n) => iter(pair(k.clone(), v.clone())),
                (n, "set", _) if MAPS.contains(&n) => t.clone(),
                ("Set" | "ReadonlySet", "values" | "keys", [e]) => iter(e.clone()),
                ("Set" | "WeakSet", "add", _) => t.clone(),
                ("WeakRef", "deref", [e]) => e.clone(),
                (n, "next", [e, ..]) if iterable(n) => {
                    Ty::Lib("IteratorResult".into(), vec![e.clone()])
                }
                (n, "toArray", [e, ..]) if iterable(n) => boxed(e.clone()),
                ("string", "split", _) => boxed(named("string")),
                ("string" | "number" | "typeof JSON", _, _) if method != "parse" => named("string"),
                ("typeof Math", _, _) | ("typeof Date", "now" | "parse" | "UTC", _) => {
                    named("number")
                }
                ("typeof Object", "values", _) => {
                    let o = arg(self, 0);
                    let e = self.element(&o);
                    boxed(if e == o { Ty::Any } else { e })
                }
                ("typeof Object", "entries", _) => {
                    let o = arg(self, 0);
                    let e = self.element(&o);
                    boxed(pair(named("string"), if e == o { Ty::Any } else { e }))
                }
                ("typeof Object", "freeze" | "seal" | "assign", _) => arg(self, 0),
                ("typeof Array", "from" | "of", _) => {
                    let o = arg(self, 0);
                    let made = arg(self, 1);
                    match self.result(&made, None, None) {
                        Ty::Any
                            if site.is_some_and(|(_, c)| method == "from" && c.args.len() > 1) =>
                        {
                            boxed(Ty::Any)
                        }
                        Ty::Any => boxed(self.element(&o)),
                        r => boxed(r),
                    }
                }
                ("typeof Promise", "resolve" | "all" | "allSettled", _) => arg(self, 0),
                ("typeof Promise", "race" | "any", _) => {
                    let o = arg(self, 0);
                    self.element(&o)
                }
                _ => return None,
            },
            _ => return None,
        })
    }

    /// What React's hooks give, by the types `@types/react` declares.
    pub(super) fn react(&mut self, hook: &str, site: Option<(usize, &'a CallSite)>) -> Option<Ty> {
        let (f, c) = site?;
        let byte = c.byte_offset;
        let of = match c.type_args.first() {
            Some(t) => self.written(t, At::new(f, byte)),
            None => match self.arg(f, c, 0) {
                // `useRef(null)` in JavaScript: assigned later.
                Ty::Nil => Ty::Any,
                t => t,
            },
        };
        let made = |s: &mut Self| match c.type_args.is_empty() {
            true => match s.result(&of, None, None) {
                Ty::Any if hook == "useState" => of.clone(),
                t => t,
            },
            false => of.clone(),
        };
        Some(match hook {
            "useRef" | "createRef" => Ty::Obj(Rc::new(vec![Member {
                name: "current".to_string(),
                ty: of,
                optional: false,
            }])),
            "useState" => Ty::Tuple(vec![made(self), Ty::Any]),
            "useMemo" => made(self),
            "useCallback" => of,
            _ => return None,
        })
    }

    /// Parameter `i` of the function a library method takes as argument `arg`.
    pub(super) fn lib_param(
        &mut self,
        t: &Ty,
        method: &str,
        arg: usize,
        i: usize,
        site: Option<(usize, &'a CallSite)>,
    ) -> Option<Ty> {
        if matches!(method, "then" | "subscribe" | "finally") && arg == 0 && i == 0 {
            return Some(t.clone());
        }
        match t {
            Ty::Array(_) | Ty::Tuple(_) => {
                let e = self.element(t);
                match (method, arg, i) {
                    ("reduce" | "reduceRight", 0, 0) => self.lib_call(t, method, site),
                    ("reduce" | "reduceRight", 0, 1) => Some(e),
                    ("sort" | "toSorted", 0, 0 | 1) => Some(e),
                    (
                        "map" | "filter" | "forEach" | "some" | "every" | "find" | "findIndex"
                        | "findLast" | "findLastIndex" | "flatMap",
                        0,
                        0,
                    ) => Some(e),
                    (_, 0, 2) => Some(t.clone()),
                    _ => None,
                }
            }
            Ty::Lib(n, args) if method == "forEach" && arg == 0 => match (&args[..], i) {
                ([_, v], 0) if MAPS.contains(&&**n) => Some(v.clone()),
                ([k, _], 1) if MAPS.contains(&&**n) => Some(k.clone()),
                ([e, ..], 0 | 1) if iterable(n) => Some(e.clone()),
                _ => None,
            },
            Ty::Lib(n, _) if &**n == "typeof Array" && method == "from" && (arg, i) == (1, 0) => {
                let (f, c) = site?;
                let o = self.arg(f, c, 0);
                Some(self.element(&o))
            }
            // A literal array reads as what it holds (`[new A()].forEach(a => ..)`).
            Ty::Inst(..) | Ty::Union(_) if arg == 0 && i == 0 && array_own(method) => {
                Some(t.clone())
            }
            _ => None,
        }
    }
}
