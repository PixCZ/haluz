//! How `impact` labels each kind of change and whether it marks the callers `[breaking]`, per
//! language: a table of change kinds rendered for each language with the outcome the language's
//! semantics give, and the known limits of a tool without type checking.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::cloned_ref_to_slice_refs
)]

use std::fs;
use std::path::{Path, PathBuf};

use haluz::impact::{ImpactResult, TargetImpact};

/// One language's syntax as templates: `{M}` members, `{T}` top-level items, `{D}` Pascal's
/// interface declarations, `{F}` fields. An empty template: the change does not apply.
#[derive(Clone, Copy)]
struct Lang {
    name: &'static str,
    cart: (&'static str, &'static str),
    /// A method: `{mods}`, `{name}`, `{params}`, `{ret}`, `{v}` (its returned value).
    meth: &'static str,
    /// Pascal: the method's declaration in its class.
    iface: &'static str,
    /// The receiver parameter written first (`self`).
    self_p: &'static str,
    mods: &'static str,
    p: &'static str,
    popt: &'static str,
    pvar: &'static str,
    sep: &'static str,
    int: &'static str,
    long: &'static str,
    /// A trailing comma after the last parameter of a list laid out one per line.
    ws_comma: bool,
    /// A comment-only line in a method body.
    cmt: &'static str,
    shop: (&'static str, &'static str),
    call: &'static str,
    named: &'static str,
    narrow: (&'static str, &'static str),
    widen: (&'static str, &'static str),
    stat: &'static str,
    /// A whole `Cart` file with a constructor taking `{params}`.
    ctor: &'static str,
    ctor_call: &'static str,
    ctor_target: &'static str,
    field: &'static str,
    field_in: &'static str,
    field_use: &'static str,
    konst: &'static str,
    konst_in: &'static str,
    konst_use: &'static str,
    konst_target: &'static str,
    owner: &'static str,
    extra: &'static [(&'static str, &'static str)],
}

const JAVA: Lang = Lang {
    name: "java",
    cart: ("Cart.java", "public class Cart {\n{F}{M}}\n"),
    meth: "    {mods}{ret} {name}({params}) {\n        return {v};\n    }\n",
    iface: "",
    self_p: "",
    mods: "public ",
    p: "{t} {n}",
    popt: "",
    pvar: "{t}... {n}",
    sep: ", ",
    int: "int",
    long: "long",
    ws_comma: false,
    cmt: "        // note\n",
    shop: (
        "Shop.java",
        "public class Shop {\n    void run(Cart c) {\n        {call};\n    }\n}\n",
    ),
    call: "c.{name}({args})",
    named: "",
    narrow: ("public ", "private "),
    widen: ("", "public "),
    stat: "public static ",
    ctor: "public class Cart {\n    public Cart({params}) {\n    }\n}\n",
    ctor_call: "new Cart({args})",
    ctor_target: "Cart.Cart",
    field: "    public {t} {n} = {v};\n",
    field_in: "{F}",
    field_use: "int x = c.{n}",
    konst: "    public static final int MAX = {v};\n",
    konst_in: "{F}",
    konst_use: "int y = Cart.MAX",
    konst_target: "Cart.MAX",
    owner: "Cart",
    extra: &[],
};

const CSHARP: Lang = Lang {
    name: "csharp",
    cart: ("Cart.cs", "public class Cart\n{\n{F}{M}}\n"),
    meth: "    {mods}{ret} {name}({params})\n    {\n        return {v};\n    }\n",
    popt: "{t} {n} = 0",
    pvar: "params {t}[] {n}",
    shop: (
        "Shop.cs",
        "public class Shop\n{\n    public void Run(Cart c)\n    {\n        {call};\n    }\n}\n",
    ),
    named: "{n}: 1",
    widen: ("internal ", "public "),
    ctor: "public class Cart\n{\n    public Cart({params})\n    {\n    }\n}\n",
    field_use: "var x = c.{n}",
    konst: "    public const int MAX = {v};\n",
    konst_use: "var y = Cart.MAX",
    ..JAVA
};

const TS: Lang = Lang {
    name: "typescript",
    cart: ("cart.ts", "{T}export class Cart {\n{F}{M}}\n"),
    meth: "    {mods}{name}({params}): {ret} {\n        return {v};\n    }\n",
    p: "{n}: {t}",
    popt: "{n}: {t} = 0",
    pvar: "...{n}: {t}[]",
    int: "number",
    long: "string",
    ws_comma: true,
    shop: (
        "shop.ts",
        "import { Cart, MAX } from \"./cart\";\n\nexport function run(c: Cart): void {\n    {call};\n}\n",
    ),
    narrow: ("public ", "private "),
    widen: ("protected ", "public "),
    ctor: "export class Cart {\n    constructor({params}) {\n    }\n}\n",
    ctor_target: "Cart.constructor",
    field: "    public {n}: {t} = {v};\n",
    field_use: "const x = c.{n}",
    konst: "export const MAX = {v};\n",
    konst_in: "{T}",
    konst_use: "const y = MAX",
    konst_target: "MAX",
    ..JAVA
};

const JS: Lang = Lang {
    name: "javascript",
    cart: ("cart.js", "{T}export class Cart {\n{F}{M}}\n"),
    meth: "    {mods}{name}({params}) {\n        return {v};\n    }\n",
    mods: "",
    p: "{n}",
    popt: "{n} = 0",
    pvar: "...{n}",
    int: "",
    long: "",
    shop: (
        "shop.js",
        "import { Cart, MAX } from \"./cart.js\";\n\nexport function run() {\n    const c = new Cart(1);\n    {call};\n}\n",
    ),
    narrow: ("", ""),
    widen: ("", ""),
    stat: "static ",
    field: "    {n} = {v};\n",
    ..TS
};

const PY: Lang = Lang {
    name: "python",
    cart: ("cart.py", "{T}class Cart:\n{F}{M}"),
    meth: "    def {name}({params}) -> {ret}:\n        return {v}\n",
    self_p: "self",
    mods: "",
    p: "{n}: {t}",
    popt: "{n}: {t} = 0",
    pvar: "*{n}: {t}",
    int: "int",
    long: "str",
    ws_comma: true,
    cmt: "        # note\n",
    shop: (
        "shop.py",
        "from cart import *\n\n\ndef run(c: Cart) -> None:\n    {call}\n",
    ),
    named: "{n}=1",
    narrow: ("", ""),
    widen: ("", ""),
    stat: "",
    ctor: "class Cart:\n    def __init__(self, {params}):\n        pass\n",
    ctor_call: "Cart({args})",
    ctor_target: "Cart.__init__",
    field: "    {n}: {t} = {v}\n",
    field_use: "x = c.{n}",
    konst: "MAX = {v}\n",
    konst_in: "{T}",
    konst_use: "y = MAX",
    konst_target: "MAX",
    ..JAVA
};

const GO: Lang = Lang {
    name: "go",
    cart: (
        "cart.go",
        "package shop\n\n{T}type Cart struct {\n{F}}\n\n{M}",
    ),
    meth: "func (c *Cart) {name}({params}) {ret} {\n\treturn {v}\n}\n\n",
    mods: "",
    p: "{n} {t}",
    popt: "",
    pvar: "{n} ...{t}",
    int: "int",
    long: "int64",
    ws_comma: true,
    cmt: "\t// note\n",
    shop: (
        "shop.go",
        "package shop\n\nfunc run(c *Cart) {\n\t{call}\n}\n",
    ),
    narrow: ("", ""),
    widen: ("", ""),
    stat: "",
    ctor: "",
    field: "\t{n} {t}\n",
    field_use: "_ = c.{n}",
    konst: "const MAX = {v}\n\n",
    konst_in: "{T}",
    konst_use: "_ = MAX",
    konst_target: "MAX",
    ..JAVA
};

const RUST: Lang = Lang {
    name: "rust",
    cart: (
        "src/cart.rs",
        "{T}pub struct Cart {\n{F}}\n\nimpl Cart {\n{M}}\n",
    ),
    meth: "    {mods}fn {name}({params}) -> {ret} {\n        {v}\n    }\n",
    self_p: "&self",
    mods: "pub ",
    p: "{n}: {t}",
    popt: "",
    pvar: "",
    int: "i32",
    long: "i64",
    ws_comma: true,
    shop: (
        "src/shop.rs",
        "use crate::cart::*;\n\npub fn run(c: &Cart) {\n    {call};\n}\n",
    ),
    narrow: ("pub ", ""),
    widen: ("pub(crate) ", "pub "),
    stat: "",
    ctor: "",
    field: "    pub {n}: {t},\n",
    field_use: "let _x = c.{n}",
    konst: "pub const MAX: i32 = {v};\n\n",
    konst_in: "{T}",
    konst_use: "let _y = MAX",
    konst_target: "MAX",
    extra: &[("src/lib.rs", "pub mod cart;\npub mod shop;\n")],
    ..JAVA
};

const KOTLIN: Lang = Lang {
    name: "kotlin",
    cart: ("Cart.kt", "{T}class Cart {\n{F}{M}}\n"),
    meth: "    {mods}fun {name}({params}): {ret} {\n        return {v}\n    }\n",
    mods: "",
    p: "{n}: {t}",
    popt: "{n}: {t} = 0",
    pvar: "vararg {n}: {t}",
    int: "Int",
    long: "Long",
    ws_comma: true,
    shop: ("Shop.kt", "fun run(c: Cart) {\n    {call}\n}\n"),
    named: "{n} = 1",
    narrow: ("", "private "),
    widen: ("protected ", "public "),
    stat: "",
    ctor: "class Cart({params}) {\n}\n",
    ctor_call: "Cart({args})",
    ctor_target: "Cart",
    field: "    var {n}: {t} = {v}\n",
    field_use: "val x = c.{n}",
    konst: "const val MAX = {v}\n",
    konst_in: "{T}",
    konst_use: "val y = MAX",
    konst_target: "MAX",
    ..JAVA
};

const VB: Lang = Lang {
    name: "vb",
    cart: ("Cart.vb", "Public Class Cart\n{F}{M}End Class\n"),
    meth: "    {mods}Function {name}({params}) As {ret}\n        Return {v}\n    End Function\n",
    p: "ByVal {n} As {t}",
    popt: "Optional ByVal {n} As {t} = 0",
    pvar: "ParamArray {n}() As {t}",
    int: "Integer",
    long: "Long",
    cmt: "        ' note\n",
    shop: (
        "Shop.vb",
        "Public Class Shop\n    Public Sub Run(c As Cart)\n        {call}\n    End Sub\nEnd Class\n",
    ),
    named: "{n}:=1",
    narrow: ("Public ", "Private "),
    widen: ("Friend ", "Public "),
    stat: "Public Shared ",
    ctor: "Public Class Cart\n    Public Sub New({params})\n    End Sub\nEnd Class\n",
    ctor_call: "Dim x = New Cart({args})",
    ctor_target: "Cart.New",
    field: "    Public {n} As {t} = {v}\n",
    field_use: "Dim x = c.{n}",
    konst: "    Public Const MAX As Integer = {v}\n",
    konst_use: "Dim y = Cart.MAX",
    mods: "Public ",
    ..JAVA
};

const PASCAL: Lang = Lang {
    name: "pascal",
    cart: (
        "cart.pas",
        "unit Cart;\n\ninterface\n\n{T}type\n  TCart = class\n  public\n{F}{D}  end;\n\nimplementation\n\n{M}end.\n",
    ),
    meth: "function TCart.{name}({params}): {ret};\nbegin\n  Result := {v};\nend;\n\n",
    iface: "    function {name}({params}): {ret};\n",
    mods: "",
    p: "{n}: {t}",
    popt: "{n}: {t} = 0",
    pvar: "",
    sep: "; ",
    int: "Integer",
    long: "Int64",
    cmt: "  // note\n",
    shop: (
        "shop.pas",
        "unit Shop;\n\ninterface\n\nuses Cart;\n\nprocedure Run(c: TCart);\n\nimplementation\n\nprocedure Run(c: TCart);\nbegin\n  {call};\nend;\n\nend.\n",
    ),
    narrow: ("", ""),
    widen: ("", ""),
    stat: "",
    ctor: "",
    field: "    {n}: {t};\n",
    field_use: "WriteLn(c.{n})",
    konst: "const\n  MAX = {v};\n\n",
    konst_in: "{T}",
    konst_use: "WriteLn(MAX)",
    konst_target: "MAX",
    owner: "TCart",
    ..JAVA
};

const PHP: Lang = Lang {
    name: "php",
    cart: ("Cart.php", "<?php\n{T}class Cart {\n{F}{M}}\n"),
    meth: "    {mods}function {name}({params}): {ret} {\n        return {v};\n    }\n",
    p: "{t} ${n}",
    popt: "{t} ${n} = 0",
    pvar: "{t} ...${n}",
    int: "int",
    long: "string",
    ws_comma: true,
    shop: (
        "Shop.php",
        "<?php\nclass Shop {\n    public function run(Cart $c): void {\n        {call};\n    }\n}\n",
    ),
    call: "$c->{name}({args})",
    named: "{n}: 1",
    widen: ("protected ", "public "),
    ctor: "<?php\nclass Cart {\n    public function __construct({params}) {\n    }\n}\n",
    ctor_target: "Cart.__construct",
    field: "    public {t} ${n} = {v};\n",
    field_use: "$x = $c->{n}",
    konst: "    const MAX = {v};\n",
    konst_use: "$y = Cart::MAX",
    ..JAVA
};

const CPP: Lang = Lang {
    name: "cpp",
    cart: ("cart.hpp", "{T}class Cart {\npublic:\n{F}{M}};\n"),
    meth: "    {mods}{ret} {name}({params}) {\n        return {v};\n    }\n",
    mods: "",
    popt: "{t} {n} = 0",
    pvar: "",
    shop: (
        "shop.cpp",
        "#include \"cart.hpp\"\n\nvoid run(Cart& c) {\n    {call};\n}\n",
    ),
    narrow: ("", ""),
    widen: ("", ""),
    stat: "static ",
    ctor: "class Cart {\npublic:\n    Cart({params}) {\n    }\n};\n",
    ctor_call: "Cart x = Cart({args})",
    field: "    {t} {n} = {v};\n",
    konst: "const int MAX = {v};\n",
    konst_in: "{T}",
    konst_use: "int y = MAX",
    konst_target: "MAX",
    ..JAVA
};

const LANGS: &[Lang] = &[
    JAVA, CSHARP, TS, JS, PY, GO, RUST, KOTLIN, VB, PASCAL, PHP, CPP,
];

/// What a case expects of the caller in `Shop`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Caller {
    /// Listed and `[breaking]`.
    Breaks,
    /// Listed, not breaking.
    Kept,
    /// Not listed.
    Absent,
}

/// The cells where this tool knowingly differs from the language: (language, case, what it
/// gives, why).
const LIMITS: &[(&str, &str, &str, Caller, &str)] = &[
    ("cpp", "field-type", "", Caller::Absent, FIELD_TYPE),
    ("cpp", "field-init", "", Caller::Absent, FIELD_TYPE),
    ("cpp", "field-rename", "", Caller::Absent, FIELD_TYPE),
    ("cpp", "field-delete", "", Caller::Absent, FIELD_TYPE),
    ("vb", "field-type", "", Caller::Absent, FIELD_TYPE),
    ("vb", "field-init", "", Caller::Absent, FIELD_TYPE),
    ("vb", "field-rename", "", Caller::Absent, FIELD_TYPE),
    ("vb", "field-delete", "", Caller::Absent, FIELD_TYPE),
    ("vb", "constant", "", Caller::Absent, FIELD_TYPE),
    ("php", "field-type", "", Caller::Absent, FIELD_TYPE),
    ("php", "field-init", "", Caller::Absent, FIELD_TYPE),
    ("php", "field-rename", "", Caller::Absent, FIELD_TYPE),
    ("php", "field-delete", "", Caller::Absent, FIELD_TYPE),
    ("php", "constant", "", Caller::Absent, FIELD_TYPE),
    ("pascal", "field-type", "", Caller::Absent, FIELD_TYPE),
    ("pascal", "field-rename", "", Caller::Absent, FIELD_TYPE),
    ("pascal", "field-delete", "", Caller::Absent, FIELD_TYPE),
    (
        "pascal",
        "constant",
        "",
        Caller::Absent,
        "Pascal unit constants are not parsed",
    ),
    (
        "cpp",
        "constant",
        "body",
        Caller::Absent,
        "an `#include` ties no names: uses not counted",
    ),
    (
        "java",
        "overload-other-call",
        "signature",
        Caller::Breaks,
        "overloads of one arity differ by argument types, which are not resolved",
    ),
];

const FIELD_TYPE: &str = "member accesses are not resolved: a changed member stands for its type";

struct Case {
    id: &'static str,
    old: Vec<(String, String)>,
    new: Vec<(String, Option<String>)>,
    target: String,
    /// The target's change, `None` when it must not be a target.
    label: Option<&'static str>,
    caller: Caller,
    /// Implementors the target lists as lacking it (an added abstract method).
    implementors: usize,
}

fn fill(t: &str, pairs: &[(&str, &str)]) -> String {
    let mut s = t.to_string();
    for (k, v) in pairs {
        s = s.replace(k, v);
    }
    s
}

fn param(tpl: &str, n: &str, t: &str) -> String {
    fill(tpl, &[("{n}", n), ("{t}", t)])
}

/// A method and (Pascal) its declaration.
fn method(l: &Lang, mods: &str, name: &str, ps: &[String], ret: &str, v: &str) -> (String, String) {
    method_ws(l, mods, name, ps, ret, v, false)
}

fn method_ws(
    l: &Lang,
    mods: &str,
    name: &str,
    ps: &[String],
    ret: &str,
    v: &str,
    ws: bool,
) -> (String, String) {
    let mut all: Vec<String> = Vec::new();
    if !l.self_p.is_empty() {
        all.push(l.self_p.to_string());
    }
    all.extend(ps.iter().cloned());
    let params = if ws {
        let sep = l.sep.trim_end();
        let mut s = String::from("\n");
        for (i, p) in all.iter().enumerate() {
            s += "        ";
            s += p;
            if i + 1 < all.len() || l.ws_comma {
                s += sep;
            }
            s += "\n";
        }
        s + "    "
    } else {
        all.join(l.sep)
    };
    let pairs = [
        ("{mods}", mods),
        ("{name}", name),
        ("{params}", params.as_str()),
        ("{ret}", ret),
        ("{v}", v),
    ];
    (fill(l.meth, &pairs), fill(l.iface, &pairs))
}

/// The `Cart` file with these members, Pascal declarations, top-level items and fields.
fn cart(l: &Lang, m: &[(String, String)], top: &str, fields: &str) -> String {
    let members: String = m.iter().map(|(a, _)| a.as_str()).collect();
    let decls: String = m.iter().map(|(_, b)| b.as_str()).collect();
    fill(
        l.cart.1,
        &[
            ("{M}", &members),
            ("{D}", &decls),
            ("{T}", top),
            ("{F}", fields),
        ],
    )
}

fn shop(l: &Lang, call: &str) -> String {
    fill(l.shop.1, &[("{call}", call)])
}

fn call(l: &Lang, name: &str, args: &str) -> String {
    fill(l.call, &[("{name}", name), ("{args}", args)])
}

fn cases(l: &Lang) -> Vec<Case> {
    let mut out = Vec::new();
    let target = format!("{}.add", l.owner);
    let p = |n: &str, t: &str| param(l.p, n, t);
    let a = p("a", l.int);
    let b = p("b", l.int);
    let m = |mods: &str, ps: &[String], ret: &str, v: &str| method(l, mods, "add", ps, ret, v);
    let base = cart(l, &[m(l.mods, &[a.clone()], l.int, "1")], "", "");
    let shop1 = shop(l, &call(l, "add", "1"));
    let shop2 = shop(l, &call(l, "add", "1, 2"));
    let mut push = |id: &'static str,
                    old: Vec<(&str, String)>,
                    new: Vec<(&str, Option<String>)>,
                    target: &str,
                    label: Option<&'static str>,
                    caller: Caller| {
        out.push(Case {
            id,
            old: old.into_iter().map(|(p, s)| (p.to_string(), s)).collect(),
            new: new.into_iter().map(|(p, s)| (p.to_string(), s)).collect(),
            target: target.to_string(),
            label,
            caller,
            implementors: 0,
        });
    };
    let (cp, sp) = (l.cart.0, l.shop.0);
    // Edit the method: old and new `Cart`, the call in `Shop`.
    let mut edit = |id: &'static str, old: String, new: String, shop: &str, label, caller| {
        push(
            id,
            vec![(cp, old), (sp, shop.to_string())],
            vec![(cp, Some(new)), (sp, Some(shop.to_string()))],
            &target,
            label,
            caller,
        );
    };
    use Caller::*;
    let sig = Some("signature");
    let one =
        |mods: &str, ps: &[String], ret: &str, v: &str| cart(l, &[m(mods, ps, ret, v)], "", "");

    edit(
        "body",
        base.clone(),
        one(l.mods, &[a.clone()], l.int, "2"),
        &shop1,
        Some("body"),
        Kept,
    );
    let (meth, decl) = m(l.mods, &[a.clone()], l.int, "1");
    let cut = meth.trim_end_matches('\n').rfind('\n').map_or(0, |i| i + 1);
    let commented = format!("{}{}{}", &meth[..cut], l.cmt, &meth[cut..]);
    edit(
        "comment",
        base.clone(),
        cart(l, &[(commented, decl)], "", ""),
        &shop1,
        Some("body"),
        Kept,
    );
    let two = [a.clone(), b.clone()];
    let ws = cart(
        l,
        &[method_ws(l, l.mods, "add", &two, l.int, "1", true)],
        "",
        "",
    );
    edit(
        "ws-decl",
        one(l.mods, &two, l.int, "1"),
        ws,
        &shop2,
        Some("body"),
        Kept,
    );
    edit(
        "add-required",
        base.clone(),
        one(l.mods, &two, l.int, "1"),
        &shop1,
        sig,
        Breaks,
    );
    if !l.popt.is_empty() {
        let opt = param(l.popt, "b", l.int);
        edit(
            "add-optional",
            base.clone(),
            one(l.mods, &[a.clone(), opt], l.int, "1"),
            &shop1,
            sig,
            Kept,
        );
    }
    if !l.pvar.is_empty() {
        let var = param(l.pvar, "b", l.int);
        edit(
            "add-variadic",
            base.clone(),
            one(l.mods, &[a.clone(), var], l.int, "1"),
            &shop1,
            sig,
            Kept,
        );
    }
    edit(
        "remove-param",
        one(l.mods, &two, l.int, "1"),
        base.clone(),
        &shop2,
        sig,
        Breaks,
    );
    let x = p("x", l.int);
    edit(
        "rename-param",
        base.clone(),
        one(l.mods, &[x.clone()], l.int, "1"),
        &shop1,
        sig,
        Kept,
    );
    if !l.named.is_empty() {
        let named = shop(l, &call(l, "add", &fill(l.named, &[("{n}", "a")])));
        edit(
            "rename-param-named",
            base.clone(),
            one(l.mods, &[x], l.int, "1"),
            &named,
            sig,
            Breaks,
        );
    }
    if !l.int.is_empty() {
        let long_a = p("a", l.long);
        edit(
            "param-type",
            base.clone(),
            one(l.mods, &[long_a], l.int, "1"),
            &shop1,
            sig,
            Breaks,
        );
        edit(
            "return-type",
            base.clone(),
            one(l.mods, &[a.clone()], l.long, "1"),
            &shop1,
            sig,
            Breaks,
        );
    }
    if !l.narrow.1.is_empty() || !l.narrow.0.is_empty() {
        edit(
            "narrow",
            one(l.narrow.0, &[a.clone()], l.int, "1"),
            one(l.narrow.1, &[a.clone()], l.int, "1"),
            &shop1,
            sig,
            Breaks,
        );
    }
    if l.widen != ("", "") {
        edit(
            "widen",
            one(l.widen.0, &[a.clone()], l.int, "1"),
            one(l.widen.1, &[a.clone()], l.int, "1"),
            &shop1,
            sig,
            Kept,
        );
    }
    if !l.stat.is_empty() {
        edit(
            "static",
            base.clone(),
            one(l.stat, &[a.clone()], l.int, "1"),
            &shop1,
            sig,
            Breaks,
        );
    }
    // The caller's own line changed with the signature: the diff already updates it.
    push(
        "caller-line-changed",
        vec![(cp, base.clone()), (sp, shop1.clone())],
        vec![
            (cp, Some(one(l.mods, &two, l.int, "1"))),
            (sp, Some(shop2.clone())),
        ],
        &target,
        sig,
        Kept,
    );
    let other = m(l.mods, &[a.clone()], l.int, "1");
    let renamed = method(l, l.mods, "sum", &[a.clone()], l.int, "1");
    push(
        "rename-method",
        vec![(cp, base.clone()), (sp, shop1.clone())],
        vec![
            (cp, Some(cart(l, &[renamed], "", ""))),
            (sp, Some(shop1.clone())),
        ],
        &target,
        Some("removed"),
        Breaks,
    );
    let extra = method(l, l.mods, "extra", &[a.clone()], l.int, "1");
    push(
        "delete-method",
        vec![
            (cp, cart(l, &[other.clone(), extra.clone()], "", "")),
            (sp, shop1.clone()),
        ],
        vec![
            (cp, Some(cart(l, &[extra.clone()], "", ""))),
            (sp, Some(shop1.clone())),
        ],
        &target,
        Some("removed"),
        Breaks,
    );
    push(
        "new-method",
        vec![(cp, base.clone()), (sp, shop1.clone())],
        vec![
            (cp, Some(cart(l, &[other.clone(), extra.clone()], "", ""))),
            (sp, Some(shop1.clone())),
        ],
        &format!("{}.extra", l.owner),
        Some("added"),
        Absent,
    );
    let extra2 = method(l, l.mods, "extra2", &[a.clone()], l.int, "2");
    push(
        "move-within-file",
        // Past two others: the diff moves `add`, not them.
        vec![
            (
                cp,
                cart(l, &[other.clone(), extra.clone(), extra2.clone()], "", ""),
            ),
            (sp, shop1.clone()),
        ],
        vec![
            (
                cp,
                Some(cart(l, &[extra.clone(), extra2, other.clone()], "", "")),
            ),
            (sp, Some(shop1.clone())),
        ],
        &target,
        Some("moved"),
        Kept,
    );
    let mut extras: Vec<(&str, String)> =
        l.extra.iter().map(|(p, s)| (*p, s.to_string())).collect();
    let mut old = vec![(cp, base.clone()), (sp, shop1.clone())];
    old.append(&mut extras);
    let mut new: Vec<(&str, Option<String>)> = vec![(cp, None), (sp, Some(shop1.clone()))];
    new.extend(l.extra.iter().map(|(p, s)| (*p, Some(s.to_string()))));
    push(
        "delete-file",
        old.clone(),
        new.clone(),
        &target,
        Some("removed"),
        Breaks,
    );
    if !l.int.is_empty() {
        let owner = l.owner;
        push("delete-file-type", old, new, owner, Some("removed"), Breaks);
    }
    // The caller in the same file as the changed method.
    let mut same = cart(
        l,
        &[
            m(l.mods, &[a.clone()], l.int, "1"),
            method(
                l,
                l.mods,
                "run",
                &[],
                l.int,
                &call(l, "add", "1")
                    .replace("c.", "this.")
                    .replace("$c->", "$this->"),
            ),
        ],
        "",
        "",
    );
    let same_new = cart(
        l,
        &[
            m(l.mods, &two, l.int, "1"),
            method(
                l,
                l.mods,
                "run",
                &[],
                l.int,
                &call(l, "add", "1")
                    .replace("c.", "this.")
                    .replace("$c->", "$this->"),
            ),
        ],
        "",
        "",
    );
    if l.name == "python" {
        same = same.replace("this.", "self.");
    }
    let same_new = if l.name == "python" {
        same_new.replace("this.", "self.")
    } else {
        same_new
    };
    if !matches!(l.name, "go" | "rust" | "pascal" | "javascript" | "vb") {
        push(
            "caller-same-file",
            vec![(cp, same)],
            vec![(cp, Some(same_new))],
            &target,
            sig,
            Breaks,
        );
    }
    if !l.ctor.is_empty() {
        let ctor = |ps: &[String]| fill(l.ctor, &[("{params}", &ps.join(l.sep))]);
        let cshop = shop(l, &fill(l.ctor_call, &[("{args}", "1")]));
        let ctor_case =
            |id, new_ps: &[String], caller| (id, ctor(&[a.clone()]), ctor(new_ps), caller);
        let mut cs = vec![ctor_case("ctor-add-required", &two, Breaks)];
        if !l.popt.is_empty() {
            cs.push(ctor_case(
                "ctor-add-optional",
                &[a.clone(), param(l.popt, "b", l.int)],
                Kept,
            ));
        }
        for (id, o, n, caller) in cs {
            push(
                id,
                vec![(cp, o), (sp, cshop.clone())],
                vec![(cp, Some(n)), (sp, Some(cshop.clone()))],
                l.ctor_target,
                sig,
                caller,
            );
        }
    }
    if !l.field.is_empty() {
        let f = |t: &str, n: &str, v: &str| {
            let text = fill(l.field, &[("{t}", t), ("{n}", n), ("{v}", v)]);
            // With a method: a Python class needs a body.
            match l.field_in {
                "{F}" => cart(l, &[extra.clone()], "", &text),
                _ => cart(l, &[extra.clone()], &text, ""),
            }
        };
        let fshop = shop(l, &fill(l.field_use, &[("{n}", "count")]));
        let field_target = format!("{}.count", l.owner);
        let mut fcase = |id, o: String, n: String, label, caller| {
            push(
                id,
                vec![(cp, o), (sp, fshop.clone())],
                vec![(cp, Some(n)), (sp, Some(fshop.clone()))],
                &field_target,
                label,
                caller,
            );
        };
        if !l.int.is_empty() {
            fcase(
                "field-type",
                f(l.int, "count", "1"),
                f(l.long, "count", "1"),
                sig,
                Breaks,
            );
        }
        if l.field.contains("{v}") {
            fcase(
                "field-init",
                f(l.int, "count", "1"),
                f(l.int, "count", "2"),
                Some("body"),
                Kept,
            );
        }
        fcase(
            "field-rename",
            f(l.int, "count", "1"),
            f(l.int, "total", "1"),
            Some("removed"),
            Breaks,
        );
        fcase(
            "field-delete",
            f(l.int, "count", "1"),
            cart(l, &[extra.clone()], "", ""),
            Some("removed"),
            Breaks,
        );
    }
    if !l.konst.is_empty() {
        let k = |v: &str| {
            let text = fill(l.konst, &[("{v}", v)]);
            match l.konst_in {
                "{T}" => cart(l, &[], &text, ""),
                _ => cart(l, &[], "", &text),
            }
        };
        let kshop = shop(l, l.konst_use);
        push(
            "constant",
            vec![(cp, k("1")), (sp, kshop.clone())],
            vec![(cp, Some(k("2"))), (sp, Some(kshop.clone()))],
            l.konst_target,
            Some("body"),
            Kept,
        );
    }
    out.extend(special(l));
    out
}

/// A case written out whole: old and new files (`None`: deleted), the call site file unchanged.
fn whole(
    id: &'static str,
    files: &[(&str, &str, Option<&str>)],
    target: &str,
    label: Option<&'static str>,
    caller: Caller,
) -> Case {
    Case {
        id,
        old: (files.iter())
            .filter(|f| !f.1.is_empty())
            .map(|f| (f.0.to_string(), f.1.to_string()))
            .collect(),
        new: files
            .iter()
            .map(|f| (f.0.to_string(), f.2.map(str::to_string)))
            .collect(),
        target: target.to_string(),
        label,
        caller,
        implementors: 0,
    }
}

/// Changes one template does not render: annotations, overloads, nested types, interfaces,
/// moves between files.
fn special(l: &Lang) -> Vec<Case> {
    use Caller::*;
    let sig = Some("signature");
    let jshop = "public class Shop {\n    void run(Cart c) {\n        c.add(1);\n    }\n}\n";
    let jcart = |head: &str| {
        format!(
            "public class Cart {{\n{head}    public int add(int a) {{\n        return a;\n    }}\n}}\n"
        )
    };
    match l.name {
        "java" => {
            let plain = jcart("");
            let dep = jcart("    @Deprecated\n");
            let sw = |v: &str| jcart(&format!("    @SuppressWarnings(\"{v}\")\n"));
            let (sw_a, sw_b) = (sw("a"), sw("b"));
            let ov = |first: &str| {
                format!(
                    "public class Cart {{\n    public int add({first}) {{\n        return 1;\n    }}\n    public int add(String s) {{\n        return 2;\n    }}\n}}\n"
                )
            };
            let (ov_old, ov_new) = (ov("int a"), ov("int a, int b"));
            let other =
                "public class Shop {\n    void run(Cart c) {\n        c.add(\"x\");\n    }\n}\n";
            let nested = |ps: &str| {
                format!(
                    "public class Cart {{\n    public static class Item {{\n        public int add({ps}) {{\n            return 1;\n        }}\n    }}\n}}\n"
                )
            };
            let (n_old, n_new) = (nested("int a"), nested("int a, int b"));
            let nshop =
                "public class Shop {\n    void run(Cart.Item i) {\n        i.add(1);\n    }\n}\n";
            let shape =
                |extra: &str| format!("public interface Shape {{\n    int area();\n{extra}}}\n");
            let (s_old, s_new) = (shape(""), shape("    int perimeter();\n"));
            let sq = "public class Square implements Shape {\n    public int area() {\n        return 1;\n    }\n}\n";
            let mut iface = whole(
                "interface-method-added",
                &[
                    ("Shape.java", &s_old, Some(&s_new)),
                    ("Square.java", sq, Some(sq)),
                ],
                "Shape.perimeter",
                Some("added"),
                Absent,
            );
            iface.implementors = 1;
            vec![
                whole(
                    "annotation-add",
                    &[
                        ("Cart.java", &plain, Some(&dep)),
                        ("Shop.java", jshop, Some(jshop)),
                    ],
                    "Cart.add",
                    sig,
                    Kept,
                ),
                whole(
                    "annotation-remove",
                    &[
                        ("Cart.java", &dep, Some(&plain)),
                        ("Shop.java", jshop, Some(jshop)),
                    ],
                    "Cart.add",
                    sig,
                    Kept,
                ),
                whole(
                    "annotation-retouch",
                    &[
                        ("Cart.java", &sw_a, Some(&sw_b)),
                        ("Shop.java", jshop, Some(jshop)),
                    ],
                    "Cart.add",
                    Some("body"),
                    Kept,
                ),
                whole(
                    "overload-changed",
                    &[
                        ("Cart.java", &ov_old, Some(&ov_new)),
                        ("Shop.java", jshop, Some(jshop)),
                    ],
                    "Cart.add",
                    sig,
                    Breaks,
                ),
                whole(
                    "overload-other-call",
                    &[
                        ("Cart.java", &ov_old, Some(&ov_new)),
                        ("Shop.java", other, Some(other)),
                    ],
                    "Cart.add",
                    sig,
                    Absent,
                ),
                whole(
                    "nested-class",
                    &[
                        ("Cart.java", &n_old, Some(&n_new)),
                        ("Shop.java", nshop, Some(nshop)),
                    ],
                    "Item.add",
                    sig,
                    Breaks,
                ),
                iface,
            ]
        }
        "csharp" => {
            let cart = |head: &str| {
                format!(
                    "public class Cart\n{{\n{head}    public int Add(int a)\n    {{\n        return a;\n    }}\n}}\n"
                )
            };
            let shop = "public class Shop\n{\n    public void Run(Cart c)\n    {\n        c.Add(1);\n    }\n}\n";
            let (plain, obs) = (cart(""), cart("    [Obsolete]\n"));
            vec![whole(
                "attribute-add",
                &[
                    ("Cart.cs", &plain, Some(&obs)),
                    ("Shop.cs", shop, Some(shop)),
                ],
                "Cart.Add",
                sig,
                Kept,
            )]
        }
        "python" => {
            let cart = |head: &str| {
                format!("class Cart:\n{head}    def add(self, a: int) -> int:\n        return a\n")
            };
            let shop = "from cart import *\n\n\ndef run(c: Cart) -> None:\n    c.add(1)\n";
            let (plain, prop) = (cart(""), cart("    @property\n"));
            let nested = |ps: &str| {
                format!(
                    "def outer() -> int:\n    def inner({ps}) -> int:\n        return 1\n    return inner(1)\n"
                )
            };
            let (n_old, n_new) = (nested("a"), nested("a, b"));
            vec![
                // A decorator changes how the method is called.
                whole(
                    "decorator-add",
                    &[
                        ("cart.py", &plain, Some(&prop)),
                        ("shop.py", shop, Some(shop)),
                    ],
                    "Cart.add",
                    sig,
                    Breaks,
                ),
                // The only call is in the changed function, on an unchanged line.
                whole(
                    "nested-function",
                    &[("cart.py", &n_old, Some(&n_new))],
                    "outer.inner",
                    sig,
                    Absent,
                ),
            ]
        }
        "go" => {
            let cart = "package shop\n\ntype Cart struct {\n}\n\nfunc (c *Cart) add(a int) int {\n\treturn 1\n}\n";
            let moved_from = "package shop\n\ntype Cart struct {\n}\n";
            let moved_to = "package shop\n\nfunc (c *Cart) add(a int) int {\n\treturn 1\n}\n";
            let shop = "package shop\n\nfunc run(c *Cart) {\n\tc.add(1)\n}\n";
            vec![whole(
                "move-to-other-file",
                &[
                    ("cart.go", cart, Some(moved_from)),
                    ("cart_add.go", "", Some(moved_to)),
                    ("shop.go", shop, Some(shop)),
                ],
                "Cart.add",
                Some("moved"),
                Kept,
            )]
        }
        _ => Vec::new(),
    }
}

/// A unified diff of `old` to `new` (`None`: the file does not exist on that side): one hunk of
/// the whole file, `-` lines of a changed block before its `+` lines.
fn unified(path: &str, old: Option<&str>, new: Option<&str>) -> String {
    let a: Vec<&str> = old.map_or(Vec::new(), |s| s.lines().collect());
    let b: Vec<&str> = new.map_or(Vec::new(), |s| s.lines().collect());
    let mut lcs = vec![vec![0usize; b.len() + 1]; a.len() + 1];
    for i in (0..a.len()).rev() {
        for j in (0..b.len()).rev() {
            lcs[i][j] = if a[i] == b[j] {
                lcs[i + 1][j + 1] + 1
            } else {
                lcs[i + 1][j].max(lcs[i][j + 1])
            };
        }
    }
    let (mut i, mut j) = (0, 0);
    let mut body = String::new();
    let (mut minus, mut plus) = (String::new(), String::new());
    while i < a.len() || j < b.len() {
        if i < a.len() && j < b.len() && a[i] == b[j] {
            body += &minus;
            body += &plus;
            minus.clear();
            plus.clear();
            body += &format!(" {}\n", a[i]);
            i += 1;
            j += 1;
        } else if j < b.len() && (i == a.len() || lcs[i][j + 1] >= lcs[i + 1][j]) {
            plus += &format!("+{}\n", b[j]);
            j += 1;
        } else {
            minus += &format!("-{}\n", a[i]);
            i += 1;
        }
    }
    body += &minus;
    body += &plus;
    let side = |s: Option<&str>, p: &str| match s {
        Some(_) => format!("{p}/{path}"),
        None => "/dev/null".to_string(),
    };
    let range = |n: usize| {
        if n == 0 {
            "0,0".to_string()
        } else {
            format!("1,{n}")
        }
    };
    format!(
        "diff --git a/{path} b/{path}\n--- {}\n+++ {}\n@@ -{} +{} @@\n{body}",
        side(old, "a"),
        side(new, "b"),
        range(a.len()),
        range(b.len())
    )
}

/// Runs one case in `dir`: what it gave (label, caller), or an error.
/// What a case gave: the target's change, its caller in `run`, its implementors lacking it.
type Outcome = (Option<&'static str>, Caller, usize);

fn run_case(dir: &Path, case: &Case) -> (Outcome, String) {
    let _ = fs::remove_dir_all(dir);
    let mut diff = String::new();
    for (path, new) in &case.new {
        let old = case
            .old
            .iter()
            .find(|(p, _)| p == path)
            .map(|(_, s)| s.as_str());
        if let Some(text) = new {
            let full = dir.join(path);
            fs::create_dir_all(full.parent().expect("parent")).expect("mkdir");
            fs::write(&full, text).expect("write");
        }
        if old != new.as_deref() {
            diff += &unified(path, old, new.as_deref());
        }
    }
    fs::create_dir_all(dir).expect("mkdir");
    fs::write(dir.join("change.diff"), &diff).expect("write diff");
    let res = match haluz::impact::run_impact_query("impact diff:change.diff", dir, 50, None) {
        Ok(r) => r,
        Err(e) => return ((None, Caller::Absent, 0), format!("error: {e}\n{diff}")),
    };
    let text = res.format_text();
    // A removed method's owner shows only when the diff shows it: `add` stands for `Cart.add`.
    let short = case.target.rsplit('.').next().unwrap_or("");
    let Some(t) = (res.targets.iter())
        .find(|t| t.target.eq_ignore_ascii_case(&case.target))
        .or_else(|| {
            res.targets
                .iter()
                .find(|t| t.target.eq_ignore_ascii_case(short))
        })
    else {
        return ((None, Caller::Absent, 0), format!("{diff}\n{text}"));
    };
    // `run` may use the target on more lines (`c: Cart`, `Cart(1)`): any breaking one breaks it.
    let lines: Vec<bool> = (t.direct_callers.iter())
        .filter(|c| c.enclosing.to_ascii_lowercase().ends_with("run"))
        .map(|c| c.breaking)
        .collect();
    let caller = match (lines.is_empty(), lines.contains(&true)) {
        (true, _) => Caller::Absent,
        (false, true) => Caller::Breaks,
        (false, false) => Caller::Kept,
    };
    let out = format!("{diff}\n{text}");
    ((t.change, caller, t.implementors.len()), out)
}

#[test]
fn change_kinds_per_language() {
    let all: Vec<(Lang, Case)> = LANGS
        .iter()
        .flat_map(|l| cases(l).into_iter().map(move |c| (*l, c)))
        .collect();
    // `IMPACT_CHANGES_KEEP=DIR` keeps each case's project in `DIR/<language>-<case>`.
    let keep = std::env::var_os("IMPACT_CHANGES_KEEP").map(PathBuf::from);
    let root = keep.clone().unwrap_or_else(|| {
        std::env::temp_dir().join(format!("haluz_changes_{}", std::process::id()))
    });
    let threads = 8;
    let failures: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|k| {
                let (all, root, keep) = (&all, &root, &keep);
                s.spawn(move || {
                    let mut bad = Vec::new();
                    for (_, (l, case)) in all.iter().enumerate().filter(|(n, _)| n % threads == k) {
                        let dir = root.join(format!("{}-{}", l.name, case.id));
                        let (got, out) = run_case(&dir, case);
                        let limit = LIMITS
                            .iter()
                            .find(|(lang, id, ..)| *lang == l.name && *id == case.id);
                        let want = match limit {
                            Some((_, _, label, caller, _)) => (
                                (!label.is_empty()).then_some(*label),
                                *caller,
                                case.implementors,
                            ),
                            None => (case.label, case.caller, case.implementors),
                        };
                        if got != want {
                            bad.push(format!(
                                "{}/{}: want {want:?}, got {got:?}\n{out}",
                                l.name, case.id
                            ));
                        }
                        if keep.is_none() {
                            let _ = fs::remove_dir_all(&dir);
                        }
                    }
                    bad
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().expect("case thread"))
            .collect()
    });
    if keep.is_none() {
        let _ = fs::remove_dir_all(&root);
    }
    let summary: Vec<&str> = failures
        .iter()
        .map(|f| f.split(':').next().unwrap_or(""))
        .collect();
    assert!(
        failures.is_empty(),
        "{} of {} cells differ: {summary:?}\n\n{}",
        failures.len(),
        all.len(),
        failures.join("\n=====\n")
    );
}

/// A project of `files` (path, old text, new text; empty old: added, `None`: deleted) with
/// their diff, the impact of `query` on it (`{diff}` stands for the diff's text), and its text.
fn impact_of(
    tag: &str,
    files: &[(&str, &str, Option<&str>)],
    query: &str,
) -> (haluz::impact::ImpactResult, String) {
    // `IMPACT_CHANGES_KEEP=DIR` keeps the project in `DIR/<tag>`.
    let keep = std::env::var_os("IMPACT_CHANGES_KEEP").map(PathBuf::from);
    let dir = keep.as_ref().map_or_else(
        || std::env::temp_dir().join(format!("haluz_changes_{tag}_{}", std::process::id())),
        |k| k.join(tag),
    );
    let _ = fs::remove_dir_all(&dir);
    let mut diff = String::new();
    for &(path, old, new) in files {
        if let Some(text) = new {
            let full = dir.join(path);
            fs::create_dir_all(full.parent().expect("parent")).expect("mkdir");
            fs::write(&full, text).expect("write");
        }
        diff += &unified(path, (!old.is_empty()).then_some(old), new);
    }
    fs::create_dir_all(&dir).expect("mkdir");
    fs::write(dir.join("change.diff"), &diff).expect("write diff");
    let res = haluz::impact::run_impact_query(&query.replace("{diff}", &diff), &dir, 50, None)
        .expect("impact");
    let text = res.format_text();
    if keep.is_none() {
        let _ = fs::remove_dir_all(&dir);
    }
    (res, text)
}

/// The target `name` labeled `change`.
fn target<'a>(res: &'a ImpactResult, name: &str, change: &str) -> Option<&'a TargetImpact> {
    (res.targets.iter()).find(|t| t.target == name && t.change == Some(change))
}

/// Whether `t`'s caller on `line` of `path` breaks; `None`: not listed.
fn breaks_at(t: &TargetImpact, path: &str, line: usize) -> Option<bool> {
    (t.direct_callers.iter())
        .find(|c| c.path == path && c.line == line)
        .map(|c| c.breaking)
}

const SHOP: &str = "public class Shop {\n    void run(Cart c) {\n        c.add(1);\n    }\n}\n";
const CART: &str =
    "public class Cart {\n    public int add(int a) {\n        return a;\n    }\n}\n";

#[test]
fn deleting_a_file_breaks_its_callers_and_type_users() {
    // Only `Cart.java` changes: a diff of deletions alone still has changed files.
    let shop = "public class Shop {\n    Cart keep(Cart c) {\n        return c;\n    }\n    void run(Cart c) {\n        c.add(1);\n    }\n}\n";
    let (res, text) = impact_of(
        "deleted",
        &[("Cart.java", CART, None), ("Shop.java", shop, Some(shop))],
        "impact diff:change.diff",
    );
    let breaking = |name: &str| {
        let t = res.targets.iter().find(|t| t.target == name).expect(name);
        t.direct_callers.iter().filter(|c| c.breaking).count()
    };
    assert_eq!(breaking("Cart.add"), 1, "{text}");
    // A parameter and a return type use the removed type: something references it.
    assert!(breaking("Cart") >= 1, "{text}");
    assert!(!text.contains("nothing references it"), "{text}");
}

#[test]
fn header_only_diff_sections_say_what_changed() {
    let dir = std::env::temp_dir().join(format!("haluz_changes_bare_{}", std::process::id()));
    fs::create_dir_all(&dir).expect("mkdir");
    fs::write(dir.join("Basket.java"), CART.replace("Cart", "Basket")).expect("write");
    let diff = "diff --git a/Cart.java b/Basket.java\nsimilarity index 100%\nrename from Cart.java\nrename to Basket.java\ndiff --git a/run.sh b/run.sh\nold mode 100644\nnew mode 100755\n";
    let res = haluz::impact::run_impact_query(&format!("impact {diff}"), &dir, 50, None);
    let _ = fs::remove_dir_all(&dir);
    let notes = res.expect("a rename is no error").notes.join("\n");
    assert!(
        notes.contains("renamed: Cart.java -> Basket.java, no line changed"),
        "{notes}"
    );
    assert!(
        notes.contains("no line changed (mode only): run.sh"),
        "{notes}"
    );
}

#[test]
fn capped_change_shows_both_sides() {
    let body = |v: &str| {
        (0..10)
            .map(|i| format!("        int x{i} = {v};\n"))
            .collect::<String>()
    };
    let cart = |v: &str| {
        format!(
            "public class Cart {{\n    public int add(int a) {{\n{}        return a;\n    }}\n}}\n",
            body(v)
        )
    };
    let (old, new) = (cart("1"), cart("2"));
    let (res, text) = impact_of(
        "capped",
        &[
            ("Cart.java", &old, Some(&new)),
            ("Shop.java", SHOP, Some(SHOP)),
        ],
        "impact diff:change.diff",
    );
    let t = res
        .targets
        .iter()
        .find(|t| t.target == "Cart.add")
        .expect("target");
    let ops: Vec<&str> = t.change_lines.iter().map(|l| l.op).collect();
    assert!(ops.contains(&"-") && ops.contains(&"+"), "{text}");
    assert_eq!(t.change_lines.len() + t.change_lines_omitted, 20, "{text}");
}

#[test]
fn omitted_targets_are_capped_with_their_total() {
    let methods: String = (0..250)
        .map(|i| format!("    public int m{i}() {{\n        return {i};\n    }}\n"))
        .collect();
    let big = format!("public class Big {{\n{methods}}}\n");
    let (res, _) = impact_of(
        "omitted",
        &[("Big.java", "", Some(&big))],
        "impact diff:change.diff",
    );
    assert_eq!(res.omitted_targets.len(), 200);
    assert_eq!(res.truncated_targets, 251 - res.targets.len());
    // An inline diff cannot be named again: the hint says how to ask with one.
    let (_, text) = impact_of(
        "omitted_inline",
        &[("Big.java", "", Some(&big))],
        "impact {diff}",
    );
    assert!(
        text.contains("save the diff to a file and ask `impact diff:FILE"),
        "{text}"
    );
}

#[test]
fn plain_ranges_name_their_lines_as_given() {
    let shop = "public class Shop {\n    int run(Cart c) {\n        return c.add(1);\n    }\n}\n";
    let (_, text) = impact_of(
        "range",
        &[
            ("Cart.java", CART, Some(CART)),
            ("Shop.java", shop, Some(shop)),
        ],
        "impact Shop.java:2-4",
    );
    assert!(text.contains("### Calls from these lines"), "{text}");
    // A range the diff leaves alone is no changed line.
    let changed = CART.replace("return a;", "return a + 1;");
    let (_, text) = impact_of(
        "focus",
        &[
            ("Cart.java", CART, Some(&changed)),
            ("Shop.java", shop, Some(shop)),
        ],
        "impact diff:change.diff Shop.java:1",
    );
    assert!(!text.contains("changed lines of Shop.java"), "{text}");
}

#[test]
fn removed_method_stays_removed_beside_an_added_namesake() {
    let order = "public class Order {\n    public int total() {\n        return 1;\n    }\n    public int id() {\n        return 2;\n    }\n}\n";
    let order_new = "public class Order {\n    public int id() {\n        return 2;\n    }\n}\n";
    let repo = "public class JpaOrderRepository {\n}\n";
    let repo_new = "public class JpaOrderRepository {\n    public int total() {\n        return 3;\n    }\n}\n";
    let shop = "public class Shop {\n    int run(Order o) {\n        return o.total();\n    }\n}\n";
    let (res, text) = impact_of(
        "namesake",
        &[
            ("Order.java", order, Some(order_new)),
            ("JpaOrderRepository.java", repo, Some(repo_new)),
            ("Shop.java", shop, Some(shop)),
        ],
        "impact diff:change.diff",
    );
    let removed = target(&res, "Order.total", "removed").expect(&text);
    assert_eq!(breaks_at(removed, "Shop.java", 3), Some(true), "{text}");
    assert!(
        target(&res, "JpaOrderRepository.total", "added").is_some(),
        "{text}"
    );
}

#[test]
fn removed_method_in_a_block_namespace_keeps_its_class() {
    let methods: String = (0..5)
        .map(|i| {
            format!("        public int M{i}()\n        {{\n            return {i};\n        }}\n")
        })
        .collect();
    let cart = format!(
        "namespace Store\n{{\n    public class Cart\n    {{\n{methods}        public int Id()\n        {{\n            return 2;\n        }}\n    }}\n}}\n"
    );
    let shop = "namespace Store\n{\n    public class Shop\n    {\n        public int Run(Cart c)\n        {\n            return c.Total();\n        }\n    }\n}\n";
    let dir = std::env::temp_dir().join(format!("haluz_changes_block_ns_{}", std::process::id()));
    fs::create_dir_all(&dir).expect("mkdir");
    fs::write(dir.join("Cart.cs"), &cart).expect("write");
    fs::write(dir.join("Shop.cs"), shop).expect("write");
    // `git diff`'s three context lines: the class header is far above the hunk.
    let diff = "--- a/Cart.cs\n+++ b/Cart.cs\n@@ -22,10 +22,6 @@ namespace Store\n         {\n             return 4;\n         }\n-        public int Total()\n-        {\n-            return 1;\n-        }\n         public int Id()\n         {\n             return 2;\n";
    let res = haluz::impact::run_impact_query(&format!("impact {diff}"), &dir, 50, None);
    let _ = fs::remove_dir_all(&dir);
    let res = res.expect("impact");
    let text = res.format_text();
    let removed = target(&res, "Cart.Total", "removed").expect(&text);
    assert_eq!(breaks_at(removed, "Shop.cs", 7), Some(true), "{text}");
}

#[test]
fn extracted_method_named_like_an_old_local_is_added() {
    let old = "public class Cart {\n    public int total() {\n        int sub = 1;\n        return sub;\n    }\n}\n";
    let new = "public class Cart {\n    public int total() {\n        return sub();\n    }\n    public int sub() {\n        return 1;\n    }\n}\n";
    let (res, text) = impact_of(
        "extracted",
        &[("Cart.java", old, Some(new))],
        "impact diff:change.diff",
    );
    assert!(target(&res, "Cart.sub", "added").is_some(), "{text}");
    assert!(target(&res, "Cart.total", "body").is_some(), "{text}");
}

#[test]
fn added_overload_beside_a_changed_sibling_is_its_own_target() {
    let new = "public class Cart {\n    public int add(int a) {\n        return a + 1;\n    }\n    public int add(String s) {\n        return 0;\n    }\n}\n";
    let (res, text) = impact_of(
        "overload_added",
        &[
            ("Cart.java", CART, Some(new)),
            ("Shop.java", SHOP, Some(SHOP)),
        ],
        "impact diff:change.diff",
    );
    assert!(target(&res, "Cart.add", "body").is_some(), "{text}");
    assert!(target(&res, "Cart.add", "added").is_some(), "{text}");
}

#[test]
fn a_method_moved_to_another_class_is_removed_there() {
    let cart = "public class Cart {\n    public int id() {\n        return 2;\n    }\n    public int add(int a) {\n        return a;\n    }\n}\n";
    let cart_new = "public class Cart {\n    public int id() {\n        return 2;\n    }\n}\n";
    let basket = |v: &str| {
        format!(
            "public class Basket {{\n    public int add(int a) {{\n        return {v};\n    }}\n}}\n"
        )
    };
    for (tag, body, label) in [
        ("moved_same", "a", "moved"),
        ("moved_edit", "a + 1", "added"),
    ] {
        let (res, text) = impact_of(
            tag,
            &[
                ("Cart.java", cart, Some(cart_new)),
                ("Basket.java", "", Some(&basket(body))),
                ("Shop.java", SHOP, Some(SHOP)),
            ],
            "impact diff:change.diff",
        );
        let removed = target(&res, "Cart.add", "removed").expect(&text);
        assert_eq!(breaks_at(removed, "Shop.java", 3), Some(true), "{text}");
        assert!(target(&res, "Basket.add", label).is_some(), "{text}");
        let note = res
            .notes
            .iter()
            .any(|n| n.contains("moved under another owner"));
        assert_eq!(note, label == "moved", "{text}");
    }
}

#[test]
fn a_call_over_several_lines_is_judged_whole() {
    let cart = |ps: &str| format!("class Cart:\n    def add(self, {ps}):\n        return a\n");
    let shop =
        "from cart import Cart\n\n\ndef run(c: Cart):\n    return c.add(\n        1,\n    )\n";
    let (res, text) = impact_of(
        "multiline",
        &[
            ("cart.py", &cart("a"), Some(&cart("a, b=0"))),
            ("shop.py", shop, Some(shop)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "Cart.add", "signature").expect(&text);
    assert_eq!(breaks_at(t, "shop.py", 5), Some(false), "{text}");
}

#[test]
fn python_bare_star_makes_the_rest_keyword_only() {
    let cart = |ps: &str| format!("class Cart:\n    def add(self, {ps}):\n        return a\n");
    let shop = "from cart import Cart\n\n\ndef run(c: Cart):\n    c.add(1)\n    c.add(1, 2)\n    c.add(1, b=2)\n";
    let (res, text) = impact_of(
        "kwonly",
        &[
            ("cart.py", &cart("a, b=0"), Some(&cart("a, *, b=0"))),
            ("shop.py", shop, Some(shop)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "Cart.add", "signature").expect(&text);
    let got: Vec<Option<bool>> = (5..=7).map(|l| breaks_at(t, "shop.py", l)).collect();
    assert_eq!(got, [Some(false), Some(true), Some(false)], "{text}");
}

#[test]
fn two_methods_on_one_line_are_told_apart() {
    let cart = |v: &str| {
        format!(
            "public class Cart {{\n    public int a() {{ return 1; }} public int b() {{ return {v}; }}\n}}\n"
        )
    };
    let (res, text) = impact_of(
        "one_line",
        &[("Cart.java", &cart("2"), Some(&cart("3")))],
        "impact diff:change.diff",
    );
    assert!(target(&res, "Cart.b", "body").is_some(), "{text}");
    assert!(!res.targets.iter().any(|t| t.target == "Cart.a"), "{text}");
}

#[test]
fn a_diff_that_does_not_match_its_file_says_so() {
    let dir = std::env::temp_dir().join(format!("haluz_changes_stale_{}", std::process::id()));
    fs::create_dir_all(&dir).expect("mkdir");
    // The file moved on since the diff: its context no longer matches.
    fs::write(
        dir.join("Cart.java"),
        CART.replace("return a;", "return a + 5;"),
    )
    .expect("write");
    let diff = "--- a/Cart.java\n+++ b/Cart.java\n@@ -1,8 +1,5 @@\n public class Cart {\n-    public int sub(int a) {\n-        return a;\n-    }\n     public int add(int a) {\n         return a;\n     }\n }\n";
    let res = haluz::impact::run_impact_query(&format!("impact {diff}"), &dir, 50, None);
    let _ = fs::remove_dir_all(&dir);
    let res = res.expect("impact");
    let text = res.format_text();
    assert!(text.contains("the diff does not match Cart.java"), "{text}");
    // What its hunks remove whole is still found removed.
    assert!(
        text.contains("nothing references it any more: `Cart.sub`"),
        "{text}"
    );
}

#[test]
fn a_changed_interface_signature_lists_implementors_of_the_old_form() {
    let shape = |ps: &str| format!("public interface Shape {{\n    int area({ps});\n}}\n");
    let square = "public class Square implements Shape {\n    public int area() {\n        return 1;\n    }\n}\n";
    let (res, text) = impact_of(
        "iface_sig",
        &[
            ("Shape.java", &shape(""), Some(&shape("int scale"))),
            ("Square.java", square, Some(square)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "Shape.area", "signature").expect(&text);
    assert_eq!(t.implementors.len(), 1, "{text}");
    assert!(text.contains("still defining its old form"), "{text}");
}

#[test]
fn a_config_key_is_used_by_placeholders_not_same_named_methods() {
    let a = "class A {\n  String version() {\n    return \"x\";\n  }\n  void run(A a) {\n    a.version();\n    String s = \"${version}\";\n  }\n}\n";
    let (res, text) = impact_of(
        "config_key",
        &[
            ("gradle.properties", "version=1.0\n", Some("version=1.1\n")),
            ("A.java", a, Some(a)),
        ],
        "impact diff:change.diff",
    );
    let t = (res.targets.iter())
        .find(|t| t.target == "version")
        .expect(&text);
    let lines: Vec<usize> = t.direct_callers.iter().map(|c| c.line).collect();
    assert_eq!(lines, [7], "{text}");
}

#[test]
fn a_free_function_is_not_called_through_a_value() {
    let util = |v: &str| format!("export function save(x: number): number {{\n  return {v};\n}}\n");
    let svc = "import * as util from './util';\nexport class Ctl {\n  constructor(private userService: UserService) {}\n  run(u: number) {\n    this.userService.save(u);\n    util.save(u);\n  }\n}\n";
    let (res, text) = impact_of(
        "free_fn",
        &[
            ("util.ts", &util("x"), Some(&util("x + 1"))),
            ("svc.ts", svc, Some(svc)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "save", "body").expect(&text);
    let lines: Vec<usize> = t.direct_callers.iter().map(|c| c.line).collect();
    assert_eq!(lines, [6], "{text}");
}

#[test]
fn csharp_inherited_generic_calls_type_their_results() {
    let customer =
        |ps: &str| format!("public class Customer\n{{\n    public void Rename({ps}) {{ }}\n}}\n");
    let repo = "public class Repo<T>\n{\n    public virtual T Get(int id) { return default; }\n}\npublic class OrderRepo\n{\n    public Order Get(int id) { return null; }\n}\npublic class Order\n{\n    public void Rename(string n) { }\n}\npublic class CustomerRepo : Repo<Customer>\n{\n    public override Customer Get(int id)\n    {\n        var c = base.Get(id);\n        c.Rename(\"a\");\n        return c;\n    }\n    public void Touch()\n    {\n        var c = Get(1);\n        c.Rename(\"b\");\n    }\n}\n";
    let (res, text) = impact_of(
        "cs_base",
        &[
            (
                "Customer.cs",
                &customer("string n"),
                Some(&customer("string n, int x")),
            ),
            ("Repo.cs", repo, Some(repo)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "Customer.Rename", "signature").expect(&text);
    let got: Vec<Option<bool>> = [18, 24]
        .iter()
        .map(|&l| breaks_at(t, "Repo.cs", l))
        .collect();
    assert_eq!(got, [Some(true), Some(true)], "{text}");
}
