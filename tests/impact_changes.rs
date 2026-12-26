//! How `impact` labels each kind of change and which callers it lists, per language: a table of
//! change kinds rendered for each language with the uses the language's semantics give, and the
//! known limits of a tool without type checking.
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
    /// Listed.
    Listed,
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
        Caller::Listed,
        "a call whose argument count fits the other overload too stays listed as a guess",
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
    /// Implementors the target lists (an added or changed abstract method).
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
        Listed,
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
        Listed,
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
        Listed,
    );
    edit(
        "add-required",
        base.clone(),
        one(l.mods, &two, l.int, "1"),
        &shop1,
        sig,
        Listed,
    );
    if !l.popt.is_empty() {
        let opt = param(l.popt, "b", l.int);
        edit(
            "add-optional",
            base.clone(),
            one(l.mods, &[a.clone(), opt], l.int, "1"),
            &shop1,
            sig,
            Listed,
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
            Listed,
        );
    }
    edit(
        "remove-param",
        one(l.mods, &two, l.int, "1"),
        base.clone(),
        &shop2,
        sig,
        Listed,
    );
    let x = p("x", l.int);
    edit(
        "rename-param",
        base.clone(),
        one(l.mods, &[x.clone()], l.int, "1"),
        &shop1,
        sig,
        Listed,
    );
    if !l.named.is_empty() {
        let named = shop(l, &call(l, "add", &fill(l.named, &[("{n}", "a")])));
        edit(
            "rename-param-named",
            base.clone(),
            one(l.mods, &[x], l.int, "1"),
            &named,
            sig,
            Listed,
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
            Listed,
        );
        let used = match l.name {
            "go" => shop(l, &format!("println({})", call(l, "add", "1"))),
            _ => shop(l, &fill(l.field_use, &[("{n}", "add(1)")])),
        };
        edit(
            "return-type",
            base.clone(),
            one(l.mods, &[a.clone()], l.long, "1"),
            &used,
            sig,
            Listed,
        );
        edit(
            "return-type-ignored",
            base.clone(),
            one(l.mods, &[a.clone()], l.long, "1"),
            &shop1,
            sig,
            Listed,
        );
    }
    if !l.narrow.1.is_empty() || !l.narrow.0.is_empty() {
        edit(
            "narrow",
            one(l.narrow.0, &[a.clone()], l.int, "1"),
            one(l.narrow.1, &[a.clone()], l.int, "1"),
            &shop1,
            sig,
            Listed,
        );
    }
    if l.widen != ("", "") {
        edit(
            "widen",
            one(l.widen.0, &[a.clone()], l.int, "1"),
            one(l.widen.1, &[a.clone()], l.int, "1"),
            &shop1,
            sig,
            Listed,
        );
    }
    if !l.stat.is_empty() {
        edit(
            "static",
            base.clone(),
            one(l.stat, &[a.clone()], l.int, "1"),
            &shop1,
            sig,
            Listed,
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
        Listed,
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
        Listed,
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
        Listed,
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
        Listed,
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
        Listed,
    );
    if !l.int.is_empty() {
        let owner = l.owner;
        push("delete-file-type", old, new, owner, Some("removed"), Listed);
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
            Listed,
        );
    }
    if !l.ctor.is_empty() {
        let ctor = |ps: &[String]| fill(l.ctor, &[("{params}", &ps.join(l.sep))]);
        let cshop = shop(l, &fill(l.ctor_call, &[("{args}", "1")]));
        let ctor_case =
            |id, new_ps: &[String], caller| (id, ctor(&[a.clone()]), ctor(new_ps), caller);
        let mut cs = vec![ctor_case("ctor-add-required", &two, Listed)];
        if !l.popt.is_empty() {
            cs.push(ctor_case(
                "ctor-add-optional",
                &[a.clone(), param(l.popt, "b", l.int)],
                Listed,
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
                Listed,
            );
        }
        if l.field.contains("{v}") {
            fcase(
                "field-init",
                f(l.int, "count", "1"),
                f(l.int, "count", "2"),
                Some("body"),
                Listed,
            );
        }
        fcase(
            "field-rename",
            f(l.int, "count", "1"),
            f(l.int, "total", "1"),
            Some("removed"),
            Listed,
        );
        fcase(
            "field-delete",
            f(l.int, "count", "1"),
            cart(l, &[extra.clone()], "", ""),
            Some("removed"),
            Listed,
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
            Listed,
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
                    Listed,
                ),
                whole(
                    "annotation-remove",
                    &[
                        ("Cart.java", &dep, Some(&plain)),
                        ("Shop.java", jshop, Some(jshop)),
                    ],
                    "Cart.add",
                    sig,
                    Listed,
                ),
                whole(
                    "annotation-retouch",
                    &[
                        ("Cart.java", &sw_a, Some(&sw_b)),
                        ("Shop.java", jshop, Some(jshop)),
                    ],
                    "Cart.add",
                    Some("body"),
                    Listed,
                ),
                whole(
                    "overload-changed",
                    &[
                        ("Cart.java", &ov_old, Some(&ov_new)),
                        ("Shop.java", jshop, Some(jshop)),
                    ],
                    "Cart.add",
                    sig,
                    Listed,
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
                    Listed,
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
                Listed,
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
                    Listed,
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
                Listed,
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
/// What a case gave: the target's change, its caller in `run`, its implementors.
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
    // `run` may use the target on more lines (`c: Cart`, `Cart(1)`): any one lists it.
    let caller = match (t.direct_callers.iter())
        .any(|c| c.enclosing.to_ascii_lowercase().ends_with("run"))
    {
        true => Caller::Listed,
        false => Caller::Absent,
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

/// Whether `t` lists a caller on `line` of `path`.
fn has_caller(t: &TargetImpact, path: &str, line: usize) -> bool {
    (t.direct_callers.iter()).any(|c| c.path == path && c.line == line)
}

const SHOP: &str = "public class Shop {\n    void run(Cart c) {\n        c.add(1);\n    }\n}\n";
const CART: &str =
    "public class Cart {\n    public int add(int a) {\n        return a;\n    }\n}\n";

#[test]
fn deleting_a_file_lists_its_callers_and_type_users() {
    // Only `Cart.java` changes: a diff of deletions alone still has changed files.
    let shop = "public class Shop {\n    Cart keep(Cart c) {\n        return c;\n    }\n    void run(Cart c) {\n        c.add(1);\n    }\n}\n";
    let (res, text) = impact_of(
        "deleted",
        &[("Cart.java", CART, None), ("Shop.java", shop, Some(shop))],
        "impact diff:change.diff",
    );
    let callers = |name: &str| {
        let t = res.targets.iter().find(|t| t.target == name).expect(name);
        t.direct_callers.len()
    };
    assert_eq!(callers("Cart.add"), 1, "{text}");
    // A parameter and a return type use the removed type: something references it.
    assert!(callers("Cart") >= 1, "{text}");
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
    assert!(has_caller(removed, "Shop.java", 3), "{text}");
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
    assert!(has_caller(removed, "Shop.cs", 7), "{text}");
}

/// The place of a removed definition is gone; its namespace is still the file's.
#[test]
fn removed_method_in_a_block_namespace_is_not_its_twins() {
    let repo = |space: &str, save: &str| {
        format!(
            "namespace {space}\n{{\n    public class Repo\n    {{\n        public void Load() {{ }}\n{save}    }}\n}}\n"
        )
    };
    let save = "        public void Save() { }\n";
    let user = |space: &str| {
        format!(
            "using {space};\nnamespace App\n{{\n    class U{space} {{ void Go() {{ var r = new Repo(); r.Save(); }} }}\n}}\n"
        )
    };
    let (a, a_new, b) = (repo("A", save), repo("A", ""), repo("B", save));
    let (use_a, use_b) = (user("A"), user("B"));
    let (res, text) = impact_of(
        "block_ns_twin",
        &[
            ("A.cs", &a, Some(&a_new)),
            ("B.cs", &b, Some(&b)),
            ("UseA.cs", &use_a, Some(&use_a)),
            ("UseB.cs", &use_b, Some(&use_b)),
        ],
        "impact diff:change.diff",
    );
    let removed = target(&res, "Repo.Save", "removed").expect(&text);
    assert!(has_caller(removed, "UseA.cs", 4), "{text}");
    assert!(!has_caller(removed, "UseB.cs", 4), "{text}");
    assert!(!text.contains("hierarchy"), "{text}");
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
        assert!(has_caller(removed, "Shop.java", 3), "{text}");
        // A moved definition nothing calls is named in the notes, not analyzed.
        let unused = format!("{label}, no call or use of it found: `Basket.add`");
        let shown = target(&res, "Basket.add", label).is_some();
        assert!(shown || res.notes.contains(&unused), "{text}");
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
    assert!(has_caller(t, "shop.py", 5), "{text}");
}

#[test]
fn python_bare_star_lists_every_call() {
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
    assert!((5..=7).all(|l| has_caller(t, "shop.py", l)), "{text}");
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
    // Its method overriding the old form, in place of its class line: one row per type.
    assert!(
        !t.implementors.is_empty() && t.implementors.iter().all(|i| i.path == "Square.java"),
        "{text}"
    );
    let lines: Vec<usize> = t.implementors.iter().map(|i| i.line).collect();
    assert_eq!(lines, [2], "{text}");
    assert!(text.contains("### Implementors and overriders"), "{text}");
}

#[test]
fn a_changed_go_interface_method_lists_what_satisfied_it() {
    let port =
        |ps: &str| format!("package port\n\ntype Store interface {{\n\tSave({ps}) error\n}}\n");
    let pg = "package pg\n\ntype Store struct{}\n\nfunc (s *Store) Save(name string) error { return nil }\n\ntype Audit struct{}\n\nfunc (Audit) Save() {}\n";
    let uses = "package use\n\nimport (\n\t\"ex.com/i/pg\"\n\t\"ex.com/i/port\"\n)\n\nvar _ port.Store = (*pg.Store)(nil)\n";
    let (res, text) = impact_of(
        "go_iface_sig",
        &[
            ("go.mod", "module ex.com/i\n", Some("module ex.com/i\n")),
            (
                "port/port.go",
                &port("name string"),
                Some(&port("name string, force bool")),
            ),
            ("pg/pg.go", pg, Some(pg)),
            ("use/use.go", uses, Some(uses)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "Store.Save", "signature").expect(&text);
    let rows: Vec<(&str, usize)> =
        (t.implementors.iter().map(|i| (i.path.as_str(), i.line))).collect();
    assert_eq!(rows, [("pg/pg.go", 5)], "{text}");
    // The assertion that it still satisfies the interface no longer compiles.
    assert!(
        text.contains("use/use.go") && text.contains("8 `"),
        "{text}"
    );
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
    assert!(
        [18, 24].iter().all(|&l| has_caller(t, "Repo.cs", l)),
        "{text}"
    );
}

/// A project whose tree is `tree` and whose diff is `diff` (which need not match it), the
/// impact of `query` on it as a result, as JSON, and as text.
fn impact_raw(
    tag: &str,
    tree: &[(&str, &str)],
    diff: &str,
    query: &str,
) -> (ImpactResult, serde_json::Value, String) {
    // `IMPACT_CHANGES_KEEP=DIR` keeps the project in `DIR/<tag>`.
    let keep = std::env::var_os("IMPACT_CHANGES_KEEP").map(PathBuf::from);
    let dir = keep.as_ref().map_or_else(
        || std::env::temp_dir().join(format!("haluz_raw_{tag}_{}", std::process::id())),
        |k| k.join(tag),
    );
    let _ = fs::remove_dir_all(&dir);
    for &(path, text) in tree {
        let full = dir.join(path);
        fs::create_dir_all(full.parent().expect("parent")).expect("mkdir");
        fs::write(&full, text).expect("write");
    }
    fs::create_dir_all(&dir).expect("mkdir");
    fs::write(dir.join("change.diff"), diff).expect("write diff");
    let res = haluz::impact::run_impact_query(query, &dir, 50, None);
    if keep.is_none() {
        let _ = fs::remove_dir_all(&dir);
    }
    let res = res.expect("impact");
    let json = serde_json::to_value(&res).expect("json");
    let text = res.format_text();
    (res, json, text)
}

/// `files` (path, old, new; `None`: absent on that side) as a tree at their new side and the
/// diff between the sides, then `impact_raw`.
fn impact_sides(
    tag: &str,
    files: &[(&str, Option<&str>, Option<&str>)],
    query: &str,
) -> (ImpactResult, serde_json::Value, String) {
    let tree: Vec<(&str, &str)> = (files.iter())
        .filter_map(|&(p, _, n)| Some((p, n?)))
        .collect();
    let diff: String = (files.iter())
        .filter(|(_, o, n)| o != n)
        .map(|&(p, o, n)| unified(p, o, n))
        .collect();
    impact_raw(tag, &tree, &diff, query)
}

/// Whether any target lists a call at `path:line` among its callers or tests.
fn listed_at(v: &serde_json::Value, path: &str, line: u64) -> bool {
    let empty = Vec::new();
    (v["targets"].as_array().unwrap_or(&empty).iter())
        .flat_map(|t| ["direct_callers", "tests"].map(|k| t[k].as_array().unwrap_or(&empty)))
        .flatten()
        .any(|c| c["path"] == path && c["line"] == line)
}

// B1: each changed overload is a target of its own, listing its own calls; a call fitting both
// goes to the riskier one.
#[test]
fn each_changed_overload_is_a_target_of_its_own() {
    let mail = |second: &str, first_body: &str| {
        format!(
            "public class Mail {{\n    public void send(String to) {{\n        System.out.println({first_body});\n    }}\n    public void send({second}) {{\n        System.out.println(to);\n    }}\n}}\n"
        )
    };
    let old = mail("String to, String body", "to");
    let new = mail("String to, String body, int prio", "to + \"!\"");
    let using = "public class Use {\n    void a(Mail m) {\n        m.send(\"x\");\n    }\n    void b(Mail m) {\n        m.send(\"x\", \"y\");\n    }\n}\n";
    let (res, v, text) = impact_sides(
        "b1",
        &[
            ("Mail.java", Some(&old), Some(&new)),
            ("Use.java", Some(using), Some(using)),
        ],
        "impact diff:change.diff",
    );
    assert!(target(&res, "Mail.send", "body").is_some(), "{text}");
    assert!(target(&res, "Mail.send", "signature").is_some(), "{text}");
    assert!(listed_at(&v, "Use.java", 3), "{text}");
    assert!(listed_at(&v, "Use.java", 6), "{text}");

    // `send(n)` fits the body-changed `send(String)` and the re-typed `send(int)`: the
    // signature change claims it, and says another overload fits too.
    let mail = |p: &str, v: &str| {
        format!(
            "public class Mail {{\n    public void send(String to) {{\n        System.out.println({v});\n    }}\n    public void send({p}) {{\n    }}\n}}\n"
        )
    };
    let using =
        "public class Use {\n    void a(Mail m, Object n) {\n        m.send(n);\n    }\n}\n";
    let (res, _, text) = impact_sides(
        "b1_both",
        &[
            (
                "Mail.java",
                Some(&mail("int n", "to")),
                Some(&mail("long n", "to + 1")),
            ),
            ("Use.java", Some(using), Some(using)),
        ],
        "impact diff:change.diff",
    );
    let sig = target(&res, "Mail.send", "signature").expect(&text);
    let call = (sig.direct_callers.iter())
        .find(|c| c.line == 3)
        .expect(&text);
    assert_eq!(call.confidence, "probable", "{text}");
    let body = target(&res, "Mail.send", "body").expect(&text);
    assert!(body.direct_callers.is_empty(), "{text}");
}

// A C++ method's declaration and its out-of-line definition changed alike are one target with
// exact callers; overloads given the same number of parameters stay apart.
#[test]
fn a_cpp_declaration_and_its_definition_changed_alike_are_one_target() {
    // The declaration alone holds the default value.
    let acc = |ps: &str, dflt: &str| {
        format!(
            "class Acc {{\npublic:\n    int add({ps}{dflt});\n}};\n\ninline int Acc::add({ps}) {{\n    return x;\n}}\n"
        )
    };
    let main = "#include \"acc.h\"\nint use(Acc& a) { return a.add(1); }\nint use2(Acc& a) { return a.add(2); }\n";
    let (res, _, text) = impact_sides(
        "cpp_decl_def",
        &[
            (
                "acc.h",
                Some(&acc("int x", "")),
                Some(&acc("int x, int y", " = 0")),
            ),
            ("main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    let adds: Vec<_> = (res.targets.iter())
        .filter(|t| t.target == "Acc.add")
        .collect();
    assert_eq!(adds.len(), 1, "{text}");
    assert_eq!(adds[0].change, Some("signature"), "{text}");
    for line in [2, 3] {
        let c = (adds[0].direct_callers.iter()).find(|c| c.line == line);
        assert_eq!(c.map(|c| c.confidence), Some("exact"), "{text}");
    }
    let acc = |a: &str, b: &str| {
        format!(
            "class Acc {{\npublic:\n    int add({a}) {{ return 1; }}\n    int add({b}) {{ return 2; }}\n}};\n"
        )
    };
    let (res, _, text) = impact_sides(
        "cpp_overloads_apart",
        &[
            (
                "acc.h",
                Some(&acc("int x", "double x")),
                Some(&acc("int x, int y", "double x, int y")),
            ),
            ("main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    let adds = (res.targets.iter())
        .filter(|t| t.target == "Acc.add")
        .count();
    assert_eq!(adds, 2, "{text}");

    // Same-named owners in two namespaces or outer classes have two methods, and a const
    // overload is another function than the plain one: each declaration pairs with its own
    // definition only.
    let ns = |p: &str| {
        format!(
            "namespace a {{\nclass A {{\npublic:\n    int add({p}) {{ return x; }}\n}};\n}}\nnamespace b {{\nclass A {{\npublic:\n    int add({p}) {{ return x; }}\n}};\n}}\n"
        )
    };
    let outer = |p: &str| {
        format!(
            "public class Outer {{\n    static class P {{\n        void put({p}) {{ }}\n    }}\n    static class Q {{\n        static class P {{\n            void put({p}) {{ }}\n        }}\n    }}\n}}\n"
        )
    };
    let consts = |p: &str| {
        format!(
            "class A {{\npublic:\n    int add({p}) const;\n    int add({p});\n}};\nint A::add({p}) const {{ return x; }}\nint A::add({p}) {{ return x; }}\n"
        )
    };
    let use_cpp = "#include \"acc.h\"\nint use(a::A& p) { return p.add(1); }\n";
    let use_java = "public class Use {\n    void run(Outer.P p) { p.put(1); }\n}\n";
    for (case, file, f, name, using, starts) in [
        (
            "cpp_two_namespaces",
            "acc.h",
            &ns as &dyn Fn(&str) -> String,
            "A.add",
            ("main.cpp", use_cpp),
            vec![4, 10],
        ),
        (
            "java_two_outers",
            "Outer.java",
            &outer,
            "P.put",
            ("Use.java", use_java),
            vec![3, 7],
        ),
        (
            "cpp_const_overload",
            "acc.h",
            &consts,
            "A.add",
            ("main.cpp", use_cpp),
            vec![3, 4],
        ),
    ] {
        let (old, new) = (f("int x"), f("int x, int y"));
        let (res, _, text) = impact_sides(
            case,
            &[
                (file, Some(&old), Some(&new)),
                (using.0, Some(using.1), Some(using.1)),
            ],
            "impact diff:change.diff",
        );
        let adds: Vec<_> = (res.targets.iter()).filter(|t| t.target == name).collect();
        let at: Vec<_> = adds.iter().filter_map(|t| t.start_line).collect();
        assert_eq!(at, starts, "{case}: {text}");
        if case == "cpp_const_overload" {
            let new_lines = |t: &TargetImpact| -> Vec<usize> {
                let added = t.change_lines.iter().filter(|l| l.op == "+");
                added.map(|l| l.line).collect()
            };
            assert_eq!(new_lines(adds[0]), vec![3, 6], "{text}");
            assert_eq!(new_lines(adds[1]), vec![4, 7], "{text}");
        }
    }
}

// B2: a removed free function lists the callers that reach it through its old module.
#[test]
fn a_removed_function_lists_the_callers_of_its_old_module() {
    type Files = Vec<(&'static str, Option<&'static str>, Option<&'static str>)>;
    let py: Files = vec![
        ("pkg/__init__.py", Some(""), Some("")),
        (
            "pkg/a.py",
            Some("def helper(x):\n    return x\n\n\ndef other():\n    return 1\n"),
            Some("def other():\n    return 1\n"),
        ),
        ("pkg/b.py", Some("def helper(x):\n    return x + 1\n"), None),
        (
            "c.py",
            Some("from pkg.b import helper\n\n\ndef run():\n    return helper(1)\n"),
            None,
        ),
        (
            "d.py",
            Some("from pkg.a import helper\n\n\ndef run2():\n    return helper(2)\n"),
            None,
        ),
        (
            "e.py",
            Some("from pkg import a\n\n\ndef run3():\n    return a.helper(3)\n"),
            None,
        ),
    ];
    let ts: Files = vec![
        (
            "src/a.ts",
            Some(
                "export function helper(x: number) { return x; }\nexport function other() { return 1; }\n",
            ),
            Some("export function other() { return 1; }\n"),
        ),
        (
            "src/b.ts",
            Some("export function helper(x: number) { return x + 1; }\n"),
            None,
        ),
        (
            "src/c.ts",
            Some("import { helper } from \"./b\";\nexport function run() { return helper(1); }\n"),
            None,
        ),
        (
            "src/d.ts",
            Some("import { helper } from \"./a\";\nexport function run2() { return helper(2); }\n"),
            None,
        ),
        (
            "src/e.ts",
            Some("import * as a from \"./a\";\nexport function run3() { return a.helper(3); }\n"),
            None,
        ),
    ];
    let rs: Files = vec![
        (
            "src/lib.rs",
            Some("mod a;\nmod b;\nmod c;\nmod d;\nmod e;\n"),
            None,
        ),
        (
            "src/a.rs",
            Some("pub fn helper(x: i32) -> i32 { x }\npub fn other() -> i32 { 1 }\n"),
            Some("pub fn other() -> i32 { 1 }\n"),
        ),
        (
            "src/b.rs",
            Some("pub fn helper(x: i32) -> i32 { x + 1 }\n"),
            None,
        ),
        (
            "src/c.rs",
            Some("use crate::b::helper;\npub fn run() -> i32 { helper(1) }\n"),
            None,
        ),
        (
            "src/d.rs",
            Some("use crate::a::helper;\npub fn run2() -> i32 { helper(2) }\n"),
            None,
        ),
        (
            "src/e.rs",
            Some("pub fn run3() -> i32 { crate::a::helper(3) }\n"),
            None,
        ),
    ];
    for (tag, files, at) in [
        ("py", py, [("c.py", 5), ("d.py", 5), ("e.py", 5)]),
        (
            "ts",
            ts,
            [("src/c.ts", 2), ("src/d.ts", 2), ("src/e.ts", 2)],
        ),
        (
            "rs",
            rs,
            [("src/c.rs", 2), ("src/d.rs", 2), ("src/e.rs", 1)],
        ),
    ] {
        // A file left alone stays as it was.
        let files: Files = (files.into_iter())
            .map(|(p, o, n)| (p, o, if n.is_none() && o != Some("") { o } else { n }))
            .collect();
        let (_, v, text) = impact_sides(&format!("b2_{tag}"), &files, "impact diff:change.diff");
        assert!(
            at[1..].iter().all(|&(p, l)| listed_at(&v, p, l)),
            "{tag}:\n{text}"
        );
    }
}

// B3: a test calling a changed signature is listed too, with no verdict on either caller; one
// production caller in one file is a low blast radius.
#[test]
fn a_test_caller_of_a_changed_signature_is_listed() {
    let cart = |ps: &str| {
        format!(
            "public class Cart {{\n    public int add({ps}) {{\n        return a;\n    }}\n}}\n"
        )
    };
    let shop = "public class Shop {\n    void run(Cart c) {\n        c.add(1);\n    }\n}\n";
    let test = "public class CartTest {\n    @Test\n    void adds() {\n        new Cart().add(1);\n    }\n}\n";
    let (_, v, text) = impact_sides(
        "b3",
        &[
            (
                "src/main/java/Cart.java",
                Some(&cart("int a")),
                Some(&cart("int a, int b")),
            ),
            ("src/main/java/Shop.java", Some(shop), Some(shop)),
            ("src/test/java/CartTest.java", Some(test), Some(test)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/test/java/CartTest.java", 4), "{text}");
    assert!(listed_at(&v, "src/main/java/Shop.java", 3), "{text}");
    assert!(!text.to_lowercase().contains("breaking"), "{text}");
    assert!(v.get("breaking_callers").is_none(), "{text}");
    assert_eq!(v["blast_radius"], "low", "{text}");
}

/// `n` Java classes `S{i}` whose `m{i}` changes as `change` gives, each with a caller when
/// `called`.
fn many(n: std::ops::Range<usize>, change: &str, called: bool) -> Vec<(String, String, String)> {
    let class = |i: usize, ps: &str, v: &str, gone: bool| {
        let extra = match gone {
            true => String::new(),
            false => format!("    public int x{i}() {{\n        return 0;\n    }}\n"),
        };
        format!(
            "public class S{i} {{\n    public int m{i}({ps}) {{\n        return {v};\n    }}\n{extra}}}\n"
        )
    };
    n.map(|i| match change {
        "body" => (
            format!("S{i}.java"),
            class(i, "", "1", true),
            class(i, "", "2", true),
        ),
        "signature" => (
            format!("S{i}.java"),
            class(i, "", "1", true),
            class(i, "int a", "1", true),
        ),
        // `x{i}` is removed, and nothing calls it.
        _ => (
            format!("S{i}.java"),
            class(i, "", "1", false),
            class(i, "", "1", true),
        ),
    })
    .flat_map(|f| {
        let i: usize = f.0[1..f.0.len() - 5].parse().unwrap_or(0);
        let user = format!(
            "public class U{i} {{\n    int u(S{i} s) {{\n        return s.m{i}();\n    }}\n}}\n"
        );
        let caller = (format!("U{i}.java"), user.clone(), user);
        std::iter::once(f).chain(called.then_some(caller))
    })
    .collect()
}

fn sides(files: &[(String, String, String)]) -> Vec<(&str, Option<&str>, Option<&str>)> {
    (files.iter())
        .map(|(p, o, n)| (p.as_str(), Some(o.as_str()), Some(n.as_str())))
        .collect()
}

// B4: a removed definition nothing uses takes no slot of the cap; the slot goes to the next
// target, and the counts add up.
#[test]
fn unused_removed_definitions_free_their_slots() {
    let mut files = many(0..10, "removed", false);
    files.extend(many(10..50, "body", false));
    let (res, v, text) = impact_sides("b4", &sides(&files), "impact diff:change.diff");
    assert_eq!(res.targets.len(), 20, "{text}");
    assert_eq!(v["unused_targets"], 10, "{text}");
    assert!(
        text.contains("(20 analyzed + 20 past the cap + 10 noted = 50 target(s))"),
        "{text}"
    );
}

// B11: the risky targets past the cap are named first; callers in many files are a high blast
// radius.
#[test]
fn risky_targets_past_the_cap_are_named_first() {
    let mut files = many(0..5, "body", true);
    files.extend(many(5..27, "signature", true));
    let (_, v, text) = impact_sides("b11", &sides(&files), "impact diff:change.diff");
    let risky = v["risky_omitted_targets"].as_array().map_or(0, Vec::len);
    assert_eq!(risky, 2, "{text}");
    assert!(text.contains("named first"), "{text}");
    let omitted = text.split("## Omitted Targets").nth(1).unwrap_or("");
    let first = omitted.lines().find(|l| l.starts_with("- ")).unwrap_or("");
    assert!(first.contains("(removed or re-declared)"), "{text}");
    assert_eq!(v["blast_radius"], "high", "{text}");
}

// B5: a diff older than its file removes nothing the file still defines.
#[test]
fn a_stale_diff_removes_nothing_the_file_still_has() {
    let a = "public class A {\n    public int foo(int a) {\n        return a;\n    }\n\n    public int bar(int a) {\n        return a;\n    }\n}\n";
    let a_new = "public class A {\n    public int foo(int a) {\n        return a;\n    }\n}\n";
    let b = "public class B {\n    public int bar(int a) {\n        return a;\n    }\n    void u(B b, A x) {\n        b.bar(1);\n        x.bar(2);\n    }\n}\n";
    // The tree is still the old one.
    let (_, _, text) = impact_raw(
        "b5",
        &[("A.java", a), ("B.java", b)],
        &unified("A.java", Some(a), Some(a_new)),
        "impact diff:change.diff",
    );
    assert!(text.contains("the diff does not match A.java"), "{text}");
    assert!(!text.contains("[removed]"), "{text}");
}

// B6: a C++ header's overloads are told apart by their argument count.
#[test]
fn header_overloads_are_told_apart() {
    let h = |ps: &str| {
        format!(
            "struct Vec {{\n    double x, y;\n    Vec scale(double k) const;\n    Vec scale({ps}) const;\n}};\n"
        )
    };
    let main = "#include \"geo.h\"\n\ndouble area(const Vec& a) {\n    Vec b = a.scale(2.0);\n    Vec c = a.scale(1.0, 3.0);\n    return b.x + c.y;\n}\n";
    let (_, v, text) = impact_sides(
        "b6",
        &[
            (
                "src/geo.h",
                Some(&h("double kx, double ky")),
                Some(&h("double kx, double ky, double kz")),
            ),
            ("src/main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(!listed_at(&v, "src/main.cpp", 4), "{text}");
    assert!(listed_at(&v, "src/main.cpp", 5), "{text}");
}

// B7: a call site counts once however many changed targets it calls.
#[test]
fn a_call_site_counts_once() {
    let cart = |p: &str| {
        format!(
            "public class Cart {{\n    public int add(int a{p}) {{\n        return a;\n    }}\n    public int sub(int a{p}) {{\n        return a;\n    }}\n}}\n"
        )
    };
    let shop =
        "public class Shop {\n    int run(Cart c) {\n        return c.add(c.sub(1));\n    }\n}\n";
    let (_, v, text) = impact_sides(
        "b7",
        &[
            ("Cart.java", Some(&cart("")), Some(&cart(", int b"))),
            ("Shop.java", Some(shop), Some(shop)),
        ],
        "impact diff:change.diff",
    );
    assert_eq!(v["total_direct_callers"], 1, "{text}");
}

// B9: an implementor of a changed interface method is listed, whether its language lets it take
// fewer parameters (TypeScript) or not (Java).
#[test]
fn an_implementor_of_a_changed_interface_method_is_listed() {
    let ts = |ps: &str| format!("export interface Repo {{\n    save({ps}): void;\n}}\n");
    let mem = "import { Repo } from \"./repo\";\nexport class Mem implements Repo {\n    save(user: string): void {\n    }\n}\n";
    let (res, _, text) = impact_sides(
        "b9_ts",
        &[
            (
                "repo.ts",
                Some(&ts("user: string")),
                Some(&ts("user: string, audit: string")),
            ),
            ("mem.ts", Some(mem), Some(mem)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "Repo.save", "signature").expect(&text);
    assert!(
        !t.implementors.is_empty() && t.implementors.iter().all(|i| i.name == "Mem"),
        "{text}"
    );
    let java = |ps: &str| format!("public interface Repo {{\n    void save({ps});\n}}\n");
    let mem = "public class Mem implements Repo {\n    public void save(String user) {\n    }\n}\n";
    let (res, _, text) = impact_sides(
        "b9_java",
        &[
            (
                "Repo.java",
                Some(&java("String user")),
                Some(&java("String user, String audit")),
            ),
            ("Mem.java", Some(mem), Some(mem)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "Repo.save", "signature").expect(&text);
    assert!(
        !t.implementors.is_empty() && t.implementors.iter().all(|i| i.name == "Mem"),
        "{text}"
    );
}

// B10: `Main.go` names a method when no such file exists.
#[test]
fn a_focus_that_is_no_file_is_a_name() {
    let main = |v: &str| {
        format!(
            "public class Main {{\n    public int go(int a) {{\n        return a;\n    }}\n    public int stop(int a) {{\n        return {v};\n    }}\n}}\n"
        )
    };
    let u =
        "public class U {\n    void u(Main m) {\n        m.go(1);\n        m.stop(1);\n    }\n}\n";
    let (res, _, text) = impact_sides(
        "b10",
        &[
            ("Main.java", Some(&main("a")), Some(&main("a + 2"))),
            ("U.java", Some(u), Some(u)),
        ],
        "impact diff:change.diff Main.go",
    );
    let names: Vec<&str> = res.targets.iter().map(|t| t.target.as_str()).collect();
    assert_eq!(names, ["Main.go"], "{text}");
}

/// Whether a call breaks as each language decides it: (change, context) -> breaks.
const CHANGES: &[&str] = &[
    "removed", "more", "fewer", "typed", "optional", "renamed", "moved",
];
const CONTEXTS: &[&str] = &[
    "unchanged",
    "edited",
    "test",
    "homonym",
    "new-place",
    "other-overload",
    "multiline",
];

/// Whether the call breaks by `lang`'s rules; `None`: the cell does not apply.
fn semantics(lang: &str, change: &str, ctx: &str) -> Option<bool> {
    let applies = match ctx {
        "new-place" => change == "moved",
        "other-overload" => matches!(lang, "java" | "csharp"),
        _ => true,
    };
    if !applies || (change == "optional" && lang == "java") {
        return None;
    }
    let takes_away = match change {
        "removed" | "more" | "fewer" | "moved" => true,
        // Python does not check annotations when it runs.
        "typed" => lang != "python",
        // An optional parameter, or a renamed one passed by position.
        _ => false,
    };
    // An edited call may already fit; a namesake, the new place or another overload is
    // another function.
    Some(takes_away && matches!(ctx, "unchanged" | "test" | "multiline"))
}

/// A file's path, old and new text.
type Sides = (String, Option<String>, Option<String>);

/// One cell's project: (path, old, new) files, the call's path and line.
fn matrix_files(lang: &str, change: &str, ctx: &str) -> (Vec<Sides>, String, u64) {
    // (name, type, optional) of the old and new parameters, and the call's arguments.
    let p = |n: &'static str, t: &'static str| (n, t, false);
    let (old, new, args): (Vec<_>, Vec<_>, &str) = match change {
        "more" => (vec![p("a", "int")], vec![p("a", "int"), p("b", "int")], "1"),
        "fewer" => (
            vec![p("a", "int"), p("b", "int")],
            vec![p("a", "int")],
            "1, 2",
        ),
        "typed" => (vec![p("a", "int")], vec![p("a", "str")], "1"),
        "optional" => (
            vec![p("a", "int")],
            vec![p("a", "int"), ("b", "int", true)],
            "1",
        ),
        "renamed" => (vec![p("a", "int")], vec![p("b", "int")], "1"),
        _ => (vec![p("a", "int")], vec![p("a", "int")], "1"),
    };
    let args = if ctx == "other-overload" {
        "1, 2, 3"
    } else {
        args
    };
    let ty = |t: &str| match (lang, t) {
        ("java", "str") => "String",
        ("csharp", "str") => "string",
        ("typescript", "int") => "number",
        ("typescript", "str") => "string",
        (_, t) => {
            if t == "int" {
                "int"
            } else {
                "str"
            }
        }
    };
    let params = |ps: &[(&str, &str, bool)]| {
        let one = |&(n, t, opt): &(&str, &str, bool)| match (lang, opt) {
            ("java" | "csharp", false) => format!("{} {n}", ty(t)),
            ("csharp", true) => format!("{} {n} = 0", ty(t)),
            ("typescript", false) => format!("{n}: {}", ty(t)),
            ("typescript", true) => format!("{n}?: {}", ty(t)),
            (_, false) => format!("{n}: {}", ty(t)),
            (_, true) => format!("{n}: {} = 0", ty(t)),
        };
        ps.iter().map(one).collect::<Vec<_>>().join(", ")
    };
    let three = [p("a", "int"), p("b", "int"), p("c", "int")];
    // A definition of `add`, and a file (a class, a module) holding `defs`.
    let def = |ps: &str| match lang {
        "java" => format!("    public int add({ps}) {{\n        return 0;\n    }}\n"),
        "csharp" => format!("    public int add({ps})\n    {{\n        return 0;\n    }}\n"),
        "typescript" => format!("export function add({ps}): number {{\n    return 0;\n}}\n"),
        _ => format!("def add({ps}):\n    return 0\n"),
    };
    let holder = |name: &str, defs: &str| match lang {
        "java" => format!("public class {name} {{\n{defs}}}\n"),
        "csharp" => format!("public class {name}\n{{\n{defs}}}\n"),
        "typescript" => format!("{defs}export const keep{name} = 1;\n"),
        _ => format!("{defs}KEEP_{} = 1\n", name.to_uppercase()),
    };
    let path = |name: &str| match lang {
        "java" => format!("{name}.java"),
        "csharp" => format!("{name}.cs"),
        "typescript" => format!("src/{}.ts", name.to_lowercase()),
        _ => format!("pkg/{}.py", name.to_lowercase()),
    };
    let sibling = match ctx {
        "other-overload" => def(&params(&three)),
        _ => String::new(),
    };
    let gone = matches!(change, "removed" | "moved");
    let new_def = if gone {
        String::new()
    } else {
        def(&params(&new))
    };
    let mut files = vec![(
        path("Cart"),
        Some(holder("Cart", &(def(&params(&old)) + &sibling))),
        Some(holder("Cart", &(new_def + &sibling))),
    )];
    if change == "moved" {
        files.push((
            path("Basket"),
            None,
            Some(holder("Basket", &def(&params(&old)))),
        ));
    }
    if ctx == "homonym" {
        let other = holder("Other", &def(&params(&old)));
        files.push((path("Other"), Some(other.clone()), Some(other)));
    }
    if lang == "python" {
        files.push((
            "pkg/__init__.py".into(),
            Some(String::new()),
            Some(String::new()),
        ));
    }
    // The caller: what it calls `add` on (a class, a module), in a test or not.
    let via = match ctx {
        "homonym" => "Other",
        "new-place" => "Basket",
        _ => "Cart",
    };
    let call = |tail: &str| match (lang, ctx) {
        ("java" | "csharp", "multiline") => format!("c.add(\n            {args}){tail}"),
        ("java" | "csharp", _) => format!("c.add({args}){tail}"),
        (_, "multiline") => format!("add(\n        {args},\n    ){tail}"),
        _ => format!("add({args}){tail}"),
    };
    let test = ctx == "test";
    let module = via.to_lowercase();
    let caller = |tail: &str| match lang {
        "java" => format!(
            "public class Shop {{\n    int run({via} c) {{\n        return {};\n    }}\n}}\n",
            call(&format!("{tail};"))
        ),
        "csharp" => format!(
            "public class Shop\n{{\n    public int run({via} c)\n    {{\n        return {};\n    }}\n}}\n",
            call(&format!("{tail};"))
        ),
        "typescript" => {
            let from = if test {
                format!("../src/{module}")
            } else {
                format!("./{module}")
            };
            format!(
                "import {{ add }} from \"{from}\";\n\nexport function run(): number {{\n    return {};\n}}\n",
                call(&format!("{tail};"))
            )
        }
        _ => format!(
            "from pkg.{module} import add\n\n\ndef run():\n    return {}\n",
            call(tail)
        ),
    };
    let (at, line) = match (lang, test) {
        ("java", false) => ("Shop.java", 3),
        ("java", true) => ("tests/ShopTest.java", 3),
        ("csharp", false) => ("Shop.cs", 5),
        ("csharp", true) => ("tests/ShopTests.cs", 5),
        ("typescript", false) => ("src/shop.ts", 4),
        ("typescript", true) => ("tests/shop.test.ts", 4),
        (_, false) => ("shop.py", 5),
        (_, true) => ("tests/test_shop.py", 5),
    };
    let new_caller = if ctx == "edited" {
        caller(" + 0")
    } else {
        caller("")
    };
    files.push((at.into(), Some(caller("")), Some(new_caller)));
    (files, at.into(), line)
}

#[test]
fn breaking_calls_are_listed() {
    // A call that breaks must be listed; one that does not may be listed too.
    let cells: Vec<(&str, &str, &str)> = ["java", "csharp", "typescript", "python"]
        .iter()
        .flat_map(|&l| {
            CHANGES
                .iter()
                .flat_map(move |&c| CONTEXTS.iter().map(move |&x| (l, c, x)))
        })
        .filter(|&(l, c, x)| semantics(l, c, x) == Some(true))
        .collect();
    let threads = 8;
    let failures: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|k| {
                let cells = &cells;
                s.spawn(move || {
                    let mut bad = Vec::new();
                    for (n, &(l, c, x)) in cells.iter().enumerate() {
                        if n % threads != k {
                            continue;
                        }
                        let (files, at, line) = matrix_files(l, c, x);
                        let files: Vec<_> = (files.iter())
                            .map(|(p, o, n)| (p.as_str(), o.as_deref(), n.as_deref()))
                            .collect();
                        let tag = format!("m_{l}_{c}_{x}");
                        let (_, v, text) = impact_sides(&tag, &files, "impact diff:change.diff");
                        if !listed_at(&v, &at, line) {
                            bad.push(format!("{l}/{c}/{x}: breaks, not listed\n{text}"));
                        }
                    }
                    bad
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().expect("matrix thread"))
            .collect()
    });
    let summary: Vec<&str> = failures
        .iter()
        .map(|f| f.split(':').next().unwrap_or(""))
        .collect();
    assert!(
        failures.is_empty(),
        "{} of {} cells differ: {summary:?}\n\n{}",
        failures.len(),
        cells.len(),
        failures.join("\n=====\n")
    );
}

/// A changed type, one cell of {member added (optional, required), removed, retyped, enum
/// member added, generics, supertype dropped, renamed, widened, narrowed} x {mention as a
/// parameter, construction, exhaustive match, member use}, or a changed function whose callers
/// still fit: its files (path, old, new), the target's label (`None`: no such target), and each
/// caller (path, a text on its line, the first use in its function) and whether it is listed.
struct TypeCell {
    id: &'static str,
    files: Vec<(&'static str, String, String)>,
    target: &'static str,
    label: Option<&'static str>,
    uses: Vec<(&'static str, &'static str, Caller)>,
}

fn type_cells() -> Vec<TypeCell> {
    use Caller::*;
    let sig = Some("signature");
    let cell = |id,
                files: &[(&'static str, &str, &str)],
                target,
                label,
                uses: &[(&'static str, &'static str, Caller)]| TypeCell {
        id,
        files: files
            .iter()
            .map(|&(p, o, n)| (p, o.to_string(), n.to_string()))
            .collect(),
        target,
        label,
        uses: uses.to_vec(),
    };
    // Rust: a struct built by literals, an enum matched.
    let rs_cart = |fields: &str| format!("pub struct Cart {{\n{fields}}}\n");
    let rs_use = "use crate::cart::Cart;\n\npub fn take(c: &Cart) -> u32 {\n    0\n}\n\npub fn make() -> Cart {\n    Cart { a: 1, b: 2 }\n}\n\npub fn fill() -> Cart {\n    Cart { a: 1, ..base() }\n}\n";
    let rs_mode = |vs: &str| format!("pub enum Mode {{\n{vs}}}\n");
    let rs_match = "use crate::mode::Mode;\n\npub fn speed(m: Mode) -> u32 {\n    match m {\n        Mode::Fast => 1,\n        Mode::Slow => 2,\n    }\n}\n\npub fn rest(m: Mode) -> u32 {\n    match m {\n        Mode::Fast => 1,\n        _ => 2,\n    }\n}\n\npub fn pick() -> Mode {\n    Mode::Slow\n}\n";
    let ab = "    pub a: u32,\n    pub b: u32,\n";
    let mut out = vec![
        cell(
            "rust-add-required",
            &[
                (
                    "src/cart.rs",
                    &rs_cart(ab),
                    &rs_cart(&format!("{ab}    pub c: u32,\n")),
                ),
                ("src/shop.rs", rs_use, rs_use),
            ],
            "Cart",
            sig,
            &[
                ("src/shop.rs", "c: &Cart", Listed),
                ("src/shop.rs", "make() -> Cart", Listed),
                ("src/shop.rs", "fill() -> Cart", Listed),
            ],
        ),
        cell(
            "rust-remove-member",
            &[
                (
                    "src/cart.rs",
                    &rs_cart(&format!("{ab}    pub c: u32,\n")),
                    &rs_cart("    pub a: u32,\n    pub c: u32,\n"),
                ),
                ("src/shop.rs", rs_use, rs_use),
            ],
            "Cart",
            sig,
            &[
                ("src/shop.rs", "c: &Cart", Listed),
                ("src/shop.rs", "make() -> Cart", Listed),
                ("src/shop.rs", "fill() -> Cart", Listed),
            ],
        ),
        cell(
            "rust-retype-member",
            &[
                (
                    "src/cart.rs",
                    &rs_cart(ab),
                    &rs_cart("    pub a: u64,\n    pub b: u32,\n"),
                ),
                ("src/shop.rs", rs_use, rs_use),
            ],
            "Cart",
            Some("body"),
            &[
                ("src/shop.rs", "c: &Cart", Listed),
                ("src/shop.rs", "make() -> Cart", Listed),
            ],
        ),
        cell(
            "rust-generics",
            &[
                (
                    "src/cart.rs",
                    &rs_cart(ab),
                    &rs_cart(ab).replace("Cart {", "Cart<T> {"),
                ),
                ("src/shop.rs", rs_use, rs_use),
            ],
            "Cart",
            sig,
            &[("src/shop.rs", "c: &Cart", Listed)],
        ),
        cell(
            "rust-widen",
            &[
                (
                    "src/cart.rs",
                    &rs_cart(ab).replace("pub struct", "pub(crate) struct"),
                    &rs_cart(ab),
                ),
                ("src/shop.rs", rs_use, rs_use),
            ],
            "Cart",
            sig,
            &[
                ("src/shop.rs", "c: &Cart", Listed),
                ("src/shop.rs", "make() -> Cart", Listed),
            ],
        ),
        cell(
            "rust-narrow",
            &[
                (
                    "src/cart.rs",
                    &rs_cart(ab),
                    &rs_cart(ab).replace("pub struct", "pub(crate) struct"),
                ),
                ("src/shop.rs", rs_use, rs_use),
                (
                    "tests/it.rs",
                    "use app::cart::Cart;\n\nfn t(c: Cart) {}\n",
                    "use app::cart::Cart;\n\nfn t(c: Cart) {}\n",
                ),
            ],
            "Cart",
            sig,
            &[
                ("src/shop.rs", "c: &Cart", Listed),
                ("tests/it.rs", "c: Cart", Listed),
            ],
        ),
        cell(
            "rust-add-variant",
            &[
                (
                    "src/mode.rs",
                    &rs_mode("    Fast,\n    Slow,\n"),
                    &rs_mode("    Fast,\n    Slow,\n    Eco,\n"),
                ),
                ("src/speed.rs", rs_match, rs_match),
            ],
            "Mode",
            sig,
            // Each `Mode::` path is listed on its own row.
            &[
                ("src/speed.rs", "speed(m: Mode)", Listed),
                (
                    "src/speed.rs",
                    "Mode::Fast => 1,\n        Mode::Slow",
                    Listed,
                ),
                ("src/speed.rs", "rest(m: Mode)", Listed),
                ("src/speed.rs", "pick() -> Mode", Listed),
            ],
        ),
        cell(
            "rust-remove-variant",
            &[
                (
                    "src/mode.rs",
                    &rs_mode("    Fast,\n    Slow,\n    Eco,\n"),
                    &rs_mode("    Fast,\n    Eco,\n"),
                ),
                ("src/speed.rs", rs_match, rs_match),
            ],
            "Mode",
            sig,
            &[
                ("src/speed.rs", "speed(m: Mode)", Listed),
                ("src/speed.rs", "Mode::Slow => 2", Listed),
                ("src/speed.rs", "rest(m: Mode)", Listed),
                ("src/speed.rs", "pick() -> Mode", Listed),
                ("src/speed.rs", "    Mode::Slow\n}", Listed),
            ],
        ),
        cell(
            "rust-variant-payload",
            &[
                (
                    "src/mode.rs",
                    &rs_mode("    Fast,\n    Slow,\n"),
                    &rs_mode("    Fast(u8),\n    Slow,\n"),
                ),
                ("src/speed.rs", rs_match, rs_match),
            ],
            "Mode",
            sig,
            &[
                ("src/speed.rs", "speed(m: Mode)", Listed),
                (
                    "src/speed.rs",
                    "Mode::Fast => 1,\n        Mode::Slow",
                    Listed,
                ),
                ("src/speed.rs", "rest(m: Mode)", Listed),
                ("src/speed.rs", "Mode::Fast => 1,\n        _", Listed),
                ("src/speed.rs", "pick() -> Mode", Listed),
            ],
        ),
        cell(
            "rust-rename",
            &[
                (
                    "src/cart.rs",
                    &rs_cart(ab),
                    &rs_cart(ab).replace("Cart", "Basket"),
                ),
                ("src/shop.rs", rs_use, rs_use),
            ],
            "Cart",
            Some("removed"),
            &[("src/shop.rs", "c: &Cart", Listed)],
        ),
    ];
    // Go: keyed and unkeyed literals.
    let go_cart = |fields: &str| format!("package shop\n\ntype Cart struct {{\n{fields}}}\n");
    let go_use = "package shop\n\nfunc take(c *Cart) int {\n\treturn 0\n}\n\nfunc keyed() Cart {\n\treturn Cart{A: 1, B: 2}\n}\n\nfunc plain() Cart {\n\treturn Cart{1, 2}\n}\n";
    let go_ab = "\tA int\n\tB int\n";
    out.extend([
        cell(
            "go-add-member",
            &[
                (
                    "cart.go",
                    &go_cart(go_ab),
                    &go_cart(&format!("{go_ab}\tC int\n")),
                ),
                ("use.go", go_use, go_use),
            ],
            "Cart",
            sig,
            &[
                ("use.go", "c *Cart", Listed),
                ("use.go", "Cart{A: 1", Listed),
                ("use.go", "Cart{1, 2}", Listed),
            ],
        ),
        cell(
            "go-remove-member",
            &[
                ("cart.go", &go_cart(go_ab), &go_cart("\tA int\n")),
                ("use.go", go_use, go_use),
            ],
            "Cart",
            sig,
            &[
                ("use.go", "c *Cart", Listed),
                ("use.go", "Cart{A: 1", Listed),
                ("use.go", "Cart{1, 2}", Listed),
            ],
        ),
        // A member renamed in place keeps its slot in an unkeyed literal.
        cell(
            "go-rename-member",
            &[
                ("cart.go", &go_cart(go_ab), &go_cart("\tX int\n\tB int\n")),
                ("use.go", go_use, go_use),
            ],
            "Cart",
            sig,
            &[
                ("use.go", "c *Cart", Listed),
                ("use.go", "Cart{A: 1", Listed),
                ("use.go", "Cart{1, 2}", Listed),
            ],
        ),
        cell(
            "go-unexport-member",
            &[
                ("cart.go", &go_cart(go_ab), &go_cart("\tA int\n\tb int\n")),
                ("use.go", go_use, go_use),
            ],
            "Cart",
            sig,
            &[
                ("use.go", "c *Cart", Listed),
                ("use.go", "Cart{1, 2}", Listed),
            ],
        ),
        cell(
            "go-generics",
            &[
                (
                    "cart.go",
                    &go_cart(go_ab),
                    &go_cart(go_ab).replace("Cart struct", "Cart[T any] struct"),
                ),
                ("use.go", go_use, go_use),
            ],
            "Cart",
            sig,
            &[("use.go", "c *Cart", Listed)],
        ),
    ]);
    // TypeScript: object literals typed as an interface.
    let ts_cart = |members: &str| {
        format!(
            "export interface Base {{\n    id: number;\n}}\n\nexport interface Cart {{\n{members}}}\n"
        )
    };
    let ts_use = "import { Cart } from \"./cart\";\n\nexport function take(c: Cart): number {\n    return 0;\n}\n\nexport function make(): number {\n    const c: Cart = { a: 1, b: 2 };\n    return c.a;\n}\n";
    let ts_ab = "    a: number;\n    b: number;\n";
    out.extend([
        cell(
            "ts-add-optional",
            &[
                (
                    "cart.ts",
                    &ts_cart(ts_ab),
                    &ts_cart(&format!("{ts_ab}    c?: number;\n")),
                ),
                ("use.ts", ts_use, ts_use),
            ],
            "Cart",
            Some("body"),
            &[
                ("use.ts", "c: Cart)", Listed),
                ("use.ts", "const c: Cart", Listed),
            ],
        ),
        cell(
            "ts-add-required",
            &[
                (
                    "cart.ts",
                    &ts_cart(ts_ab),
                    &ts_cart(&format!("{ts_ab}    c: number;\n")),
                ),
                ("use.ts", ts_use, ts_use),
            ],
            "Cart",
            sig,
            &[
                ("use.ts", "c: Cart)", Listed),
                ("use.ts", "const c: Cart", Listed),
            ],
        ),
        cell(
            "ts-remove-member",
            &[
                ("cart.ts", &ts_cart(ts_ab), &ts_cart("    a: number;\n")),
                ("use.ts", ts_use, ts_use),
            ],
            "Cart",
            sig,
            &[
                ("use.ts", "c: Cart)", Listed),
                ("use.ts", "const c: Cart", Listed),
            ],
        ),
        cell(
            "ts-generics",
            &[
                (
                    "cart.ts",
                    &ts_cart(ts_ab),
                    &ts_cart(ts_ab).replace("Cart {", "Cart<T> {"),
                ),
                ("use.ts", ts_use, ts_use),
            ],
            "Cart",
            sig,
            &[("use.ts", "c: Cart)", Listed)],
        ),
        cell(
            "ts-drop-supertype",
            &[
                (
                    "cart.ts",
                    &ts_cart(ts_ab).replace("Cart {", "Cart extends Base {"),
                    &ts_cart(ts_ab),
                ),
                ("use.ts", ts_use, ts_use),
            ],
            "Cart",
            sig,
            &[
                ("use.ts", "c: Cart)", Listed),
                ("use.ts", "const c: Cart", Listed),
            ],
        ),
    ]);
    // Python: a dataclass's fields are its constructor's parameters.
    let py_cart = |fields: &str| {
        format!("from dataclasses import dataclass\n\n\n@dataclass\nclass Cart:\n{fields}")
    };
    let py_use = "from cart import Cart\n\n\ndef take(c: Cart) -> int:\n    return 0\n\n\ndef make() -> Cart:\n    return Cart(1, 2)\n\n\ndef named() -> Cart:\n    return Cart(a=1, b=2)\n";
    let py_ab = "    a: int\n    b: int\n";
    out.extend([
        cell(
            "python-add-optional",
            &[
                (
                    "cart.py",
                    &py_cart(py_ab),
                    &py_cart(&format!("{py_ab}    c: int = 0\n")),
                ),
                ("use.py", py_use, py_use),
            ],
            "Cart",
            sig,
            &[
                ("use.py", "c: Cart", Listed),
                ("use.py", "Cart(1, 2)", Listed),
                ("use.py", "Cart(a=1", Listed),
            ],
        ),
        cell(
            "python-add-required",
            &[
                (
                    "cart.py",
                    &py_cart(py_ab),
                    &py_cart(&format!("{py_ab}    c: int\n")),
                ),
                ("use.py", py_use, py_use),
            ],
            "Cart",
            sig,
            &[
                ("use.py", "c: Cart", Listed),
                ("use.py", "Cart(1, 2)", Listed),
                ("use.py", "Cart(a=1", Listed),
            ],
        ),
        cell(
            "python-remove-member",
            &[
                ("cart.py", &py_cart(py_ab), &py_cart("    a: int\n")),
                ("use.py", py_use, py_use),
            ],
            "Cart",
            sig,
            &[
                ("use.py", "c: Cart", Listed),
                ("use.py", "Cart(1, 2)", Listed),
                ("use.py", "Cart(a=1", Listed),
            ],
        ),
        cell(
            "python-retype-member",
            &[
                (
                    "cart.py",
                    &py_cart(py_ab),
                    &py_cart("    a: str\n    b: int\n"),
                ),
                ("use.py", py_use, py_use),
            ],
            "Cart",
            Some("body"),
            &[
                ("use.py", "c: Cart", Listed),
                ("use.py", "Cart(1, 2)", Listed),
            ],
        ),
    ]);
    // Java: Lombok's generated constructors, a record, generics, visibility, supertypes.
    let j_cart = |ann: &str, fields: &str| {
        format!(
            "package app;\n\nimport lombok.*;\n\n{ann}public class Cart extends Base {{\n{fields}}}\n"
        )
    };
    let j_use = "package app;\n\npublic class Shop {\n    void run(Cart c) {\n        Cart d = new Cart(1, 2);\n    }\n}\n";
    let j_ab = "    private int a;\n    private int b;\n";
    let j_fin = "    private final int a;\n    private final int b;\n";
    let j_other = "package other;\n\nimport app.Cart;\n\npublic class Far {\n    void run(Cart c) {\n    }\n}\n";
    out.extend([
        cell(
            "java-lombok-add-member",
            &[("app/Cart.java", &j_cart("@AllArgsConstructor\n", j_ab), &j_cart("@AllArgsConstructor\n", &format!("{j_ab}    private int c;\n"))), ("app/Shop.java", j_use, j_use)],
            "Cart",
            sig,
            &[("app/Shop.java", "void run(Cart c)", Listed), ("app/Shop.java", "new Cart(1, 2)", Listed)],
        ),
        cell(
            "java-lombok-add-optional",
            &[("app/Cart.java", &j_cart("@RequiredArgsConstructor\n", j_fin), &j_cart("@RequiredArgsConstructor\n", &format!("{j_fin}    private int c;\n"))), ("app/Shop.java", j_use, j_use)],
            "Cart",
            Some("body"),
            &[("app/Shop.java", "void run(Cart c)", Listed), ("app/Shop.java", "new Cart(1, 2)", Listed)],
        ),
        cell(
            "java-class-add-member",
            &[("app/Cart.java", &j_cart("", j_ab), &j_cart("", &format!("{j_ab}    private int c;\n"))), ("app/Shop.java", j_use, j_use)],
            "Cart",
            Some("body"),
            &[("app/Shop.java", "void run(Cart c)", Listed)],
        ),
        cell(
            "java-drop-supertype",
            &[("app/Cart.java", &j_cart("", j_ab), &j_cart("", j_ab).replace(" extends Base", "")), ("app/Shop.java", j_use, j_use)],
            "Cart",
            sig,
            &[("app/Shop.java", "void run(Cart c)", Listed)],
        ),
        cell(
            "java-narrow",
            &[
                ("app/Cart.java", &j_cart("", j_ab), &j_cart("", j_ab).replace("public class", "class")),
                ("app/Shop.java", j_use, j_use),
                ("other/Far.java", j_other, j_other),
            ],
            "Cart",
            sig,
            &[("app/Shop.java", "void run(Cart c)", Listed), ("other/Far.java", "void run(Cart c)", Listed)],
        ),
        cell(
            "java-generics",
            &[
                ("app/Box.java", "package app;\n\npublic class Box<T> {\n}\n", "package app;\n\npublic class Box<K, V> {\n}\n"),
                ("app/Shop.java", "package app;\n\npublic class Shop {\n    void run(Box<String> b) {\n    }\n}\n", "package app;\n\npublic class Shop {\n    void run(Box<String> b) {\n    }\n}\n"),
            ],
            "Box",
            sig,
            &[("app/Shop.java", "Box<String> b", Listed)],
        ),
        cell(
            "java-record-add-component",
            &[
                ("app/Point.java", "package app;\n\npublic record Point(int x) {\n}\n", "package app;\n\npublic record Point(int x, int y) {\n}\n"),
                ("app/Shop.java", "package app;\n\npublic class Shop {\n    void run(Point p) {\n        Point q = new Point(1);\n    }\n}\n", "package app;\n\npublic class Shop {\n    void run(Point p) {\n        Point q = new Point(1);\n    }\n}\n"),
            ],
            "Point",
            sig,
            &[("app/Shop.java", "void run(Point p)", Listed), ("app/Shop.java", "new Point(1)", Listed)],
        ),
    ]);
    // C#: a positional record, generics, internal.
    let cs_use = "public class Shop\n{\n    public void Run(Point p)\n    {\n        var q = new Point(1);\n    }\n}\n";
    out.extend([
        cell(
            "csharp-record-add-component",
            &[("Point.cs", "public record Point(int X);\n", "public record Point(int X, int Y);\n"), ("Shop.cs", cs_use, cs_use)],
            "Point",
            sig,
            &[("Shop.cs", "Run(Point p)", Listed), ("Shop.cs", "new Point(1)", Listed)],
        ),
        cell(
            "csharp-class-add-member",
            &[
                ("Point.cs", "public class Point\n{\n    public int X { get; set; }\n}\n", "public class Point\n{\n    public int X { get; set; }\n    public int Y { get; set; }\n}\n"),
                ("Shop.cs", cs_use, cs_use),
            ],
            "Point",
            None,
            &[("Shop.cs", "Run(Point p)", Absent)],
        ),
        cell(
            "csharp-narrow",
            &[
                ("App/Point.cs", "public class Point\n{\n}\n", "internal class Point\n{\n}\n"),
                ("App/Shop.cs", cs_use, cs_use),
                ("Other/Far.cs", "public class Far\n{\n    public void Run(Point p)\n    {\n    }\n}\n", "public class Far\n{\n    public void Run(Point p)\n    {\n    }\n}\n"),
            ],
            "Point",
            sig,
            &[("App/Shop.cs", "Run(Point p)", Listed), ("Other/Far.cs", "Run(Point p)", Listed)],
        ),
    ]);
    // Kotlin: a data class's primary constructor.
    let kt_use = "fun run(c: Cart): Cart {\n    return Cart(1)\n}\n";
    out.extend([
        cell(
            "kotlin-add-required",
            &[
                (
                    "Cart.kt",
                    "data class Cart(val a: Int)\n",
                    "data class Cart(val a: Int, val b: Int)\n",
                ),
                ("Use.kt", kt_use, kt_use),
            ],
            "Cart",
            sig,
            &[
                ("Use.kt", "fun run(c: Cart)", Listed),
                ("Use.kt", "Cart(1)", Listed),
            ],
        ),
        cell(
            "kotlin-add-optional",
            &[
                (
                    "Cart.kt",
                    "data class Cart(val a: Int)\n",
                    "data class Cart(val a: Int, val b: Int = 0)\n",
                ),
                ("Use.kt", kt_use, kt_use),
            ],
            "Cart",
            sig,
            &[
                ("Use.kt", "fun run(c: Cart)", Listed),
                ("Use.kt", "Cart(1)", Listed),
            ],
        ),
    ]);
    // Rust functions and constants: a `cfg` twin left alone, an argument retyped with its
    // parameter, a widened visibility.
    let walk = |deep: &str| {
        format!(
            "#[cfg(unix)]\npub fn walk(p: &str) -> u32 {{\n    1\n}}\n\n#[cfg(not(unix))]\npub fn walk(p: &str{deep}) -> u32 {{\n    2\n}}\n"
        )
    };
    let walk_use = "use crate::w::walk;\n\npub fn one() -> u32 {\n    walk(\"x\")\n}\n\npub fn two() -> u32 {\n    walk(\"x\", true)\n}\n";
    let total = |t: &str| format!("pub fn total(n: {t}) -> u64 {{\n    0\n}}\n");
    let sum = |t: &str| {
        format!(
            "use crate::t::total;\n\npub fn a() -> u64 {{\n    let n: {t} = 1;\n    total(n)\n}}\n\npub fn b() -> u64 {{\n    let m: u32 = 1;\n    total(m)\n}}\n"
        )
    };
    let limit =
        |vis: &str| format!("{vis}const LIMIT: u32 = 5;\n\nfn f() -> u32 {{\n    LIMIT\n}}\n");
    out.extend([
        cell(
            "rust-cfg-twin",
            &[
                (
                    "src/w.rs",
                    &walk(", deep: bool"),
                    &walk(", deep: bool, n: u32"),
                ),
                ("src/u.rs", walk_use, walk_use),
            ],
            "walk",
            sig,
            &[
                ("src/u.rs", "walk(\"x\")", Listed),
                ("src/u.rs", "walk(\"x\", true)", Listed),
            ],
        ),
        cell(
            "rust-retyped-argument",
            &[
                ("src/t.rs", &total("u32"), &total("u64")),
                ("src/s.rs", &sum("u32"), &sum("u64")),
            ],
            "total",
            sig,
            &[
                ("src/s.rs", "total(n)", Listed),
                ("src/s.rs", "total(m)", Listed),
            ],
        ),
        cell(
            "rust-widen-const",
            &[("src/l.rs", &limit(""), &limit("pub "))],
            "LIMIT",
            sig,
            &[("src/l.rs", "    LIMIT", Listed)],
        ),
    ]);
    out
}

#[test]
fn type_changes_list_their_uses() {
    let mut bad = Vec::new();
    for c in type_cells() {
        let files: Vec<(&str, Option<&str>, Option<&str>)> = (c.files.iter())
            .map(|(p, o, n)| (*p, Some(o.as_str()), Some(n.as_str())))
            .collect();
        let (res, v, text) =
            impact_sides(&format!("t_{}", c.id), &files, "impact diff:change.diff");
        let label = (res.targets.iter())
            .find(|t| t.target == c.target)
            .and_then(|t| t.change);
        if label != c.label {
            bad.push(format!(
                "{}: label want {:?}, got {label:?}\n{text}",
                c.id, c.label
            ));
            continue;
        }
        for &(path, needle, want) in &c.uses {
            let src = &c.files.iter().find(|f| f.0 == path).expect("use file").2;
            let at = src.find(needle).expect("needle");
            let line = src[..at].matches('\n').count() as u64 + 1;
            let got = match listed_at(&v, path, line) {
                true => Caller::Listed,
                false => Caller::Absent,
            };
            if got != want {
                bad.push(format!(
                    "{}: {path}:{line} want {want:?}, got {got:?}\n{text}",
                    c.id
                ));
            }
        }
    }
    assert!(
        bad.is_empty(),
        "{} differ:\n{}",
        bad.len(),
        bad.join("\n=====\n")
    );
}

/// Whether the target `name` lists a caller at `path:line`.
fn listed(v: &serde_json::Value, name: &str, path: &str, line: u64) -> bool {
    let empty = Vec::new();
    (v["targets"].as_array().unwrap_or(&empty).iter())
        .filter(|t| t["target"] == name)
        .flat_map(|t| t["direct_callers"].as_array().unwrap_or(&empty))
        .any(|c| c["path"] == path && c["line"] == line)
}

// A1: a renamed constant is found through its old definition, read bare or qualified.
#[test]
fn a_renamed_constant_lists_its_readers() {
    let util = |n: &str| {
        format!(
            "package util\n\nconst {n} = 10\n\nfunc Cut(s string) string {{\n\tif len(s) > MaxLen {{\n\t\treturn s[:MaxLen]\n\t}}\n\treturn s\n}}\n"
        )
    };
    let app = "package app\n\nimport \"ex/util\"\n\nfunc Run() int {\n\treturn util.MaxLen\n}\n";
    let gomod = "module ex\n\ngo 1.21\n";
    let (_, v, text) = impact_sides(
        "c_a1",
        &[
            ("go.mod", Some(gomod), Some(gomod)),
            (
                "util/strings.go",
                Some(&util("MaxLen")),
                Some(&util("MaxLength")),
            ),
            ("app/main.go", Some(app), Some(app)),
        ],
        "impact diff:change.diff",
    );
    for (path, line) in [
        ("app/main.go", 6),
        ("util/strings.go", 6),
        ("util/strings.go", 7),
    ] {
        assert!(listed_at(&v, path, line), "{path}:{line}: {text}");
    }
}

// A3: a call that fits an untouched sibling overload better stays off the changed one.
#[test]
fn a_call_fitting_an_untouched_overload_stays_off() {
    let mail = |ps: &str| {
        format!(
            "public class Mail {{\n    public void send(int code) {{\n    }}\n    public void send({ps}) {{\n    }}\n}}\n"
        )
    };
    let using = "public class Use {\n    void a(Mail m) {\n        m.send(5);\n        m.send(\"x\");\n    }\n}\n";
    let (_, v, text) = impact_sides(
        "c_a3",
        &[
            (
                "Mail.java",
                Some(&mail("String to")),
                Some(&mail("String to, int prio")),
            ),
            ("Use.java", Some(using), Some(using)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "Use.java", 4), "{text}");
}

// A4: a C++ default argument declared only in the header covers calls of the source definition.
#[test]
fn a_header_default_covers_the_source_definition() {
    let h = |ps: &str| format!("struct Calc {{\n    int scale(int k{ps});\n}};\n");
    let cpp = |ps: &str| {
        format!("#include \"calc.h\"\n\nint Calc::scale(int k{ps}) {{\n    return k;\n}}\n")
    };
    let main = "#include \"calc.h\"\n\nint run(Calc& c) {\n    return c.scale(3);\n}\n";
    let (_, v, text) = impact_sides(
        "c_a4",
        &[
            ("src/calc.h", Some(&h("")), Some(&h(", int f = 1"))),
            ("src/calc.cpp", Some(&cpp("")), Some(&cpp(", int f"))),
            ("src/main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/main.cpp", 4), "{text}");
}

// A5: a return-type-only change lists its callers.
#[test]
fn a_return_type_change_lists_its_callers() {
    let cart = |t: &str| {
        format!("public class Cart {{\n    public {t} total() {{\n        return 1;\n    }}\n}}\n")
    };
    let using = "public class Use {\n    void a(Cart c) {\n        c.total();\n        int t = c.total();\n        System.out.println(c.total());\n    }\n}\n";
    let (_, v, text) = impact_sides(
        "c_a5",
        &[
            ("Cart.java", Some(&cart("int")), Some(&cart("long"))),
            ("Use.java", Some(using), Some(using)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed(&v, "Cart.total", "Use.java", 5), "{text}");
    assert!(listed_at(&v, "Use.java", 3), "{text}");
    assert!(listed_at(&v, "Use.java", 4), "{text}");
}

// B1: a widened parameter lists the callers it still takes.
#[test]
fn a_widened_parameter_lists_its_callers() {
    let cart =
        |t: &str| format!("public class Cart {{\n    public void add({t} n) {{\n    }}\n}}\n");
    let using = "public class Use {\n    void a(Cart c) {\n        c.add(1);\n    }\n}\n";
    let (_, v, text) = impact_sides(
        "c_b1",
        &[
            ("Cart.java", Some(&cart("int")), Some(&cart("long"))),
            ("Use.java", Some(using), Some(using)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "Use.java", 3), "{text}");
}

// B2: renaming a record component or a parameter property removes its member.
#[test]
fn a_renamed_record_component_removes_its_accessor() {
    let rec = |n: &str| format!("public record User(String {n}, int age) {{\n}}\n");
    let using = "public class Use {\n    String a(User u) {\n        return u.name();\n    }\n}\n";
    let (_, v, text) = impact_sides(
        "c_b2_java",
        &[
            ("User.java", Some(&rec("name")), Some(&rec("fullName"))),
            ("Use.java", Some(using), Some(using)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "Use.java", 3), "{text}");
    let user =
        |n: &str| format!("export class User {{\n    constructor(public {n}: string) {{}}\n}}\n");
    let using = "import { User } from \"./user\";\nexport function a(u: User): string {\n    return u.name;\n}\n";
    let (_, v, text) = impact_sides(
        "c_b2_ts",
        &[
            ("user.ts", Some(&user("name")), Some(&user("title"))),
            ("use.ts", Some(using), Some(using)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "use.ts", 3), "{text}");
}

// B3: a subclass overriding a changed base method no longer overrides it.
#[test]
fn an_overrider_of_a_changed_base_method_is_listed() {
    let base =
        |ps: &str| format!("public class Base {{\n    public void run({ps}) {{\n    }}\n}}\n");
    let sub =
        "public class Sub extends Base {\n    @Override\n    public void run(int a) {\n    }\n}\n";
    let (res, _, text) = impact_sides(
        "c_b3",
        &[
            (
                "Base.java",
                Some(&base("int a")),
                Some(&base("int a, int b")),
            ),
            ("Sub.java", Some(sub), Some(sub)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "Base.run", "signature").expect(&text);
    assert!(
        t.implementors.iter().any(|i| i.path == "Sub.java"),
        "{text}"
    );
}

// B4: C++ constructions by every form, a member moved under `private:`, a removed enum-class
// constant, and an implementor of a pure virtual method.
#[test]
fn cpp_constructions_access_enum_class_and_pure_virtuals() {
    let p = |ps: &str| format!("struct P {{\n    P({ps}) {{}}\n}};\n");
    let main = "#include \"p.h\"\n#include <memory>\n\nvoid run() {\n    P a(1);\n    P b{1};\n    auto c = std::make_unique<P>(1);\n}\n";
    let (_, v, text) = impact_sides(
        "c_b4_ctor",
        &[
            ("src/p.h", Some(&p("int x")), Some(&p("int x, int y"))),
            ("src/main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    for line in [5, 6, 7] {
        assert!(listed_at(&v, "src/main.cpp", line), "line {line}: {text}");
    }
    let c = |sec: &str| format!("class C {{\npublic:\n    int n;\n{sec}    void f();\n}};\n");
    let main = "#include \"c.h\"\n\nvoid run(C& c) {\n    c.f();\n}\n";
    let (_, v, text) = impact_sides(
        "c_b4_private",
        &[
            ("src/c.h", Some(&c("")), Some(&c("private:\n"))),
            ("src/main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/main.cpp", 4), "{text}");
    let e = |more: &str| format!("enum class Color {{\n    Red,\n{more}}};\n");
    let main = "#include \"color.h\"\n\nColor run() {\n    return Color::Green;\n}\n";
    let (_, v, text) = impact_sides(
        "c_b4_enum",
        &[
            ("src/color.h", Some(&e("    Green,\n")), Some(&e(""))),
            ("src/main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/main.cpp", 4), "{text}");
    let shape =
        |ps: &str| format!("struct Shape {{\n    virtual double area({ps}) const = 0;\n}};\n");
    let sq = "#include \"shape.h\"\n\nstruct Sq : Shape {\n    double area() const override { return 1; }\n};\n";
    let main = "#include \"sq.h\"\n\nvoid run() {\n    Sq s;\n}\n";
    let (res, _, text) = impact_sides(
        "c_b4_pure",
        &[
            ("src/shape.h", Some(&shape("")), Some(&shape("double k"))),
            ("src/sq.h", Some(sq), Some(sq)),
            ("src/main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "Shape.area", "signature").expect(&text);
    assert!(
        t.implementors.iter().any(|i| i.path == "src/sq.h"),
        "{text}"
    );
    // Where the implementor is built is said to build it, not to be a type or its constructor.
    assert!(
        (t.implementors.iter()).any(|i| i.path == "src/main.cpp" && i.line == 4 && i.built),
        "{text}"
    );
    assert!(
        text.contains("- src/main.cpp:4 builds the implementor `Sq`"),
        "{text}"
    );
    // The constructor's own definition is its constructor; `new Sq;` and `Sq s{};` build one.
    let sq = "#include \"shape.h\"\n\nstruct Sq : Shape {\n    Sq() {}\n    double area() const override { return 1; }\n};\n";
    let main = "#include \"sq.h\"\n\nvoid run() {\n    Sq* p = new Sq;\n    Sq s{};\n}\n";
    let (_, _, text) = impact_sides(
        "c_b4_ctor",
        &[
            ("src/shape.h", Some(&shape("")), Some(&shape("double k"))),
            ("src/sq.h", Some(sq), Some(sq)),
            ("src/main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    for row in [
        "- src/sq.h:4 constructor of the implementor `Sq`",
        "- src/main.cpp:4 builds the implementor `Sq`",
        "- src/main.cpp:5 builds the implementor `Sq`",
    ] {
        assert!(text.contains(row), "{row}: {text}");
    }
}

// B7: a struct literal through `Self` inside its own impl is listed when a field is added.
#[test]
fn a_self_literal_in_its_own_impl_is_listed() {
    let user = |f: &str| {
        format!(
            "pub struct User {{\n    pub name: String,\n{f}}}\n\nimpl User {{\n    pub fn new(name: String) -> Self {{\n        Self {{ name }}\n    }}\n}}\n"
        )
    };
    let (_, v, text) = impact_sides(
        "c_b7",
        &[(
            "src/user.rs",
            Some(&user("")),
            Some(&user("    pub age: u32,\n")),
        )],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/user.rs", 8), "{text}");
}

// C: dropping `const` from a C++ method lists its callers.
#[test]
fn a_dropped_cpp_const_lists_its_callers() {
    let c = |q: &str| format!("struct C {{\n    int get(){q};\n}};\n");
    let main = "#include \"c.h\"\n\nint run(C& c) {\n    return c.get();\n}\n";
    let (_, v, text) = impact_sides(
        "c_const",
        &[
            ("src/c.h", Some(&c(" const")), Some(&c(""))),
            ("src/main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/main.cpp", 4), "{text}");
}

// Go names grouped parameters once for the type that follows them.
#[test]
fn go_grouped_parameters_take_the_following_type() {
    let calc = |ps: &str| format!("package calc\n\nfunc Add({ps}) int {{\n    return 0\n}}\n");
    let main = "package calc\n\nfunc run() int {\n    return Add(1, 2)\n}\n";
    let (_, v, text) = impact_sides(
        "c_go_group",
        &[
            (
                "calc/calc.go",
                Some(&calc("a, b int")),
                Some(&calc("a int, b int")),
            ),
            ("calc/main.go", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "calc/main.go", 4), "{text}");
}

// A removed member read off a receiver in its own file counts only inside its owner.
#[test]
fn a_removed_member_is_read_in_its_own_file_only_inside_its_owner() {
    let models = |save: &str| {
        format!(
            "class User:\n{save}    def touch(self):\n        return self.save()\n\n\nclass Order:\n    def save(self):\n        return 3\n\n    def submit(self):\n        return self.save()\n"
        )
    };
    let main =
        "from app.models import User\n\n\ndef go(u: User):\n    return u.save() + u.touch()\n";
    let (_, v, text) = impact_sides(
        "c_own_py",
        &[
            (
                "app/models.py",
                Some(&models("    def save(self):\n        return 1\n\n")),
                Some(&models("")),
            ),
            ("app/main.py", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "app/main.py", 5), "{text}");
    assert!(listed_at(&v, "app/models.py", 3), "{text}");
    assert!(!listed_at(&v, "app/models.py", 11), "{text}");
    let models = |f: &str| {
        format!(
            "export class User {{\n{f}  greet(): string {{\n    return \"\";\n  }}\n}}\n\nexport class Order {{\n  name: string = \"\";\n  label(): string {{\n    return this.name.toUpperCase();\n  }}\n}}\n"
        )
    };
    let main = "import { Order, User } from \"./models\";\nexport function run(o: Order, u: User): string {\n  return o.name + u.name;\n}\n";
    let (_, v, text) = impact_sides(
        "c_own_ts",
        &[
            (
                "src/models.ts",
                Some(&models("  name: string = \"\";\n")),
                Some(&models("")),
            ),
            ("src/main.ts", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/main.ts", 3), "{text}");
    assert!(!listed_at(&v, "src/models.ts", 9), "{text}");
}

// The overrides of a removed base method are listed, also where a type above the base still
// declares it; not when the removed method overrode one itself (`toString`).
#[test]
fn the_overrides_of_a_removed_base_method_are_listed() {
    let sub = |m: &str| {
        format!(
            "public class Sub extends Base {{\n    @Override\n    public String {m}() {{\n        return \"s\";\n    }}\n}}\n"
        )
    };
    let base = |ext: &str, m: &str| {
        format!(
            "public class Base{ext} {{\n{m}    public int size() {{\n        return 1;\n    }}\n}}\n"
        )
    };
    let override_ts =
        "    @Override\n    public String toString() {\n        return \"b\";\n    }\n";
    let plain = "    public String show() {\n        return \"b\";\n    }\n";
    let root = "public class Root {\n    public String show() {\n        return \"r\";\n    }\n}\n";
    for (tag, ext, m, method, extra, listed) in [
        ("object", "", override_ts, "toString", None, false),
        ("root", " extends Root", plain, "show", Some(root), true),
        ("none", "", plain, "show", None, true),
    ] {
        let (old, new) = (base(ext, m), base(ext, ""));
        let sub = sub(method);
        let mut files = vec![
            ("Base.java", Some(old.as_str()), Some(new.as_str())),
            ("Sub.java", Some(sub.as_str()), Some(sub.as_str())),
        ];
        files.extend(extra.map(|r| ("Root.java", Some(r), Some(r))));
        let (res, _, text) =
            impact_sides(&format!("c_over_{tag}"), &files, "impact diff:change.diff");
        let hit = (res.targets.iter())
            .flat_map(|t| &t.implementors)
            .any(|i| i.path == "Sub.java");
        assert_eq!(hit, listed, "{tag}: {text}");
    }
}

// A mention no lookup resolved: not a declaration of the name, a property key, nor a member
// of another receiver.
#[test]
fn an_unresolved_mention_is_no_declaration_key_or_other_receiver() {
    let util = |f: &str| {
        format!(
            "{f}export function render(opts: {{ format: string }}, d: Date): string {{\n  const fmt = opts.format;\n  return fmt + d.toISOString();\n}}\n\nexport const config = {{ format: \"iso\", size: 2 }};\n"
        )
    };
    let main = "import { render } from \"./util\";\nexport const s = render({ format: \"x\" }, new Date());\n";
    let (_, v, text) = impact_sides(
        "c_mention_ts",
        &[
            (
                "src/util.ts",
                Some(&util(
                    "export function format(n: number): string {\n  return n.toFixed(2);\n}\n\n",
                )),
                Some(&util("")),
            ),
            ("src/main.ts", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    for (path, line) in [
        ("src/main.ts", 2),
        ("src/util.ts", 1),
        ("src/util.ts", 2),
        ("src/util.ts", 6),
    ] {
        assert!(!listed_at(&v, path, line), "{path}:{line}: {text}");
    }
    let shape = |m: &str| format!("export interface Shape {{\n  area(): number;\n{m}}}\n");
    let circle = "import { Shape } from \"./shape\";\nexport class Circle implements Shape {\n  area(): number {\n    return 3;\n  }\n  label(): string {\n    return \"circle\";\n  }\n}\n";
    let (_, v, text) = impact_sides(
        "c_mention_def",
        &[
            (
                "src/shape.ts",
                Some(&shape("  label(): string;\n")),
                Some(&shape("")),
            ),
            ("src/circle.ts", Some(circle), Some(circle)),
        ],
        "impact diff:change.diff",
    );
    assert!(!listed_at(&v, "src/circle.ts", 6), "{text}");
    let store = |f: &str| {
        format!(
            "import json\n\n\n{f}def read_config(path):\n    with open(path) as f:\n        return json.load(f)\n"
        )
    };
    let app = "import pickle\n\n\ndef restore(f):\n    return pickle.load(f)\n";
    let (_, v, text) = impact_sides(
        "c_mention_py",
        &[
            (
                "pkg/store.py",
                Some(&store(
                    "def load(path):\n    with open(path) as f:\n        return f.read()\n\n\n",
                )),
                Some(&store("")),
            ),
            ("pkg/app.py", Some(app), Some(app)),
        ],
        "impact diff:change.diff",
    );
    assert!(!listed_at(&v, "pkg/app.py", 5), "{text}");
    assert!(!listed_at(&v, "pkg/store.py", 6), "{text}");
}

// A removed type is listed once in each `impl` block naming it, not once per method.
#[test]
fn a_removed_rust_type_lists_its_impl_header_once() {
    let book = |s: &str| {
        format!(
            "{s}impl Book {{\n    pub fn a(&self) -> u32 {{\n        1\n    }}\n    pub fn b(&self) -> u32 {{\n        2\n    }}\n}}\n"
        )
    };
    let (_, v, text) = impact_sides(
        "c_rust_impl",
        &[(
            "src/book.rs",
            Some(&book("pub struct Book {\n    pub n: u32,\n}\n\n")),
            Some(&book("")),
        )],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/book.rs", 1), "{text}");
    assert!(!listed_at(&v, "src/book.rs", 2), "{text}");
    assert!(!listed_at(&v, "src/book.rs", 5), "{text}");
}

// A removed private field whose hand-written setter stays: the setter's calls are not its uses.
#[test]
fn a_kept_accessor_of_a_removed_field_is_not_its_use() {
    let exec = |f: &str, body: &str| {
        format!(
            "public class Exec {{\n{f}    public void setFast(boolean fast) {{\n{body}    }}\n}}\n"
        )
    };
    let using = "public class Use {\n    void a(Exec e) {\n        e.setFast(true);\n    }\n}\n";
    let (_, v, text) = impact_sides(
        "c_accessor",
        &[
            (
                "Exec.java",
                Some(&exec(
                    "    private boolean fast;\n",
                    "        this.fast = fast;\n",
                )),
                Some(&exec("", "")),
            ),
            ("Use.java", Some(using), Some(using)),
        ],
        "impact diff:change.diff",
    );
    assert!(!listed(&v, "Exec.fast", "Use.java", 3), "{text}");
    assert!(!listed(&v, "Exec.fast", "Exec.java", 2), "{text}");
}

// C++ header overloads keep their own default arguments for their source definitions.
#[test]
fn header_defaults_follow_their_own_overload() {
    let h = |a: &str, b: &str| {
        format!(
            "struct Calc {{\n    int scale(int k{a});\n    int scale(int k, int m, int n{b});\n}};\n"
        )
    };
    let cpp = |a: &str, b: &str| {
        format!(
            "#include \"calc.h\"\n\nint Calc::scale(int k{a}) {{\n    return k;\n}}\n\nint Calc::scale(int k, int m, int n{b}) {{\n    return k;\n}}\n"
        )
    };
    let main = "#include \"calc.h\"\n\nint run(Calc& c) {\n    return c.scale(3);\n}\n";
    let (_, v, text) = impact_sides(
        "c_header_overloads",
        &[
            (
                "src/calc.h",
                Some(&h("", "")),
                Some(&h(", int f = 1", ", int o = 0")),
            ),
            (
                "src/calc.cpp",
                Some(&cpp("", "")),
                Some(&cpp(", int f", ", int o")),
            ),
            ("src/main.cpp", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/main.cpp", 4), "{text}");
}

// G1: a method added to a Go interface lists each type left without it where it becomes the
// interface (argument, assignment, return), not where an interface value is passed on.
#[test]
fn a_go_interface_lists_conversions_of_types_lacking_an_added_method() {
    let cat = |m: &str| {
        format!("package lib\n\ntype Catalog interface {{\n\tFind(id int) string\n{m}}}\n")
    };
    let shelf = "package lib\n\ntype Shelf struct{}\n\nfunc (s *Shelf) Find(id int) string { return \"\" }\n";
    let using = "package lib\n\ntype Lib struct {\n\tcat Catalog\n}\n\nfunc NewLib(c Catalog) *Lib { return &Lib{cat: c} }\n\nfunc Open() Catalog {\n\treturn &Shelf{}\n}\n\nfunc Run() {\n\tvar c Catalog = &Shelf{}\n\tNewLib(&Shelf{})\n\tNewLib(c)\n}\n";
    let (res, text) = impact_of(
        "g1_iface",
        &[
            ("lib/catalog.go", &cat(""), Some(&cat("\tCount() int\n"))),
            ("lib/shelf.go", shelf, Some(shelf)),
            ("lib/use.go", using, Some(using)),
        ],
        "impact diff:change.diff",
    );
    let t = target(&res, "Catalog.Count", "added").expect(&text);
    let mut lines: Vec<_> = (t.implementors.iter())
        .filter(|i| i.path == "lib/use.go")
        .map(|i| i.line)
        .collect();
    lines.sort_unstable();
    assert_eq!(lines, [10, 14, 15], "{text}");
}

// R1: a renamed variant lists its uses in other files: qualified, in patterns and through a
// glob import.
#[test]
fn a_renamed_rust_variant_lists_its_uses_elsewhere() {
    let mode = |v: &str| format!("pub enum Mode {{\n    Fast,\n    {v},\n}}\n");
    let main = "mod mode;\nuse crate::mode::Mode;\nuse crate::mode::Mode::*;\n\nfn speed(m: Mode) -> u32 {\n    match m {\n        Fast => 1,\n        Slow => 2,\n    }\n}\n\nfn main() {\n    let x = Some(Slow);\n    if let Some(Mode::Slow) = x {}\n    println!(\"{}\", speed(Mode::Fast));\n}\n\nfn name(m: Mode) -> u32 {\n    match m {\n        Mode::Fast => 1,\n        Mode::Slow => 2,\n    }\n}\n";
    let (_, v, text) = impact_sides(
        "r1_variant",
        &[
            ("src/mode.rs", Some(&mode("Slow")), Some(&mode("Calm"))),
            ("src/main.rs", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    for line in [8, 13, 14, 21] {
        assert!(listed_at(&v, "src/main.rs", line), "{line}: {text}");
    }
}

// R2: a removed or retyped field lists its literal keys, its owner's `Self { .. }` included.
#[test]
fn rust_field_changes_reach_literal_keys() {
    let book = |pages: &str, genre: &str| {
        format!(
            "pub struct Book {{\n    pub pages: {pages},\n{genre}}}\n\nimpl Book {{\n    pub fn new(x: u32) -> Self {{\n        Self {{\n            pages: x.min(9),\n            genre: String::new(),\n        }}\n    }}\n}}\n"
        )
    };
    let main = "mod book;\nuse book::Book;\n\nfn main() {\n    let b = Book {\n        pages: 10,\n        genre: String::new(),\n    };\n    println!(\"{}\", b.pages);\n}\n";
    let kept = book("u32", "    pub genre: String,\n");
    let (_, v, text) = impact_sides(
        "r2_removed",
        &[
            ("src/book.rs", Some(&kept), Some(&book("u32", ""))),
            ("src/main.rs", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/book.rs", 9), "{text}");
    assert!(listed_at(&v, "src/main.rs", 7), "{text}");
    let retyped = book("String", "    pub genre: String,\n");
    let (_, v, text) = impact_sides(
        "r2_retyped",
        &[
            ("src/book.rs", Some(&kept), Some(&retyped)),
            ("src/main.rs", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/main.rs", 6), "{text}");
    assert!(listed_at(&v, "src/book.rs", 9), "{text}");
}

// R3: renaming a re-exported struct lists the `pub use` and the imports through it.
#[test]
fn a_renamed_reexported_rust_struct_lists_its_use_lines() {
    let book = |n: &str| format!("pub struct {n} {{\n    pub n: u32,\n}}\n");
    let main = "mod model;\nmod other;\npub use model::book::Book;\n\nfn main() {\n    println!(\"{}\", other::f(&Book { n: 1 }));\n}\n";
    let other = "use crate::Book;\n\npub fn f(b: &Book) -> u32 {\n    b.n\n}\n";
    let (_, v, text) = impact_sides(
        "r3_reexport",
        &[
            (
                "src/model/book.rs",
                Some(&book("Book")),
                Some(&book("Volume")),
            ),
            (
                "src/model/mod.rs",
                Some("pub mod book;\n"),
                Some("pub mod book;\n"),
            ),
            ("src/main.rs", Some(main), Some(main)),
            ("src/other.rs", Some(other), Some(other)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/main.rs", 3), "{text}");
    assert!(listed_at(&v, "src/other.rs", 1), "{text}");
    assert!(listed_at(&v, "src/other.rs", 3), "{text}");
}

// G5: a changed Go parameter or field lists its calls, those that still compile too: an untyped
// literal for a float, a pointer local or `&T{}` for a former interface, a nil check of a
// retyped func field, a pointer-made receiver, a param made generic, an int variable for a float.
#[test]
fn go_changed_params_and_fields_list_every_call() {
    let lib = |hook: &str, recv: &str, scale: &str, store: &str, upper: &str, q: &str| {
        format!(
            "package lib\n\ntype Sink interface{{ Put(s string) }}\n\ntype Mem struct{{}}\n\nfunc (m *Mem) Put(s string) {{}}\n\ntype Hook struct {{\n\tOnDone {hook}\n}}\n\ntype Order struct{{ N int }}\n\nfunc (o {recv}) With(n int) int {{ return n }}\n\nfunc Scale(x {scale}) int {{ return 0 }}\n\nfunc Store(s {store}) {{}}\n\nfunc {upper} {{ return s }}\n\nfunc NewQ[T any](n {q}) []T {{ return nil }}\n"
        )
    };
    let old = lib(
        "func()",
        "Order",
        "int",
        "Sink",
        "Upper(s string) string",
        "int",
    );
    let new = lib(
        "func() error",
        "*Order",
        "float64",
        "*Mem",
        "Upper[S ~string](s S) S",
        "uint",
    );
    let app = "package app\n\nimport \"example.com/m/lib\"\n\nfunc Run(h lib.Hook, o lib.Order) {\n\t_ = lib.Scale(2)\n\tm := &lib.Mem{}\n\tlib.Store(m)\n\tlib.Store(&lib.Mem{})\n\tif h.OnDone != nil {\n\t}\n\t_ = o.With(1)\n\t_ = lib.Upper(\"x\")\n\t_ = lib.NewQ[int](0)\n\tvar n int = 3\n\t_ = lib.Scale(n)\n}\n";
    let gomod = "module example.com/m\n\ngo 1.22\n";
    let (_, v, text) = impact_sides(
        "g5_fits",
        &[
            ("go.mod", Some(gomod), Some(gomod)),
            ("lib/lib.go", Some(&old), Some(&new)),
            ("app/app.go", Some(app), Some(app)),
        ],
        "impact diff:change.diff",
    );
    let got = [6, 8, 9, 10, 12, 13, 14].map(|line| listed_at(&v, "app/app.go", line));
    // `lib.NewQ[int](0)` is not listed yet: a call with type arguments is not read as one.
    let mut want = [true; 7];
    want[6] = false;
    assert_eq!(got, want, "{text}");
    assert!(listed_at(&v, "app/app.go", 16), "{text}");
}

// G6: a removed Go type lists its qualified mentions in a func type and a const, which the
// type lookup misses even where it lists the parameter.
#[test]
fn a_removed_go_type_lists_its_mentions_in_signatures() {
    let lib = |t: &str| format!("package lib\n\n{t}func Use() {{}}\n");
    let app = "package app\n\nimport \"example.com/m/lib\"\n\ntype F func(lib.Level)\n\nconst L lib.Level = 1\n\nfunc Run(l lib.Level) { lib.Use() }\n";
    let gomod = "module example.com/m\n\ngo 1.22\n";
    let (_, v, text) = impact_sides(
        "g6_gone_type",
        &[
            ("go.mod", Some(gomod), Some(gomod)),
            (
                "lib/lib.go",
                Some(&lib("type Level int\n\n")),
                Some(&lib("")),
            ),
            ("app/app.go", Some(app), Some(app)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "app/app.go", 5), "{text}");
    assert!(listed_at(&v, "app/app.go", 7), "{text}");
}

// R6: Rust uses of changed members are listed, those that still compile too: a string literal
// for `&str`, a chained call, a tuple variant whose payload kept its arity, and a struct literal
// whose removed key sits on a later row; a removed method beside a kept field lists only the
// calls.
#[test]
fn rust_changed_signatures_list_every_call() {
    let lib = |name: &str, tick: &str, extra: &str, len: &str| {
        format!(
            "pub struct Ledger {{\n    pub len: usize,\n}}\n\npub enum Ev {{\n    Tick({tick}),\n}}\n\npub struct Cfg {{\n    pub a: u32,\n{extra}}}\n\nimpl Ledger {{\n    pub fn account(&self, id: u32, name: {name}) {{}}\n    pub fn get(&self, id: u32{len}) {{}}\n{}}}\n",
            if len.is_empty() {
                "    pub fn len(&self) -> usize { self.len }\n"
            } else {
                ""
            }
        )
    };
    let old = lib("impl Into<String>", "u32", "    pub b: u32,\n", "");
    let new = lib("&str", "u64", "", ", strict: bool");
    let main = "mod lib;\nuse crate::lib::*;\n\nfn run(l: &Ledger, id: &u32) {\n    l\n        .account(1, \"cash\");\n    l.account(2, \"bank\");\n    let _e = Ev::Tick(3);\n    let _c = Cfg {\n        a: 1,\n        b: 2,\n    };\n    let _n = l.len;\n    let _m = l.len();\n    l.get(*id);\n}\n";
    let (_, v, text) = impact_sides(
        "r6_fits",
        &[
            ("src/lib.rs", Some(&old), Some(&new)),
            ("src/main.rs", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    let got = [6, 7, 8, 9, 13].map(|line| listed_at(&v, "src/main.rs", line));
    // `l.len` reads the kept field: no use of the removed method.
    let mut want = [true; 5];
    want[4] = false;
    assert_eq!(got, want, "{text}");
    for line in [11, 14, 15] {
        assert!(listed_at(&v, "src/main.rs", line), "{line}: {text}");
    }
}

// R7: a removed variant lists the match arm naming it.
#[test]
fn a_removed_rust_variant_lists_its_arm() {
    let mode = |v: &str| format!("pub enum Mode {{\n    Fast,\n{v}}}\n");
    let main = "mod mode;\nuse crate::mode::Mode;\n\nfn speed(m: Mode) -> u32 {\n    match m {\n        Mode::Slow => 2,\n        _ => 1,\n    }\n}\n\nfn main() {\n    println!(\"{}\", speed(Mode::Fast));\n}\n";
    let (_, v, text) = impact_sides(
        "r7_variant_gone",
        &[
            ("src/mode.rs", Some(&mode("    Slow,\n")), Some(&mode(""))),
            ("src/main.rs", Some(main), Some(main)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/main.rs", 6), "{text}");
}

// A call passing Java's `User[] all` to `save(User u)`, retyped from `User[]`, is listed.
#[test]
fn a_declared_array_argument_is_listed() {
    let shop = |p: &str| format!("class Shop {{\n    void save({p}) {{}}\n}}\n");
    let using = "class Use {\n    void run(Shop s, User[] all) {\n        s.save(all);\n    }\n}\n";
    let (_, v, text) = impact_sides(
        "j_array_param",
        &[
            ("Shop.java", Some(&shop("User[] us")), Some(&shop("User u"))),
            (
                "User.java",
                Some("class User {}\n"),
                Some("class User {}\n"),
            ),
            ("Use.java", Some(using), Some(using)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "Use.java", 3), "{text}");
}

// G7: a Go interface method gaining a parameter lists its calls through an interface embedding
// it and the values that may convert an implementor to it.
#[test]
fn go_interface_change_lists_values_that_may_convert_implementors() {
    let lib = |get: &str| {
        format!(
            "package store\n\ntype Reader interface {{\n\t{get}\n}}\n\ntype Store interface {{\n\tReader\n}}\n\ntype Mem struct{{}}\n\nfunc (m *Mem) Get(id int) string {{ return \"\" }}\n\nfunc NewMem() *Mem {{ return &Mem{{}} }}\n\nfunc Count(r Reader) int {{ return 0 }}\n"
        )
    };
    let old = lib("Get(id int) string");
    let new = lib("Get(id int, fresh bool) string");
    let app = "package app\n\nimport \"example.com/m/store\"\n\ntype Inv struct{ st store.Store }\n\nfunc (i *Inv) Find(id int) string { return i.st.Get(id) }\n\nfunc Run() {\n\tmem := store.NewMem()\n\t_ = store.Count(mem)\n}\n";
    let gomod = "module example.com/m\n\ngo 1.22\n";
    let (_, v, text) = impact_sides(
        "g7_iface_convert",
        &[
            ("go.mod", Some(gomod), Some(gomod)),
            ("store/store.go", Some(&old), Some(&new)),
            ("app/app.go", Some(app), Some(app)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "app/app.go", 7), "{text}");
    assert!(listed_at(&v, "app/app.go", 10), "{text}");
    assert!(listed_at(&v, "app/app.go", 11), "{text}");
}

// R7: a Rust method call on a receiver of unknown type is listed.
#[test]
fn rust_unknown_receiver_is_listed() {
    let lib = |sig: &str| format!("pub struct Ledger;\n\nimpl Ledger {{\n    {sig} {{}}\n}}\n");
    let app = "use crate::ledger::Ledger;\n\npub fn run(s: &str, l: &Ledger) {\n    l.settle_all(1);\n    let x = serde_json::from_str(s).unwrap();\n    x.settle_all(1);\n}\n";
    let (_, v, text) = impact_sides(
        "r7_unknown_recv",
        &[
            (
                "src/ledger.rs",
                Some(&lib("pub fn settle_all(&self, n: u8)")),
                Some(&lib("pub fn settle_all(&self, n: u8, all: bool)")),
            ),
            ("src/app.rs", Some(app), Some(app)),
            (
                "src/lib.rs",
                Some("pub mod app;\npub mod ledger;\n"),
                Some("pub mod app;\npub mod ledger;\n"),
            ),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/app.rs", 4), "{text}");
    assert!(listed_at(&v, "src/app.rs", 6), "{text}");
}

// A removed `impl Trait for T`: calls through the trait reach `T`'s methods no more.
#[test]
fn rust_removed_trait_impl_leaves_the_calls_through_the_trait() {
    let imp = "\nimpl Describe for Prio {\n    fn name(&self) -> String {\n        String::new()\n    }\n}\n";
    let text = |imp: &str| {
        format!(
            "use crate::prio::Prio;\n\npub trait Describe {{\n    fn name(&self) -> String;\n    fn describe(&self) -> String {{\n        self.name()\n    }}\n}}\n{imp}"
        )
    };
    let prio = "pub struct Prio;\n";
    let app = "use crate::prio::Prio;\nuse crate::text::Describe;\n\npub fn run(p: Prio, d: &dyn Describe) {\n    p.name();\n    d.name();\n}\n";
    let lib = "pub mod app;\npub mod prio;\npub mod text;\n";
    let (_, v, out) = impact_sides(
        "r8_removed_impl",
        &[
            ("src/text.rs", Some(&text(imp)), Some(&text(""))),
            ("src/prio.rs", Some(prio), Some(prio)),
            ("src/app.rs", Some(app), Some(app)),
            ("src/lib.rs", Some(lib), Some(lib)),
        ],
        "impact diff:change.diff",
    );
    assert!(out.contains("## Target: `Prio.name` [removed]"), "{out}");
    assert!(!listed_at(&v, "src/app.rs", 6), "{out}");
    assert!(!listed_at(&v, "src/text.rs", 6), "{out}");
    // `Prio` has no `name` left: its own call stops compiling.
    assert!(listed_at(&v, "src/app.rs", 5), "{out}");
}

// A removed field puts its type back for the field alone: the live `Prio` still implements
// `Describe`, so a call through the trait is listed under the changed signature.
#[test]
fn rust_removed_field_keeps_the_type_s_traits() {
    let prio = |b: &str, x: &str| {
        format!(
            "use crate::text::Describe;\n\npub struct Prio {{\n    pub a: u8,\n{b}}}\n\nimpl Describe for Prio {{\n    fn name(&self{x}) -> String {{\n        String::new()\n    }}\n}}\n"
        )
    };
    let text = "pub trait Describe {\n    fn name(&self) -> String;\n}\n";
    let app = "use crate::prio::Prio;\nuse crate::text::Describe;\n\npub fn run(p: Prio, d: &dyn Describe) {\n    p.name();\n    d.name();\n}\n";
    let lib = "pub mod app;\npub mod prio;\npub mod text;\n";
    let (_, v, out) = impact_sides(
        "r8_removed_field_traits",
        &[
            (
                "src/prio.rs",
                Some(&prio("    pub b: u8,\n", "")),
                Some(&prio("", ", x: u8")),
            ),
            ("src/text.rs", Some(text), Some(text)),
            ("src/app.rs", Some(app), Some(app)),
            ("src/lib.rs", Some(lib), Some(lib)),
        ],
        "impact diff:change.diff",
    );
    assert!(listed_at(&v, "src/app.rs", 5), "{out}");
    assert!(listed_at(&v, "src/app.rs", 6), "{out}");
}

// A constructor named like another package's (`mem.New`, `app.New`) does not hide the literal the
// other one builds: the implementor is still listed where it is converted.
#[test]
fn go_same_named_constructors_keep_the_implementor_site() {
    let store = |get: &str| format!("package store\n\ntype Store interface {{\n\t{get}\n}}\n");
    let mem = "package mem\n\ntype Mem struct{}\n\nfunc (m *Mem) Get(id int) string { return \"\" }\n\nfunc New() *Mem { return &Mem{} }\n";
    let app = "package app\n\nimport (\n\t\"example.com/m/mem\"\n\t\"example.com/m/store\"\n)\n\ntype App struct {\n\tst store.Store\n}\n\nfunc New() *App {\n\treturn &App{st: &mem.Mem{}}\n}\n";
    let gomod = "module example.com/m\n\ngo 1.22\n";
    let (_, _, text) = impact_sides(
        "g8_ctor_names",
        &[
            ("go.mod", Some(gomod), Some(gomod)),
            (
                "store/store.go",
                Some(&store("Get(id int) string")),
                Some(&store("Get(id int, strict bool) string")),
            ),
            ("mem/mem.go", Some(mem), Some(mem)),
            ("app/app.go", Some(app), Some(app)),
        ],
        "impact diff:change.diff",
    );
    assert!(text.contains("app/app.go:13 `Mem`"), "{text}");
}

// `common.New API key` is one key where a configuration file has it, not three symbols.
#[test]
fn a_typed_key_with_spaces_is_one_target() {
    let json = "{\n  \"common\": {\n    \"New API key\": \"New\"\n  }\n}\n";
    let ts = "export function l4(t: any) { return t(\"common.New API key\"); }\n";
    let files = [
        ("en.json", Some(json), Some(json)),
        ("a.ts", Some(ts), Some(ts)),
    ];
    let (_, _, text) = impact_sides(
        "key_with_spaces",
        &files,
        "impact common.New API key depth=1",
    );
    assert!(text.contains("## Target: `common.New API key`"), "{text}");
    assert!(text.contains("a.ts:1 `l4`"), "{text}");
}
