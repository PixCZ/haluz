//! Arguments and arity: whether a call's arguments fit a definition's parameters.

use super::*;
use crate::ir::{PrimitiveType, cs_delegate_sig};

impl QuerySession {
    pub(super) fn match_call_args(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        expected: &[String],
        variadic: bool,
    ) -> Option<Confidence> {
        if variadic && !expected.is_empty() {
            if call.args.len() + 1 < expected.len() {
                return None;
            }
        } else if call.args.len() != expected.len() {
            return None;
        }

        let mut all_known = true;
        for (idx, arg) in call.args.iter().enumerate() {
            // `M(b: x)` binds by name; positional expected types cannot judge it.
            if matches!(arg, ArgExpr::Named { .. }) {
                all_known = false;
                continue;
            }
            let exp_idx = if variadic && idx >= expected.len() {
                expected.len() - 1
            } else {
                idx
            };
            let exp = &expected[exp_idx];
            // A declared `Set<String> all` passes the set, not the `String` it holds.
            let wrapper = match arg {
                ArgExpr::Ident(n) => self
                    .receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        &ReceiverExpr::Ident(n.clone()),
                    )
                    .map(|raw| TypeRef::from_raw(&raw))
                    .filter(|t| t.unwrapped.is_some())
                    .map(|t| t.base),
                _ => None,
            };
            match wrapper.or_else(|| self.resolve_arg_type(file_path, facts, call, arg)) {
                Some(actual) => {
                    if !types_compatible(&actual, exp) {
                        if self.is_subtype_of(&actual, exp) {
                            // A subtype is an `exp`: `mockAuth(SimpleGrantedAuthority)` for
                            // `mockAuth(GrantedAuthority...)`.
                        } else if self.is_unrelated_unknown(&actual, exp) {
                            // A type outside the repo: its supertypes are not known.
                            all_known = false;
                        } else {
                            return None;
                        }
                    }
                }
                None => {
                    all_known = false;
                }
            }
        }
        Some(if all_known {
            Confidence::Exact
        } else {
            Confidence::Probable
        })
    }

    /// Whether C# method `def` can take `call`: its arity fits and no argument of known type
    /// is plainly unconvertible to its parameter (`Challenge(props, scheme)` with an
    /// `AuthenticationProperties` against `string`). `recv.Ext(..)` fills the `this` parameter.
    pub(super) fn cs_def_accepts(
        call: &CallSite,
        def: &SymbolDef,
        arg_types: &[Option<String>],
    ) -> bool {
        let n = call.args.len();
        let ext = def.trait_name.is_some();
        'shift: for shift in 0..=usize::from(ext) {
            if !arity_fits(def, n + shift) {
                continue;
            }
            for (i, arg) in call.args.iter().enumerate() {
                let param = match arg {
                    ArgExpr::Named { name, .. } => {
                        def.params.iter().find(|p| eq_name(&p.name, name, true))
                    }
                    // Positional extras beyond the list land in `params T[] rest`.
                    _ => def
                        .params
                        .get(i + shift)
                        .or_else(|| def.params.last().filter(|p| p.is_variadic)),
                };
                if let Some(param) = param
                    && let Some(actual) = arg_types[i].as_deref()
                    && !cs_param_accepts(param, actual)
                {
                    continue 'shift;
                }
            }
            return true;
        }
        false
    }

    pub(super) fn resolve_arg_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        arg: &ArgExpr,
    ) -> Option<String> {
        match arg {
            ArgExpr::Literal(p) => Some(p.canonical_name().to_string()),
            ArgExpr::Constructed(t) => Some(self.pinned_name(facts, t)),
            ArgExpr::Ident(name) => self
                .resolve_ident_type(
                    file_path,
                    facts,
                    call.enclosing_symbol,
                    call.enclosing_type.as_deref(),
                    call.byte_offset,
                    name,
                    0,
                )
                .map(|(ty, _)| ty),
            ArgExpr::Call {
                receiver,
                method,
                arg_count,
            } => self.resolve_call_return_type(
                file_path,
                facts,
                call.enclosing_symbol,
                call.enclosing_type.as_deref(),
                call.byte_offset,
                receiver.as_deref(),
                method,
                *arg_count,
                0,
            ),
            ArgExpr::Lambda { .. } | ArgExpr::Unknown => None,
            ArgExpr::Named { value, .. } => self.resolve_arg_type(file_path, facts, call, value),
        }
    }
}

/// The declared type of argument `i`: its parameter's, or an element of a trailing rest
/// parameter (TS `...hs: [H<A>, H<B> & M]` by position, `...hs: H[]` any).
pub(super) fn arg_param_type(params: &[ParamDef], i: usize) -> Option<TypeRef> {
    let last = params.len().checked_sub(1)?;
    let p = params.get(i.min(last))?;
    let raw = p.type_ref.as_ref()?.raw.trim();
    if !p.is_variadic {
        return (i <= last).then(|| p.type_ref.clone())?;
    }
    if let Some(tuple) = raw.strip_prefix('[').and_then(|r| r.strip_suffix(']')) {
        let elem = *split_top_level(tuple, ',').get(i.checked_sub(last)?)?;
        return Some(TypeRef::from_raw(split_top_level(elem, '&').first()?));
    }
    Some(TypeRef::from_raw(raw.strip_suffix("[]").unwrap_or(raw)))
}

pub(super) fn def_matches_arg_types(sym: &SymbolDef, expected: &[String]) -> bool {
    let variadic = sym.params.last().is_some_and(|p| p.is_variadic);
    if variadic {
        if expected.len() + 1 < sym.params.len() {
            return false;
        }
    } else if sym.params.len() != expected.len() {
        return false;
    }
    for (idx, exp) in expected.iter().enumerate() {
        let p_idx = if variadic && idx >= sym.params.len() {
            sym.params.len() - 1
        } else {
            idx
        };
        // `Collection<String> parts` is asked for as `Collection`.
        if let Some(tr) = &sym.params[p_idx].type_ref
            && !types_compatible(tr.effective_type(), exp)
            && !types_compatible(&tr.base, exp)
        {
            return false;
        }
    }
    true
}

/// The primitive a C# parameter demands (`params int[] xs` takes `int`): only primitive
/// parameters are judged, as user types rarely convert implicitly to `string`/`int`.
pub(super) fn cs_primitive_param(param: &ParamDef) -> Option<&'static str> {
    let ty = normalize_type_name(param.type_ref.as_ref()?.effective_type());
    let target = if param.is_variadic {
        ty.strip_suffix("[]").unwrap_or(&ty)
    } else {
        &ty
    };
    canonical_primitive_name(&normalize_type_name(target))
}

/// Whether a C# value of `actual` may pass as `param`; among primitives only `string`/`bool`
/// mismatches are judged (numbers widen implicitly).
pub(super) fn cs_param_accepts(param: &ParamDef, actual: &str) -> bool {
    let Some(p) = cs_primitive_param(param) else {
        return true;
    };
    let a = normalize_type_name(actual);
    match canonical_primitive_name(&a) {
        Some(pa) => pa == p || ![pa, p].iter().any(|t| matches!(*t, "string" | "bool")),
        None => {
            matches!(a.as_str(), "null" | "object" | "Object" | "dynamic" | "var")
                || is_type_param(&a)
        }
    }
}

pub(super) fn types_compatible(actual: &str, expected: &str) -> bool {
    let a = normalize_type_name(actual);
    let e = normalize_type_name(expected);
    if a == e {
        return true;
    }
    if a == "null" {
        return canonical_primitive_name(&e).is_none();
    }
    if let (Some(ca), Some(ce)) = (canonical_primitive_name(&a), canonical_primitive_name(&e)) {
        return ca == ce;
    }
    false
}

fn squeeze(s: &str) -> String {
    s.split_whitespace().collect()
}

/// Whether the signature query `raw` spells `def` exactly as declared: its parameter types with
/// their passing mode (`int[]`, `List<T>`, `ref int`) and the number of its type parameters
/// (§7.6), spaces aside.
pub(super) fn cs_spells(raw: &str, def: &SymbolDef) -> bool {
    let Some((head, args)) = raw
        .find('(')
        .zip(raw.rfind(')'))
        .and_then(|(o, c)| Some((raw.get(..o)?, raw.get(o + 1..c)?)))
    else {
        return false;
    };
    let arity = (head.trim_end().strip_suffix('>'))
        .and_then(|h| h.rsplit_once('<'))
        .map_or(0, |(_, list)| list.split(',').count());
    let want: Vec<String> = split_top_level(args, ',')
        .into_iter()
        .map(squeeze)
        .filter(|s| !s.is_empty())
        .collect();
    (def.signature.ends_with("...") || arity == cs_tparams(def).0.len())
        && want.len() == def.params.len()
        && def.params.iter().zip(&want).all(|(p, w)| {
            (p.type_ref.as_ref()).is_some_and(|t| squeeze(&format!("{}{}", p.mode, t.raw)) == *w)
        })
}

/// The class that declares a C# method: an extension method's static class, not the type it extends.
pub(super) fn cs_declaring(s: &SymbolDef) -> Option<&str> {
    s.trait_name.as_deref().or(s.owner_type.as_deref())
}

/// One C# overload a signature query (`Ov.F(A)`) competes among.
#[derive(Clone)]
pub(super) struct CsOverload {
    pub(super) def: SymbolDef,
    /// The query names it.
    pub(super) queried: bool,
    /// Only code inside its own type may call it.
    pub(super) private: bool,
}

/// How one overload takes a call: per argument the parameter type it lands in, whether that is
/// the argument's own type (identity) and whether it is a bare type parameter.
struct CsFit {
    slots: Vec<(String, bool, bool)>,
    /// No conversion was left unknown.
    sure: bool,
    generic: bool,
    expanded: bool,
    defaults: bool,
}

const CS_SIMPLE: [&str; 14] = [
    "sbyte", "byte", "short", "ushort", "int", "uint", "long", "ulong", "char", "float", "double",
    "decimal", "bool", "string",
];

/// A C# type name without `?` and `System.`, a framework name as its keyword.
fn cs_name(t: &str) -> &str {
    let t = t.strip_suffix('?').unwrap_or(t);
    match t.strip_prefix("System.").unwrap_or(t) {
        "SByte" => "sbyte",
        "Byte" => "byte",
        "Int16" => "short",
        "UInt16" => "ushort",
        "Int32" => "int",
        "UInt32" => "uint",
        "Int64" => "long",
        "UInt64" => "ulong",
        "Char" => "char",
        "Single" => "float",
        "Double" => "double",
        "Decimal" => "decimal",
        "Boolean" => "bool",
        "String" => "string",
        "Object" => "object",
        t => t,
    }
}

/// C# §10.2.3: the implicit numeric conversions.
fn cs_widens(from: &str, to: &str) -> bool {
    let to_any: &[&str] = match from {
        "sbyte" => &["short", "int", "long", "float", "double", "decimal"],
        "byte" => &[
            "short", "ushort", "int", "uint", "long", "ulong", "float", "double", "decimal",
        ],
        "short" => &["int", "long", "float", "double", "decimal"],
        "ushort" | "char" => &["int", "uint", "long", "ulong", "float", "double", "decimal"],
        "int" => &["long", "float", "double", "decimal"],
        "uint" => &["long", "ulong", "float", "double", "decimal"],
        "long" | "ulong" => &["float", "double", "decimal"],
        "float" => &["double"],
        _ => &[],
    };
    to_any.contains(&to) || (from == "char" && to == "ushort")
}

/// The method's own type parameters and what follows them, read from its signature
/// (`Gn<T, U>(T a) where T : I` -> `T`, `U` and `(T a) where T : I`). Takes the occurrence of
/// `Name<..>` that the parameter list follows (`Maybe<T> Maybe<T>(T v)` has two).
fn cs_tparams(def: &SymbolDef) -> (Vec<&str>, &str) {
    let open = format!("{}<", def.name);
    def.signature
        .match_indices(&open)
        .find_map(|(i, _)| {
            let (list, rest) = def.signature.get(i + open.len()..)?.split_once('>')?;
            rest.trim_start()
                .starts_with('(')
                .then(|| (list.split(',').map(str::trim).collect(), rest))
        })
        .unwrap_or_default()
}

/// C# §7.5.2: a class or struct member declared `private` or with no access modifier.
pub(super) fn cs_private(f: &FileFacts, s: &SymbolDef) -> bool {
    let head = s.signature.split('(').next().unwrap_or("");
    let has = |w: &str| head.split_whitespace().any(|t| t == w);
    let in_class = f.types.iter().any(|t| {
        Some(t.name.as_str()) == cs_declaring(s)
            && matches!(t.kind, TypeKind::Class | TypeKind::Struct)
    });
    // An attribute or an explicit interface member (`void I.M()`) in the head: not judged.
    in_class
        && !head.contains(['[', '.'])
        && !["public", "protected", "internal"].iter().any(|w| has(w))
}

/// Whether the method is declared `override` (also `sealed override`, `abstract override`);
/// `None` when its head is not read (`void I.M()`, a name not followed by `(` or `<`).
fn cs_overrides(s: &SymbolDef) -> Option<bool> {
    let head = [format!(" {}(", s.name), format!(" {}<", s.name)]
        .iter()
        .find_map(|m| s.signature.split_once(m.as_str()))?
        .0;
    Some(head.split_whitespace().any(|w| w == "override"))
}

/// `void I.M()`: an explicit interface member; lookup on its class does not find it (§19.6.2).
fn cs_explicit_member(s: &SymbolDef) -> bool {
    [format!(".{}(", s.name), format!(".{}<", s.name)]
        .iter()
        .any(|m| s.signature.contains(m.as_str()))
}

impl QuerySession {
    /// The types of a call's arguments as written; `None` where the source does not say.
    fn cs_arg_types(&self, facts: &FileFacts, call: &CallSite) -> Vec<Option<String>> {
        call.args
            .iter()
            .map(|a| {
                let a = match a {
                    ArgExpr::Named { value, .. } => value.as_ref(),
                    a => a,
                };
                let t = match a {
                    // An unsuffixed real literal is a `double`.
                    ArgExpr::Literal(PrimitiveType::Float) => Some("double".to_string()),
                    ArgExpr::Literal(p) => Some(p.canonical_name().to_string()),
                    ArgExpr::Constructed(t) => Some(t.clone()),
                    ArgExpr::Ident(n) => self.receiver_declared_type(
                        facts,
                        call.enclosing_symbol,
                        call.enclosing_type.as_deref(),
                        call.byte_offset,
                        &ReceiverExpr::Ident(n.clone()),
                    ),
                    // shortcut: a call's result is not typed here; such a call stays listed as
                    // probable. Type it when a real miss shows up.
                    _ => None,
                };
                t.map(|t| squeeze(&t))
                    .filter(|t| !matches!(t.as_str(), "var" | "dynamic"))
            })
            .collect()
    }

    /// Whether repo type `t` is `p` or derives from it; `None` when part of `t`'s ancestry is not
    /// loaded.
    pub(super) fn cs_subtype(&self, t: &str, p: &str) -> Option<bool> {
        let (mut stack, mut seen, mut complete) = (vec![t.to_string()], HashSet::new(), true);
        while let Some(x) = stack.pop() {
            if x == p {
                return Some(true);
            }
            if !seen.insert(x.clone()) || seen.len() > 32 {
                continue;
            }
            let mut found = false;
            for td in self
                .files
                .values()
                .flat_map(|f| &f.types)
                .filter(|td| td.name == x)
            {
                found = true;
                stack.extend(td.supertypes.iter().map(|s| normalize_type_name(s)));
            }
            complete &= found;
        }
        complete.then_some(false)
    }

    /// C# §10.2: whether a value of type `t` converts implicitly to `p` (both as written, no
    /// spaces); `None`: not known here.
    fn cs_converts(&self, t: &str, p: &str) -> Option<bool> {
        let nullable = p.ends_with('?');
        let (t, p) = (cs_name(t), cs_name(p));
        let simple = |x: &str| CS_SIMPLE.contains(&x);
        if t == p || matches!(p, "object" | "dynamic") {
            return Some(true);
        }
        if t == "object" {
            return Some(false);
        }
        if t == "null" {
            return Some(nullable || p == "string" || !simple(p));
        }
        match (t.strip_suffix("[]"), p.strip_suffix("[]")) {
            // Arrays are covariant for reference elements only.
            (Some(a), Some(b)) => {
                return if simple(cs_name(a)) || simple(cs_name(b)) {
                    Some(false)
                } else {
                    self.cs_converts(a, b)
                };
            }
            (None, Some(_)) => return Some(false),
            (Some(_), None) => return if simple(p) { Some(false) } else { None },
            (None, None) => {}
        }
        if simple(t) && simple(p) {
            // A constant `int` also fits the smaller and unsigned types; its value is not read.
            if t == "int" && matches!(p, "sbyte" | "byte" | "short" | "ushort" | "uint" | "ulong") {
                return None;
            }
            return Some(cs_widens(t, p));
        }
        let (bt, bp) = (normalize_type_name(t), normalize_type_name(p));
        let kind = |n: &str| {
            self.files
                .values()
                .flat_map(|f| &f.types)
                .find(|td| td.name == n)
                .map(|td| td.kind)
        };
        // shortcut: a user-defined `implicit operator` is not followed; a type declared in a file
        // that has one is unknown.
        let converts = |n: &str| {
            self.files.values().any(|f| {
                f.types.iter().any(|td| td.name == n)
                    && f.symbols
                        .iter()
                        .any(|s| s.signature.contains("implicit operator"))
            })
        };
        if converts(&bt) || converts(&bp) {
            return None;
        }
        if simple(t) || simple(p) {
            // A simple type and a type of the repo do not convert; the constant `0` is any enum.
            return match kind(if simple(t) { &bp } else { &bt }) {
                Some(TypeKind::Enum) if t == "int" => None,
                Some(_) => Some(false),
                None => None,
            };
        }
        // One generic type with other arguments: variance is not judged.
        if bt == bp {
            return None;
        }
        if self.cs_subtype(&bt, &bp) == Some(true) {
            return Some(true);
        }
        if self.cs_subtype(&bp, &bt) == Some(true) {
            return Some(false);
        }
        self.cs_subtype(&bt, &bp)
    }

    /// Whether an argument of type `t` fits parameter type `p` of a method with type parameters
    /// `tps`, and whether `p` is then `t` itself.
    fn cs_takes(&self, t: &str, p: &str, tps: &[&str]) -> (Option<bool>, bool) {
        if p.split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|w| tps.contains(&w))
        {
            // A type parameter is inferred as the argument's type (`T`, `List<T>` from a
            // `List<int>`); `null` infers nothing.
            let fits = t != "null"
                && (tps.contains(&p)
                    || (normalize_type_name(t) == normalize_type_name(p)
                        && t.ends_with("[]") == p.ends_with("[]")));
            return (fits.then_some(true), fits);
        }
        let ok = self.cs_converts(t, p);
        (ok, ok == Some(true) && cs_name(t) == cs_name(p))
    }

    /// §12.6.4.2: how `def` is applicable to `call`; `None` when it is not.
    fn cs_fit(&self, call: &CallSite, def: &SymbolDef, types: &[Option<String>]) -> Option<CsFit> {
        let n = call.args.len();
        if !arity_fits(def, n) {
            return None;
        }
        let (tps, rest) = cs_tparams(def);
        // §12.6.4.2: written type arguments pick the methods with that many type parameters.
        // Without them every type parameter is inferred (§12.6.3), so the parameter list has to
        // mention it. A signature `compact_signature` cut (`...`) is not judged. The list is read
        // from the signature: a constrained parameter's `type_ref` is its bound, not `T`.
        if !def.signature.ends_with("...") {
            let list = rest.split(" where ").next().unwrap_or(rest);
            let inferable = |tp: &&str| {
                list.split(|c: char| !c.is_alphanumeric() && c != '_')
                    .any(|w| w == *tp)
            };
            let fits = match call.type_args {
                0 => tps.iter().all(inferable),
                n => n == tps.len(),
            };
            if !fits {
                return None;
            }
        }
        let defaults = n < def.params.iter().filter(|p| !p.is_variadic).count();
        let mut fit = CsFit {
            slots: Vec::new(),
            sure: true,
            generic: !tps.is_empty(),
            expanded: false,
            defaults,
        };
        for (i, arg) in call.args.iter().enumerate() {
            let param = match arg {
                ArgExpr::Named { name, .. } => def.params.iter().find(|p| p.name == *name)?,
                _ => def
                    .params
                    .get(i)
                    .or_else(|| def.params.last().filter(|p| p.is_variadic))?,
            };
            // §12.6.4.2: `ref x`/`out x` goes to a `ref`/`out` parameter and nothing else does;
            // an `in` parameter takes either form.
            // shortcut: `ref` is not told from `out` (overloads may not differ only in that) and
            // `in x` counts as plain; record the word per argument if a miss shows up.
            if i < 32
                && param.mode != "in"
                && ((call.ref_args >> i) & 1 == 1) != matches!(param.mode, "ref" | "out")
            {
                return None;
            }
            let (Some(p), t) = (
                param.type_ref.as_ref().map(|r| squeeze(&r.raw)),
                types.get(i).and_then(|t| t.as_deref()),
            ) else {
                fit.sure = false;
                fit.slots.push((String::new(), false, false));
                continue;
            };
            // §10.7: an anonymous function converts to a delegate type with as many parameters; a
            // body that gives no value needs one without a result, a body that is a value needs
            // one with a result. The value is not checked against that result, so such a fit is
            // not sure.
            let written = match arg {
                ArgExpr::Named { value, .. } => value.as_ref(),
                a => a,
            };
            if let ArgExpr::Lambda { params, value } = written
                && let Some((ps, ret)) = cs_delegate_sig(&p)
            {
                if ps.len() != *params || value.is_some_and(|v| v != ret.is_some()) {
                    return None;
                }
                let void = *value == Some(false);
                fit.sure &= void;
                fit.slots.push((p, void, false));
                continue;
            }
            // `params T[]` takes the array itself (normal form) or one element (expanded form).
            let normal = !param.is_variadic
                || (n == def.params.len()
                    && t.is_some_and(|t| self.cs_takes(t, &p, &tps).0 == Some(true)));
            let p = if normal {
                p
            } else {
                fit.expanded = true;
                p.strip_suffix("[]").unwrap_or(&p).to_string()
            };
            let (ok, same) = t.map_or((None, false), |t| self.cs_takes(t, &p, &tps));
            match ok {
                Some(false) => return None,
                None => fit.sure = false,
                Some(true) => {}
            }
            let bare = tps.contains(&p.as_str());
            fit.slots.push((p, same, bare));
        }
        Some(fit)
    }

    /// §12.6.4.3: `d` is a better function member than `c`.
    fn cs_better(&self, d: &CsFit, c: &CsFit) -> bool {
        let mut won = false;
        for ((dp, dsame, _), (cp, csame, _)) in d.slots.iter().zip(&c.slots) {
            match (dsame, csame) {
                (true, true) => {}
                (true, false) => won = true,
                (false, true) => return false,
                (false, false) if dp == cp => {}
                // §12.6.4.7: of two targets the one that converts to the other is better;
                // anything else is not decided here.
                (false, false) => match (self.cs_converts(dp, cp), self.cs_converts(cp, dp)) {
                    (Some(true), Some(false)) => won = true,
                    _ => return false,
                },
            }
        }
        if won {
            return true;
        }
        // Equal parameter types: non-generic first, then the normal form, then no default used,
        // then no bare type parameter.
        for (dh, ch) in [
            (d.generic, c.generic),
            (d.expanded, c.expanded),
            (d.defaults, c.defaults),
        ] {
            if dh != ch {
                return ch;
            }
        }
        let bare = |f: &CsFit, g: &CsFit| f.slots.iter().zip(&g.slots).any(|(a, b)| a.2 && !b.2);
        bare(c, d) && !bare(d, c)
    }

    /// C# §12.8.10.3: an extension method is tried only when no instance method takes the call.
    /// Whether a method of `ty` or of a loaded base does; `None` when the argument types leave it open.
    // shortcut: a base whose file is not loaded is not seen (the call stays as it was); load the
    // hierarchy if misses show up.
    pub(super) fn cs_instance_takes(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        ty: &str,
    ) -> Option<bool> {
        let types = self.cs_arg_types(facts, call);
        let mut open = false;
        for f in self.files.values().filter(|f| f.lang == LangId::CSharp) {
            for s in &f.symbols {
                let Some(o) = s.owner_type.as_deref() else {
                    continue;
                };
                let own = s.kind == SymbolKind::Method
                    && s.trait_name.is_none()
                    && s.name == call.callee_name
                    && (o == ty || self.cs_subtype(ty, o) == Some(true));
                // §7.5: a private method is a candidate only inside its type.
                if !own || (cs_private(f, s) && call.enclosing_type.as_deref() != Some(o)) {
                    continue;
                }
                match self.cs_fit(call, s, &types) {
                    Some(fit) if fit.sure => return Some(true),
                    Some(_) => open = true,
                    None => {}
                }
            }
        }
        (!open).then_some(false)
    }

    /// C# §12.5, §12.6.4.2, §15.6.5: what a call on a receiver of type `recv` is to the methods
    /// `own` that `owner` declares, `recv` being another type of `owner`'s hierarchy.
    /// `Some(true)`: lookup starts at `recv`, no type from `recv` up to `owner` declares a method
    /// that could take the call, so it binds to `owner`'s own: an inherited member.
    /// `Some(false)`: `owner`'s method is not what runs. Down: a type from `recv` up to `owner`
    /// declares a method that takes the call (it hides the inherited one, or overrides it and runs
    /// in its place). Up: `recv` is a base class of `owner`, the call binds in `recv`, and `own`
    /// holds no `override` (a method that hides or only shares the name is not reached).
    /// `None`: not decided; the call stays a hierarchy row.
    // shortcut: a member of another kind hiding the method (a delegate field of that name) and a
    // hiding method less accessible than the hidden one are not seen. "No type declares one"
    // trusts the query's file scan: `owner_candidates` loads every file that names the method and a
    // hierarchy type, except for type names under three letters, a part of a type found in its
    // last round, and a truncated scan; the first and the last are refused below.
    // shortcut: every loaded C# symbol is read per call, as in `cs_instance_takes`; build a
    // per-query table of the methods by owner if a large hierarchy shows up in query time.
    pub(super) fn cs_inherited_binding(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &str,
        owner: &str,
        own: &[&SymbolDef],
    ) -> Option<bool> {
        if own.is_empty() || recv == owner {
            return None;
        }
        let kinds = |name: &str| -> Vec<TypeKind> {
            self.files
                .values()
                .filter(|f| f.lang == LangId::CSharp)
                .flat_map(|f| &f.types)
                .filter(|t| t.name == name)
                .map(|t| t.kind)
                .collect()
        };
        let all = |ks: &[TypeKind], k: TypeKind| !ks.is_empty() && ks.iter().all(|x| *x == k);
        let (rk, ok) = (kinds(recv), kinds(owner));
        // Up: through a base class only an `override` runs. The call has to bind in the base
        // (a receiver type inferred too wide has no such method: that row is kept).
        if self.cs_subtype(owner, recv) == Some(true) {
            let hidden = all(&rk, TypeKind::Class)
                && own.iter().all(|s| cs_overrides(s) == Some(false))
                && self.cs_instance_takes(facts, call, recv) == Some(true);
            return hidden.then_some(false);
        }
        // Down, class under class or interface under interface. A class under an interface member
        // is not judged (lookup on a class never reads its interfaces; owner decision pending).
        let alike = (all(&rk, TypeKind::Class) && all(&ok, TypeKind::Class))
            || (all(&rk, TypeKind::Interface) && all(&ok, TypeKind::Interface));
        if !alike || self.cs_subtype(recv, owner) != Some(true) {
            return None;
        }
        // The types from `recv` up to, not including, `owner`.
        let mut between: Vec<String> = Vec::new();
        let mut stack = vec![recv.to_string()];
        while let Some(t) = stack.pop() {
            if t == owner || between.contains(&t) || self.cs_subtype(&t, owner) != Some(true) {
                continue;
            }
            for f in self.files.values().filter(|f| f.lang == LangId::CSharp) {
                for td in f.types.iter().filter(|td| td.name == t) {
                    stack.extend(td.supertypes.iter().map(|s| normalize_type_name(s)));
                }
            }
            between.push(t);
        }
        let types = self.cs_arg_types(facts, call);
        let mut open: Vec<&SymbolDef> = Vec::new();
        for f in self.files.values().filter(|f| f.lang == LangId::CSharp) {
            for s in &f.symbols {
                let Some(o) = s.owner_type.as_deref() else {
                    continue;
                };
                let found = s.kind == SymbolKind::Method
                    && s.trait_name.is_none()
                    && s.name == call.callee_name
                    && between.iter().any(|b| b == o)
                    && !cs_explicit_member(s)
                    // §7.5: a private method is a candidate only inside its type.
                    && !(cs_private(f, s) && call.enclosing_type.as_deref() != Some(o));
                if !found {
                    continue;
                }
                match self.cs_fit(call, s, &types) {
                    Some(fit) if fit.sure => return Some(false),
                    Some(_) => open.push(s),
                    None => {}
                }
            }
        }
        if !open.is_empty() {
            // Not every conversion is known. Still decided when each queried method the call could
            // bind to is declared again below with the same parameters (an override, or a method
            // hiding it): whichever it is, the one below runs.
            let spelled = |s: &SymbolDef| -> Vec<(Option<String>, &'static str)> {
                s.params
                    .iter()
                    .map(|p| (p.type_ref.as_ref().map(|t| squeeze(&t.raw)), p.mode))
                    .collect()
            };
            let fitting: Vec<&&SymbolDef> = own
                .iter()
                .filter(|q| self.cs_fit(call, q, &types).is_some())
                .collect();
            let again = !fitting.is_empty()
                && fitting
                    .iter()
                    .all(|q| open.iter().any(|c| spelled(c) == spelled(q)));
            return again.then_some(false);
        }
        (self.truncated_files == 0 && between.iter().all(|t| t.len() >= 3)).then_some(true)
    }

    /// C# §12.8.12.4: which indexer of `owner` (its own or a loaded base's) the subscript of
    /// `recv[..]` picks, as the type that indexer declares. Outer `None`: `owner` has no two
    /// indexers of different types, there is nothing to pick. Inner `None`: the subscript was
    /// not found, or its types, as far as they are known, do not decide.
    // shortcut: the subscript is the first `this` site on that receiver at or after `call` in
    // the same method, so `(c ? p[1] : p["k"])` reads `[1]` for both operands; carry the
    // subscript in `ReceiverExpr::Element` when that shows up.
    pub(super) fn cs_indexer(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        recv: &ReceiverExpr,
        owner: &str,
    ) -> Option<Option<String>> {
        let defs: Vec<(&FileFacts, &SymbolDef)> = self
            .files
            .values()
            .filter(|f| f.lang == LangId::CSharp)
            .flat_map(|f| f.symbols.iter().map(move |s| (f, s)))
            .filter(|(_, s)| {
                s.kind == SymbolKind::Method
                    && s.name == "this"
                    && s.owner_type
                        .as_deref()
                        .is_some_and(|o| o == owner || self.cs_subtype(owner, o) == Some(true))
            })
            .collect();
        let ty = |s: &SymbolDef| s.return_type.as_ref().map(|t| squeeze(&t.raw));
        let first = ty(defs.first()?.1);
        if defs.iter().all(|(_, s)| ty(s) == first) {
            return None;
        }
        let Some(site) = facts
            .calls
            .iter()
            .filter(|c| {
                c.callee_name == "this"
                    && c.enclosing_symbol == call.enclosing_symbol
                    && c.byte_offset >= call.byte_offset
                    && c.receiver.as_ref() == Some(recv)
            })
            .min_by_key(|c| c.byte_offset)
        else {
            return Some(None);
        };
        let picked = (0..defs.len()).find(|&i| {
            let overloads: Vec<CsOverload> = defs
                .iter()
                .enumerate()
                .map(|(j, (f, s))| CsOverload {
                    def: (*s).clone(),
                    queried: i == j,
                    private: cs_private(f, s),
                })
                .collect();
            self.cs_binds(facts, site, &overloads) == Some(true)
        });
        Some(picked.and_then(|i| defs[i].1.return_type.as_ref().map(|t| t.raw.clone())))
    }

    /// C# §12.8.10.3: the extension methods of the call's own namespace are tried before imported
    /// ones. Whether one of them takes a `ty` receiver there while no queried def is declared there.
    // shortcut: namespaces as `namespace_at` reads them (the nearest `namespace` line above); outer
    // enclosing namespaces and `using` inside a namespace block are not ranked.
    pub(super) fn cs_nearer_extension(
        &self,
        path: &Path,
        call: &CallSite,
        ty: &str,
        defs: &[MatchedDef],
    ) -> bool {
        let here = self.home_at(path, LangId::CSharp, call.byte_offset);
        let home =
            |p: &Path, s: &SymbolDef| self.owner_home(p, s.trait_name.as_deref()?, Some(&s.span));
        if defs
            .iter()
            .any(|d| home(&d.path, &d.def).as_deref() == Some(here.as_str()))
        {
            return false;
        }
        self.files
            .values()
            .filter(|f| f.lang == LangId::CSharp)
            .any(|f| {
                f.symbols.iter().any(|s| {
                    s.name == call.callee_name
                        && s.owner_type.as_deref().is_some_and(|o| {
                            o == ty || extends_any(o) || self.cs_subtype(ty, o) == Some(true)
                        })
                        && home(&f.path, s).as_deref() == Some(here.as_str())
                })
            })
    }

    /// C# §12.6.4: whether `call` binds to an overload the signature query names rather than to
    /// a rival; `None` when the argument types known here do not decide it (the call is listed as
    /// probable).
    pub(super) fn cs_binds(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        overloads: &[CsOverload],
    ) -> Option<bool> {
        let types = self.cs_arg_types(facts, call);
        // §7.5: a private overload is a candidate only inside its type, nested types included.
        let reachable = |o: &&CsOverload| {
            let owner = cs_declaring(&o.def);
            !o.private
                || call.enclosing_type.as_deref() == owner
                || facts.types.iter().any(|t| {
                    Some(t.name.as_str()) == owner
                        && (t.span.start_byte..t.span.end_byte).contains(&call.byte_offset)
                })
        };
        let fits: Vec<(bool, CsFit)> = overloads
            .iter()
            .filter(reachable)
            .filter_map(|o| Some((o.queried, self.cs_fit(call, &o.def, &types)?)))
            .collect();
        // Which sides are present: (a queried overload, a rival).
        let sides = |qs: &mut dyn Iterator<Item = bool>| {
            qs.fold((false, false), |(q, r), x| (q || x, r || !x))
        };
        let decided = |s: (bool, bool)| match s {
            (true, false) => Some(true),
            (false, true) => Some(false),
            _ => None,
        };
        match sides(&mut fits.iter().map(|f| f.0)) {
            (true, true) => {}
            // Only one side fits; nothing fitting means a conversion these rules do not know:
            // keep the call, weak.
            s => return decided(s),
        }
        // An overload that takes every argument as its own type, as written, cannot be beaten.
        let perfect = |f: &CsFit| {
            f.sure && !f.generic && !f.expanded && !f.defaults && f.slots.iter().all(|s| s.1)
        };
        if fits.iter().any(|(_, f)| perfect(f)) {
            return decided(sides(
                &mut fits.iter().filter(|(_, f)| perfect(f)).map(|f| f.0),
            ));
        }
        if fits.iter().any(|(_, f)| !f.sure) {
            return None;
        }
        let top = fits
            .iter()
            .filter(|(_, c)| !fits.iter().any(|(_, d)| self.cs_better(d, c)));
        decided(sides(&mut top.map(|f| f.0)))
    }
}
