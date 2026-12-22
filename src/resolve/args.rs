//! Arguments and arity: whether a call's arguments fit a definition's parameters.

use super::*;
use crate::ir::{
    MOD_DEFAULT, MOD_EXPLICIT, MOD_INTERNAL, MOD_NO_BODY, MOD_OVERRIDE, MOD_PRIVATE, MOD_PROTECTED,
    MOD_PUBLIC, MOD_RECEIVER, MOD_STATIC, PrimitiveType, cs_delegate_sig,
};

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
            match self.call_arg_type(file_path, facts, call, arg) {
                Some(actual) => {
                    if !types_compatible(&actual, exp) {
                        if self.is_subtype_of(&actual, exp) {
                            // A subtype is an `exp`: `mockAuth(SimpleGrantedAuthority)` for
                            // `mockAuth(GrantedAuthority...)`.
                        } else if self.is_unrelated_unknown(&actual, exp) {
                            // A type outside the repo: its supertypes are not known.
                            all_known = false;
                        } else if facts.lang != LangId::Java {
                            return None;
                        } else {
                            match self.java_conv(&actual, exp, true) {
                                // JLS 5.3 loose invocation conversion (boxing, unboxing,
                                // widening).
                                Some(true) => {}
                                // A JDK supertype the repo cannot show: listed `probable`.
                                None if !squeeze(exp).ends_with(']') => all_known = false,
                                _ => return None,
                            }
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

    fn call_arg_type(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        arg: &ArgExpr,
    ) -> Option<String> {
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
        wrapper.or_else(|| self.resolve_arg_type(file_path, facts, call, arg))
    }

    /// JLS 5.3: whether a Java value of type `actual` converts to parameter type `param` in a
    /// strict (`loose == false`: identity, primitive widening, widening reference) or loose (also
    /// boxing, unboxing) invocation context. `None`: a type the repo does not declare.
    pub(super) fn java_conv(&self, actual: &str, param: &str, loose: bool) -> Option<bool> {
        if squeeze(param).ends_with(']') {
            return None;
        }
        // `resolve_arg_type` returns `PrimitiveType::canonical_name`: `string` -> `String`,
        // `bool` -> `boolean`; a floating literal reads `float` (the extractor does not tell
        // `1.0` from `1.0f`).
        let norm = |s: &str| match normalize_type_name(s).as_str() {
            "string" => "String".to_string(),
            "bool" => "boolean".to_string(),
            other => other.to_string(),
        };
        let a = norm(actual);
        let p = norm(param);
        let a = a.as_str();
        let p = p.as_str();
        if a == p {
            return Some(true);
        }
        if is_type_param(p) && self.files_declaring(p).is_empty() {
            return Some(loose || !is_java_primitive(a));
        }
        if a == "null" {
            return Some(!is_java_primitive(p));
        }
        match (is_java_primitive(a), is_java_primitive(p)) {
            (true, true) => Some(java_widens(a, p)),
            (true, false) => Some(
                loose
                    && java_boxed(a).is_some_and(|b| {
                        b == p
                            || matches!(p, "Object" | "Serializable" | "Comparable")
                            || (p == "Number" && a != "boolean" && a != "char")
                    }),
            ),
            (false, true) => Some(loose && java_unboxed(a).is_some_and(|u| java_widens(u, p))),
            (false, false) => {
                if p == "Object" || self.is_subtype_of(a, p) {
                    Some(true)
                } else if let Some((_, sups)) = JAVA_SUPERS.iter().find(|(n, _)| *n == a)
                    && self.files_declaring(a).is_empty()
                {
                    Some(sups.contains(&p))
                } else if self.is_unrelated_unknown(a, p)
                    || (JAVA_OPEN.contains(&p) && self.files_declaring(a).is_empty())
                {
                    None
                } else {
                    Some(false)
                }
            }
        }
    }

    /// JLS 15.12.2: the overload a Java call binds to: `Some(true)` a queried one, `Some(false)`
    /// another, `None` undecided.
    // shortcut: a variadic method is not tried in phases 1-2 (an array argument for `T...`);
    // inherited overloads are not collected.
    pub(super) fn java_binds(
        &mut self,
        path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        overloads: &[CsOverload],
    ) -> Option<bool> {
        let mut args = Vec::with_capacity(call.args.len());
        for arg in &call.args {
            if matches!(arg, ArgExpr::Named { .. }) {
                return None;
            }
            args.push(self.call_arg_type(path, facts, call, arg)?);
        }
        fn param_raw(def: &SymbolDef, idx: usize, varargs: bool) -> Option<&str> {
            let p = if varargs && idx >= def.params.len() {
                def.params.last()?
            } else {
                def.params.get(idx)?
            };
            p.type_ref.as_ref().map(|t| t.raw.as_str())
        }
        let is_varargs = |def: &SymbolDef| def.params.last().is_some_and(|p| p.is_variadic);
        for phase in 1..=3 {
            let var_phase = phase == 3;
            let loose = phase >= 2;
            let mut applicable: Vec<&CsOverload> = Vec::new();
            for o in overloads {
                let var = is_varargs(&o.def);
                if var != var_phase {
                    continue;
                }
                let arity_ok = if var_phase {
                    !o.def.params.is_empty() && args.len() + 1 >= o.def.params.len()
                } else {
                    o.def.params.len() == args.len()
                };
                if !arity_ok {
                    continue;
                }
                let mut ok = true;
                for (i, a) in args.iter().enumerate() {
                    let p = param_raw(&o.def, i, var_phase)?;
                    match self.java_conv(a, p, loose) {
                        Some(true) => {}
                        Some(false) => {
                            ok = false;
                            break;
                        }
                        None => return None,
                    }
                }
                if ok {
                    applicable.push(o);
                }
            }
            if applicable.is_empty() {
                continue;
            }
            let more_specific = |m1: &CsOverload, m2: &CsOverload| -> bool {
                if args.is_empty() {
                    return false;
                }
                let fits = |a: &CsOverload, b: &CsOverload| {
                    (0..args.len()).all(|i| {
                        let (Some(pa), Some(pb)) = (
                            param_raw(&a.def, i, var_phase),
                            param_raw(&b.def, i, var_phase),
                        ) else {
                            return false;
                        };
                        self.java_conv(pa, pb, false) == Some(true)
                    })
                };
                fits(m1, m2) && !fits(m2, m1)
            };
            let top = applicable
                .iter()
                .filter(|m| !applicable.iter().any(|other| more_specific(other, m)));
            let (q, r) = top.fold((false, false), |(q, r), o| {
                (q || o.queried, r || !o.queried)
            });
            return match (q, r) {
                (true, false) => Some(true),
                (false, true) => Some(false),
                _ => None,
            };
        }
        None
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
            // A C# `new List<C1>()` keeps its type arguments for `cs_arg_types`; here the name.
            ArgExpr::Constructed(t) if facts.lang == LangId::CSharp && t.contains('<') => {
                Some(self.pinned_name(facts, &normalize_type_name(t)))
            }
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
            ArgExpr::Lambda { .. } | ArgExpr::Member { .. } | ArgExpr::Unknown => None,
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

/// C# §15.10.3: `Owner.op_X(T)` names the binary operator of `Owner` by its OTHER operand: one
/// parameter is the owner, the other fits `T`.
pub(super) fn cs_operand_named(sym: &SymbolDef, expected: &[String]) -> bool {
    let [exp] = expected else {
        return false;
    };
    let Some(owner) = sym.owner_type.as_deref().map(normalize_type_name) else {
        return false;
    };
    crate::lang::csharp::is_operator_name(&sym.name)
        && sym.params.len() == 2
        && (0..2).any(|i| {
            let base = |j: usize| sym.params[j].type_ref.as_ref();
            base(i).is_some_and(|t| normalize_type_name(&t.base) == owner)
                && base(1 - i).is_some_and(|t| {
                    types_compatible(t.effective_type(), exp) || types_compatible(&t.base, exp)
                })
        })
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
/// parameters are judged, as user types rarely convert implicitly to `string`/`int`. A parameter
/// of a generic or array type (`IReadOnlyList<string>`) demands none.
pub(super) fn cs_primitive_param(param: &ParamDef) -> Option<&'static str> {
    let raw = param.type_ref.as_ref()?.raw.trim();
    let target = match raw.strip_suffix(']').and_then(|r| r.strip_suffix('[')) {
        Some(elem) if param.is_variadic => elem.trim_end(),
        Some(_) => return None,
        None => raw,
    };
    match target.contains(['<', '(', '[']) {
        true => None,
        false => canonical_primitive_name(&normalize_type_name(target)),
    }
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

/// The JDK value classes `is_unrelated_unknown` treats as known, with ALL their supertypes but
/// `Object` (JLS 4.10.2; java.lang, java.math, java.time, java.util).
const JAVA_SUPERS: &[(&str, &[&str])] = &[
    (
        "String",
        &[
            "CharSequence",
            "Comparable",
            "Serializable",
            "Constable",
            "ConstantDesc",
        ],
    ),
    (
        "Integer",
        &[
            "Number",
            "Comparable",
            "Serializable",
            "Constable",
            "ConstantDesc",
        ],
    ),
    (
        "Long",
        &[
            "Number",
            "Comparable",
            "Serializable",
            "Constable",
            "ConstantDesc",
        ],
    ),
    (
        "Float",
        &[
            "Number",
            "Comparable",
            "Serializable",
            "Constable",
            "ConstantDesc",
        ],
    ),
    (
        "Double",
        &[
            "Number",
            "Comparable",
            "Serializable",
            "Constable",
            "ConstantDesc",
        ],
    ),
    (
        "Short",
        &["Number", "Comparable", "Serializable", "Constable"],
    ),
    (
        "Byte",
        &["Number", "Comparable", "Serializable", "Constable"],
    ),
    ("Boolean", &["Comparable", "Serializable", "Constable"]),
    ("Character", &["Comparable", "Serializable", "Constable"]),
    ("Number", &["Serializable"]),
    ("BigDecimal", &["Number", "Comparable", "Serializable"]),
    ("BigInteger", &["Number", "Comparable", "Serializable"]),
    ("Date", &["Comparable", "Serializable", "Cloneable"]),
    (
        "LocalDate",
        &[
            "Temporal",
            "TemporalAccessor",
            "TemporalAdjuster",
            "ChronoLocalDate",
            "Comparable",
            "Serializable",
        ],
    ),
    (
        "LocalDateTime",
        &[
            "Temporal",
            "TemporalAccessor",
            "TemporalAdjuster",
            "ChronoLocalDateTime",
            "Comparable",
            "Serializable",
        ],
    ),
    (
        "Instant",
        &[
            "Temporal",
            "TemporalAccessor",
            "TemporalAdjuster",
            "Comparable",
            "Serializable",
        ],
    ),
    ("UUID", &["Comparable", "Serializable"]),
    (
        "Class",
        &[
            "Type",
            "AnnotatedElement",
            "GenericDeclaration",
            "Serializable",
            "Constable",
            "TypeDescriptor",
            "OfField",
        ],
    ),
    ("List", &["Collection", "Iterable", "SequencedCollection"]),
    ("Set", &["Collection", "Iterable"]),
    ("Collection", &["Iterable"]),
    ("Map", &[]),
    ("Optional", &[]),
    ("Object", &[]),
];
/// The non-final ones: a JDK class the repo does not declare may extend them.
const JAVA_OPEN: [&str; 8] = [
    "Number",
    "BigDecimal",
    "BigInteger",
    "Date",
    "List",
    "Set",
    "Collection",
    "Map",
];

const JAVA_BOX: &[(&str, &str)] = &[
    ("byte", "Byte"),
    ("short", "Short"),
    ("char", "Character"),
    ("int", "Integer"),
    ("long", "Long"),
    ("float", "Float"),
    ("double", "Double"),
    ("boolean", "Boolean"),
];

/// Whether `t` is a Java primitive type (JLS 4.2).
fn is_java_primitive(t: &str) -> bool {
    JAVA_BOX.iter().any(|(p, _)| *p == t)
}

/// Boxed reference type of a Java primitive (JLS 5.1.7).
fn java_boxed(prim: &str) -> Option<&'static str> {
    JAVA_BOX
        .iter()
        .find_map(|(p, b)| (*p == prim).then_some(*b))
}

/// Primitive type unboxed from a Java wrapper class (JLS 5.1.8).
fn java_unboxed(boxed: &str) -> Option<&'static str> {
    JAVA_BOX
        .iter()
        .find_map(|(p, b)| (*b == boxed).then_some(*p))
}

/// JLS 5.1.2: whether primitive `from` is `to` or widens to `to`.
fn java_widens(from: &str, to: &str) -> bool {
    if from == to {
        return true;
    }
    let rank = |t: &str| match t {
        "byte" => Some(0),
        "short" => Some(1),
        "int" => Some(2),
        "long" => Some(3),
        "float" => Some(4),
        "double" => Some(5),
        _ => None,
    };
    match (from, rank(to)) {
        ("char", Some(r)) => r >= 2,
        (f, Some(tr)) => rank(f).is_some_and(|fr| fr < tr),
        _ => false,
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

/// How many leading parameters of the extension method `def` the call `receiver.name(..)` fills
/// with its receiver: 1 for a `this` parameter reached by the instance form, else 0.
fn cs_ext_shift(def: &SymbolDef, receiver: Option<&ReceiverExpr>) -> usize {
    let Some(class) = def.trait_name.as_deref() else {
        return 0;
    };
    let static_form = matches!(receiver, Some(ReceiverExpr::Ident(n)) if n == class);
    usize::from(def.decl.has(MOD_RECEIVER) && !static_form)
}

/// Whether the first parameter of the extension method `def` takes a receiver whose type and
/// bases are `walk` (`cs_ancestry`).
fn cs_ext_takes(def: &SymbolDef, walk: &[String]) -> bool {
    let tps = cs_tps(def);
    let Some(p0) = cs_written(def).and_then(|w| w.first().cloned()) else {
        return false;
    };
    extends_any(&p0)
        || walk.iter().filter(|w| cs_head(w) == cs_head(&p0)).any(|w| {
            match mentions_word(&p0, &tps) {
                true => cs_bounds(&p0, w, &tps, false, &mut Vec::new(), &cs_same),
                false => *w == p0 || !p0.contains('<'),
            }
        })
}

/// The type name of `t` without arguments; `[]` for any array.
fn cs_head(t: &str) -> String {
    match t.ends_with("[]") {
        true => "[]".to_string(),
        false => normalize_type_name(t),
    }
}

/// The `CS_FRAMEWORK_TYPES` entry that names `name`.
pub(super) fn cs_table_entry(name: &str) -> Option<&'static CsFramework> {
    CS_FRAMEWORK_TYPES.iter().find(|e| e.0.contains(&name))
}

fn squeeze(s: &str) -> String {
    s.split_whitespace().collect()
}

/// Whether the signature query `raw` spells `def` exactly as declared: its parameter types with
/// their passing mode (`int[]`, `List<T>`, `ref int`, Java `int...`) and the number of its type
/// parameters (C# §7.6, JLS 8.4.2), spaces aside.
pub(super) fn spells(raw: &str, def: &SymbolDef, lang: LangId) -> bool {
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
    arity == def.decl.type_params.len()
        && want.len() == def.params.len()
        && def.params.iter().zip(&want).all(|(p, w)| {
            (p.type_ref.as_ref()).is_some_and(|t| {
                let dots = if lang == LangId::Java && p.is_variadic {
                    "..."
                } else {
                    ""
                };
                squeeze(&format!("{}{}{}", p.mode, t.raw, dots)) == *w
            })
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
    /// Java: another nested type of the same name and package also declares this method, so
    /// the receiver is only known as "a `Builder` of this package".
    pub(super) split: bool,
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

pub(super) const CS_SIMPLE: [&str; 14] = [
    "sbyte", "byte", "short", "ushort", "int", "uint", "long", "ulong", "char", "float", "double",
    "decimal", "bool", "string",
];

/// A C# type name without `?` and `System.`, a framework name as its keyword.
pub(super) fn cs_name(t: &str) -> &str {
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
pub(super) fn cs_widens(from: &str, to: &str) -> bool {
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

/// The method's own type parameters as written (an extension block's first).
fn cs_tps(def: &SymbolDef) -> Vec<&str> {
    def.decl.type_params.iter().map(|t| t.0.as_str()).collect()
}

/// The parameter types as written, without spaces, one per `def.params`: a constrained
/// parameter's `type_ref` holds its bound, not `T`. `None`: the field is not filled.
fn cs_written(def: &SymbolDef) -> Option<&[String]> {
    (def.decl.written_params.len() == def.params.len()).then_some(&def.decl.written_params[..])
}

/// C# §7.5.2: a class or struct member declared `private` or with no access modifier.
pub(super) fn cs_private(f: &FileFacts, s: &SymbolDef) -> bool {
    let in_class = f.types.iter().any(|t| {
        Some(t.name.as_str()) == cs_declaring(s)
            && matches!(t.kind, TypeKind::Class | TypeKind::Struct)
    });
    // An explicit interface member (`void I.M()`) is not judged.
    in_class && !s.decl.has(MOD_EXPLICIT) && !s.decl.has(MOD_PUBLIC | MOD_PROTECTED | MOD_INTERNAL)
}

/// Whether `call` is written inside the type `owner`, a nested type's body included.
fn within_type(facts: &FileFacts, call: &CallSite, owner: Option<&str>) -> bool {
    call.enclosing_type.as_deref() == owner
        || facts.types.iter().any(|t| {
            Some(t.name.as_str()) == owner
                && (t.span.start_byte..t.span.end_byte).contains(&call.byte_offset)
        })
}

/// Whether the method is declared `override` (also `sealed override`, `abstract override`);
/// `None` for an explicit interface member (`void I.M()`).
fn cs_overrides(s: &SymbolDef) -> Option<bool> {
    (!s.decl.has(MOD_EXPLICIT)).then(|| s.decl.has(MOD_OVERRIDE))
}

/// Whether `recv.callee(..)` on an `object` binds a virtual of `object` that `owner` overrides.
// shortcut: an interface receiver and an unconstrained type parameter (also object's members)
// are not listed; handle them if recall there matters.
pub(super) fn cs_object_virtual(
    recv: &str,
    call: &CallSite,
    owner: Option<&str>,
    defs: &[MatchedDef],
) -> bool {
    let arity = match call.callee_name.as_str() {
        "ToString" | "GetHashCode" => 0,
        "Equals" => 1,
        _ => return false,
    };
    cs_name(recv) == "object"
        && call.args.len() == arity
        && defs.iter().any(|d| {
            d.def.owner_type.as_deref() == owner
                && d.def.name == call.callee_name
                && d.def.params.len() == arity
                && cs_overrides(&d.def) == Some(true)
        })
}

/// Whether `text` names one of `words` as a whole identifier.
fn ts_array_elem(raw: &str) -> Option<&str> {
    let s = raw.trim();
    if let Some(el) = s.strip_suffix("[]") {
        return Some(el.trim());
    }
    for prefix in ["Array<", "ReadonlyArray<"] {
        if let Some(inner) = s.strip_prefix(prefix).and_then(|r| r.strip_suffix('>')) {
            let mut depth = 0usize;
            for ch in inner.chars() {
                match ch {
                    '<' => depth += 1,
                    '>' => {
                        depth = depth.checked_sub(1)?;
                    }
                    _ => {}
                }
            }
            if depth == 0 {
                return Some(inner.trim());
            }
        }
    }
    None
}

fn ts_record_bind(subst: &mut Vec<(String, Option<String>)>, tp: &str, ty: &str) {
    if let Some((_, existing)) = subst.iter_mut().find(|(p, _)| p == tp) {
        if existing.as_deref() != Some(ty) {
            *existing = None;
        }
    } else {
        subst.push((tp.to_string(), Some(ty.to_string())));
    }
}

fn ts_bind(
    param_raw: &str,
    arg_type: Option<&str>,
    ctor_arg: Option<&str>,
    tps: &[&str],
    subst: &mut Vec<(String, Option<String>)>,
) {
    let param = param_raw.trim();
    if tps.contains(&param) {
        if let Some(ty) = arg_type {
            ts_record_bind(subst, param, ty);
        }
    } else if let Some(p_elem) = ts_array_elem(param)
        && tps.contains(&p_elem)
    {
        if let Some(a_elem) = arg_type.and_then(ts_array_elem) {
            ts_record_bind(subst, p_elem, a_elem);
        }
    } else if let Some((head, tail)) = param.rsplit_once("=>")
        && head
            .trim()
            .strip_prefix("new")
            .is_some_and(|r| r.trim_start().starts_with('('))
        && let Some(tp) = tps.iter().find(|t| **t == tail.trim())
        && let Some(name) = ctor_arg
    {
        ts_record_bind(subst, tp, name);
    }
}

pub(super) fn mentions_word(text: &str, words: &[&str]) -> bool {
    text.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|w| words.contains(&w))
}

/// The result type as the signature writes it: `T` where `return_type` holds the bound of a
/// constrained `T` (`T Build<T>() where T : IMake<T>`, `T Self()` in `Crtp<T> where T : ..`);
/// any other type as `return_type` has it. `params`: the type parameters in scope.
fn cs_written_return(def: &SymbolDef, params: &[&str]) -> Option<String> {
    let word = def
        .decl
        .written_return
        .as_deref()
        .map(|w| w.trim_end_matches('?'));
    match word {
        Some(w) if params.contains(&w) => Some(w.to_string()),
        _ => def.return_type.as_ref().map(|t| t.raw.clone()),
    }
}

/// §12.6.3.9-10: the bounds the argument type `a` gives the type parameters `tps` named in the
/// parameter type `p` (both without spaces), pushed as (parameter, type, exact). A type argument
/// and an array element are read as exact (variance is not). `false`: `p` names a type parameter
/// and the two types are not of one shape, so nothing is known.
/// `same`: whether two generic type texts name one type.
pub(super) fn cs_bounds<'t>(
    p: &str,
    a: &str,
    tps: &[&'t str],
    exact: bool,
    out: &mut Vec<(&'t str, String, bool)>,
    same: &dyn Fn(&str, &str) -> bool,
) -> bool {
    if !mentions_word(p, tps) {
        return true;
    }
    // `T? x` takes a `Cart?` as `T x` takes a `Cart`.
    let (p, a) = match p.strip_suffix('?') {
        Some(p) => (p, a.strip_suffix('?').unwrap_or(a)),
        None => (p, a),
    };
    if let Some(t) = tps.iter().find(|t| **t == p) {
        out.push((*t, a.to_string(), exact));
        return true;
    }
    if let (Some(pe), Some(ae)) = (p.strip_suffix("[]"), a.strip_suffix("[]")) {
        return cs_bounds(pe, ae, tps, true, out, same);
    }
    let (pa, aa) = (generic_args(p), generic_args(a));
    !pa.is_empty()
        && pa.len() == aa.len()
        && !p.ends_with(']')
        && !a.ends_with(']')
        && same(p, a)
        && pa
            .iter()
            .zip(&aa)
            .all(|(x, y)| cs_bounds(x, y, tps, true, out, same))
}

/// Whether two type texts of the facts name one type: by simple name.
fn cs_same(a: &str, b: &str) -> bool {
    normalize_type_name(a) == normalize_type_name(b)
}

/// The site of the call `receiver.name(..)` with `arg_count` arguments, asked about at
/// `byte_offset` in the method `enclosing_sym`.
// shortcut: the site is found by position, the arguments are not carried in the receiver. In
// `M(M(x, y), z)` the inner `M`, asked as an argument of the outer one, finds the outer site;
// harmless while `cs_arg_types` leaves a call argument untyped. Carry the arguments in
// `ReceiverExpr::CallChain` when a real miss shows up.
fn call_site_at<'f>(
    facts: &'f FileFacts,
    enclosing_sym: Option<usize>,
    byte_offset: usize,
    receiver: Option<&ReceiverExpr>,
    arg_count: usize,
    name: &str,
) -> Option<&'f CallSite> {
    let sites = || {
        facts.calls.iter().filter(|c| {
            c.callee_name == name
                // C# reads written type arguments through `written`; other languages off the site.
                && (facts.lang != LangId::CSharp || c.type_args.is_empty())
                && c.enclosing_symbol == enclosing_sym
                && c.args.len() == arg_count
                && match receiver {
                    // A bare call's site has `this` for its receiver inside a type.
                    None => matches!(c.receiver, None | Some(ReceiverExpr::This)),
                    r => c.receiver.as_ref() == r,
                }
        })
    };
    // The call's own site. A chain link starts where its chain starts. A local declared from
    // this very call (`var w = Id(x)`, `foreach (var m in Many(x))`) is asked at its
    // declaration, which the call follows. Anything else (an operand of `?:`, an argument, a
    // parenthesized or awaited link) starts later, and a same-named call beside it could be
    // taken for it: not inferred.
    let locals = match enclosing_sym.and_then(|i| facts.symbols.get(i)) {
        Some(s) => &s.locals,
        None => &facts.top_locals,
    };
    let declared_here = locals.iter().any(|b| {
        let source = match &b.source {
            TypeSource::Branch(s) => s.as_ref(),
            s => s,
        };
        b.decl_byte == byte_offset
            && match source {
                TypeSource::CallReturn {
                    receiver: r,
                    method: m,
                    arg_count: n,
                } => *m == name && *n == arg_count && r.as_ref() == receiver,
                TypeSource::ElementOf(ReceiverExpr::CallChain {
                    receiver: r,
                    method: m,
                    arg_count: n,
                }) => *m == name && *n == arg_count && r.as_deref() == receiver,
                _ => false,
            }
    });
    sites().find(|c| c.byte_offset == byte_offset).or_else(|| {
        declared_here
            .then(|| {
                sites()
                    .filter(|c| c.byte_offset > byte_offset)
                    .min_by_key(|c| c.byte_offset)
            })
            .flatten()
    })
}

/// What `defs_fold` asks of each method: the method, its type's parameters, their arguments.
type PerDef<'a> = dyn Fn(&SymbolDef, &[&str], &[(String, String)]) -> Option<String> + 'a;

thread_local! {
    /// How many `cs_infer` calls are open inside one another. A call may name the variable it
    /// declares (`var w = Id(w)`, `var w = Map(a, x => w.F())`: errors to the compiler, text to
    /// this reader), and the question would come back without end.
    static CS_INFER_DEPTH: Cell<u8> = const { Cell::new(0) };
    /// How many `call_raw` calls are open inside one another on a `CallChain` receiver: stops a
    /// long chain (`b.attr().attr()...`) from overflowing the stack before `resolve_call_return_type`
    /// falls back to the warmed memo.
    static CALL_RAW_DEPTH: Cell<u8> = const { Cell::new(0) };
}

impl QuerySession {
    /// The types of a call's arguments as written; `None` where the source does not say.
    pub(super) fn cs_arg_types(&self, facts: &FileFacts, call: &CallSite) -> Vec<Option<String>> {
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

    /// `Slot` written inside generic `Depot<TItem>`: `Depot<TItem>.Slot` (§15.3.9.7).
    pub(super) fn cs_qualified_nested(&self, owner: &str, raw: &str) -> Option<String> {
        if raw.contains(['.', '<']) {
            return None;
        }
        let nested = self
            .files
            .values()
            .filter(|f| f.lang == LangId::CSharp)
            .any(|f| lexical_outers(f, raw).iter().any(|o| o == owner));
        let ps = self
            .files
            .values()
            .flat_map(|f| &f.generics.params)
            .find(|(t, ps)| t == owner && !ps.is_empty())
            .map(|(_, ps)| ps)?;
        nested.then(|| format!("{owner}<{}>.{raw}", ps.join(", ")))
    }

    /// C# §15.2.5: the constraint of a type parameter whose members include `method`: a class
    /// hides interfaces, else the one every other candidate derives from.
    pub(super) fn cs_constraint_owner(
        &mut self,
        facts: &FileFacts,
        cons: &[String],
        method: &str,
    ) -> Option<String> {
        for c in cons {
            let files = self.files_for_type(c, facts);
            self.load_files_parallel(&files);
        }
        let types: Vec<&TypeDef> = std::iter::once(facts)
            .chain(self.files.values().filter(|f| f.lang == facts.lang))
            .flat_map(|f| &f.types)
            .collect();
        let mut owners = Vec::new();
        for c in cons {
            if !types.iter().any(|t| t.name == *c) {
                return None;
            }
            let has = std::iter::once(facts)
                .chain(self.files.values().filter(|f| f.lang == facts.lang))
                .flat_map(|f| &f.symbols)
                .any(|s| {
                    s.name == method
                        && s.kind == SymbolKind::Method
                        && s.owner_type
                            .as_deref()
                            .is_some_and(|o| o == c || self.cs_subtype(c, o) == Some(true))
                });
            if has {
                owners.push(c);
            }
        }
        if let Some(c) = owners.iter().find(|c| {
            types
                .iter()
                .any(|t| t.name == ***c && t.kind == TypeKind::Class)
        }) {
            return Some((**c).clone());
        }
        let left: Vec<&&String> = owners
            .iter()
            .filter(|d| {
                !owners
                    .iter()
                    .any(|d2| d2 != *d && self.cs_subtype(d2, d) == Some(true))
            })
            .collect();
        (left.len() == 1).then(|| (**left[0]).clone())
    }

    /// C# §10.2: whether a value of type `t` converts implicitly to `p` (both as written, no
    /// spaces); `None`: not known here.
    /// §19.2.3.3: one generic type with other arguments converts by each parameter's variance
    /// (`out` same direction, `in` reversed, none identity; value-type arguments never vary).
    fn cs_variant(&self, t: &str, p: &str) -> Option<bool> {
        let (ta, pa) = (generic_args(t), generic_args(p));
        if ta.is_empty() || ta.len() != pa.len() {
            return None;
        }
        let bt = normalize_type_name(cs_name(t));
        let homes = self.declaring_facts(&bt, LangId::CSharp);
        let modes: Vec<&str> =
            match (homes.iter().flat_map(|f| &f.generics.variance)).find(|(n, _)| *n == bt) {
                Some((_, m)) => m.clone(),
                None if homes
                    .iter()
                    .any(|f| f.generics.params.iter().any(|(n, _)| *n == bt)) =>
                {
                    vec![""; ta.len()]
                }
                None => return None,
            };
        if modes.len() != ta.len() {
            return None;
        }
        let kind = |n: &str| {
            let n = normalize_type_name(n);
            (self.named_type_defs(&n).into_iter())
                .find(|(f, td)| f.lang == LangId::CSharp && td.name == n)
                .map(|(_, td)| td.kind)
        };
        let known = |x: &str| {
            let x = cs_name(x);
            let x = x.trim_end_matches("[]");
            CS_SIMPLE.contains(&x) || matches!(x, "object" | "dynamic") || kind(x).is_some()
        };
        let value = |x: &str| {
            let x = cs_name(x);
            (CS_SIMPLE.contains(&x) && x != "string")
                || matches!(kind(x), Some(TypeKind::Struct | TypeKind::Enum))
        };
        let mut verdict = Some(true);
        for ((a, b), mode) in ta.into_iter().zip(pa).zip(modes) {
            let one = if cs_name(a) == cs_name(b) {
                Some(true)
            } else if !known(a) || !known(b) {
                None
            } else if mode.is_empty() || value(a) || value(b) {
                Some(false)
            } else if mode == "out" {
                self.cs_converts(a, b)
            } else {
                self.cs_converts(b, a)
            };
            match one {
                Some(false) => return Some(false),
                Some(true) => {}
                None => verdict = None,
            }
        }
        verdict
    }

    /// The type `raw` and, breadth-first, its bases as written with their arguments (a repo
    /// type's from `generics.supers`, a table type's from `CS_FRAMEWORK_TYPES`); the flag says
    /// every visited name is a loaded C# type or a table entry.
    pub(super) fn cs_ancestry(&self, raw: &str) -> (Vec<String>, bool) {
        let mut seen = vec![squeeze(raw.trim().trim_end_matches('?'))];
        let mut complete = true;
        let mut i = 0;
        while i < seen.len() && i < 16 {
            let cur = seen[i].clone();
            i += 1;
            let name = cs_head(&cur);
            let args: Vec<String> = match cur.strip_suffix("[]") {
                Some(el) => vec![el.to_string()],
                None => generic_args(&cur).into_iter().map(str::to_string).collect(),
            };
            let homes = self.declaring_facts(&name, LangId::CSharp);
            let bases: Vec<String> = if !homes.is_empty() {
                let params = (homes.iter().flat_map(|f| &f.generics.params))
                    .find(|(n, _)| *n == name)
                    .map(|(_, p)| p.clone())
                    .unwrap_or_default();
                let subst: Vec<(String, String)> = params.into_iter().zip(args).collect();
                (homes.iter().flat_map(|f| &f.generics.supers))
                    .filter(|s| s.0 == name)
                    .map(|(_, sup, sargs)| {
                        let sargs: Vec<String> =
                            sargs.iter().map(|a| apply_subst(a, &subst)).collect();
                        match sargs.is_empty() {
                            true => sup.clone(),
                            false => format!("{sup}<{}>", sargs.join(",")),
                        }
                    })
                    .collect()
            } else if let Some((_, params, bases, _)) = cs_table_entry(&name) {
                let subst: Vec<(String, String)> =
                    params.iter().map(|p| p.to_string()).zip(args).collect();
                bases.iter().map(|b| apply_subst(b, &subst)).collect()
            } else {
                complete = false;
                continue;
            };
            for b in bases.iter().map(|b| squeeze(b)) {
                if !seen.contains(&b) {
                    seen.push(b);
                }
            }
        }
        let complete = complete && i >= seen.len();
        (seen, complete)
    }

    /// `raw` seen as `base` (§12.6.3.10): its one instantiation of it, `None` when it has two.
    pub(super) fn cs_view_as(&self, raw: &str, base: &str) -> Option<String> {
        let mut views = (self.cs_ancestry(raw).0.into_iter()).filter(|e| cs_head(e) == base);
        let first = views.next()?;
        views.all(|v| v == first).then_some(first)
    }

    /// §12.20.4: the element of a repo type a query or `foreach` ranges over: the parameter type
    /// of its own `Select` / `Where` delegate, else the argument of the one `IEnumerable<..>` it
    /// implements. `None`: the fallback decides.
    // shortcut: extension Select/Where of a source and the GetEnumerator pattern (§13.9.5) are
    // not read.
    pub(super) fn cs_query_element(&self, facts: &FileFacts, raw: &str) -> Option<String> {
        let name = normalize_type_name(raw);
        if self.declaring_facts(&name, LangId::CSharp).is_empty() {
            return None;
        }
        let subst = self.generic_subst(facts, raw);
        let mut found: Option<String> = None;
        // Either name may come first: a differing element returns `None` whichever is seen first.
        let by_name = self
            .named_members("Select")
            .chain(self.named_members("Where"));
        for s in by_name
            .filter(|(f, _)| f.lang == LangId::CSharp)
            .map(|(_, s)| s)
            .filter(|s| {
                s.kind == SymbolKind::Method
                    && s.trait_name.is_none()
                    && s.owner_type.as_deref() == Some(name.as_str())
                    && matches!(s.name.as_str(), "Select" | "Where")
                    && s.params.len() == 1
            })
        {
            let tps = cs_tps(s);
            let Some(p) = cs_written(s).and_then(|w| w.first().cloned()) else {
                continue;
            };
            let Some(first) = cs_delegate_sig(&p).and_then(|(ps, _)| ps.first().copied()) else {
                continue;
            };
            if mentions_word(first, &tps) {
                continue;
            }
            let el = squeeze(&apply_subst(first, &subst));
            if found.as_ref().is_some_and(|f| *f != el) {
                return None;
            }
            found = Some(el);
        }
        found.or_else(|| {
            let view = self.cs_view_as(raw, "IEnumerable")?;
            generic_args(&view).first().map(|a| a.to_string())
        })
    }

    /// C# §12.8.10.3 for a receiver of a framework type (`List<C1>`, `C1[]`, a repo type deriving
    /// from one): what the queried extension methods are to the call. `None`: today's path
    /// decides; `Some(None)`: not an extension call of the queried methods.
    pub(super) fn cs_extension_on(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        raw: &str,
        defs: &[MatchedDef],
    ) -> Option<Option<Confidence>> {
        let (walk, complete) = self.cs_ancestry(raw);
        let repo = |n: &str| !self.declaring_facts(n, LangId::CSharp).is_empty();
        let table: Vec<&CsFramework> = walk
            .iter()
            .map(|e| cs_head(e))
            .filter(|n| !repo(n))
            .filter_map(|n| cs_table_entry(&n))
            .collect();
        if table.is_empty() {
            return None;
        }
        let queried: Vec<&MatchedDef> = (defs.iter())
            .filter(|d| d.def.trait_name.is_some())
            .collect();
        if queried.is_empty() {
            return None;
        }
        let fits = |def: &SymbolDef| cs_ext_takes(def, &walk);
        if !queried.iter().any(|d| fits(&d.def)) {
            return complete.then_some(None);
        }
        let callee = call.callee_name.as_str();
        let instance_named = CS_OBJECT_METHODS.contains(&callee)
            || table.iter().any(|(_, _, _, ms)| ms.contains(&callee));
        let linq = crate::lang::ELEMENT_LAMBDA_METHODS.contains(&callee)
            || ELEMENT_PRESERVING_METHODS.contains(&callee);
        let rival = self.named_members(callee).any(|(f, s)| {
            f.lang == LangId::CSharp
                && s.trait_name.is_some()
                && s.name == callee
                && arity_fits(s, call.args.len() + 1)
                && !defs.iter().any(|d| {
                    d.path == f.path && f.symbols.get(d.sym_idx).is_some_and(|x| std::ptr::eq(x, s))
                })
                && fits(s)
        });
        let mut label = match instance_named || linq || rival || !complete {
            true => Confidence::Probable,
            false => Confidence::Exact,
        };
        for n in walk.iter().map(|e| cs_head(e)).filter(|n| repo(n)) {
            match self.cs_instance_takes(facts, call, &n) {
                Some(true) => return Some(None),
                None => label = Confidence::Probable,
                Some(false) => {}
            }
        }
        Some(Some(label))
    }

    /// `t` seen as its supertype `target`, with the arguments substituted along the way.
    fn cs_super_inst(&self, t: &str, target: &str) -> Option<String> {
        let mut queue: Vec<(String, Vec<String>)> = vec![(
            normalize_type_name(t),
            generic_args(t).into_iter().map(str::to_string).collect(),
        )];
        let mut seen = HashSet::new();
        let mut steps = 0;
        while !queue.is_empty() && steps < 24 {
            steps += 1;
            let (ty, args) = queue.remove(0);
            if ty == target {
                return (!args.is_empty()).then(|| format!("{target}<{}>", args.join(", ")));
            }
            if !seen.insert(ty.clone()) {
                continue;
            }
            let homes = self.declaring_facts(&ty, LangId::CSharp);
            let params: Vec<String> = (homes.iter().flat_map(|f| &f.generics.params))
                .find(|(n, _)| *n == ty)
                .map(|(_, ps)| ps.clone())
                .unwrap_or_default();
            let subst: Vec<(String, String)> = params.into_iter().zip(args).collect();
            for (_, sup, sargs) in
                (homes.iter().flat_map(|f| &f.generics.supers)).filter(|s| s.0 == ty)
            {
                let next = sargs.iter().map(|a| apply_subst(a, &subst)).collect();
                queue.push((normalize_type_name(sup), next));
            }
        }
        None
    }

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
            (self.named_type_defs(n).into_iter())
                .find(|(_, td)| td.name == n)
                .map(|(_, td)| td.kind)
        };
        // shortcut: a user-defined `implicit operator` is not followed; a type declared in a file
        // that has one is unknown.
        let converts = |n: &str| {
            self.named_members("op_Implicit")
                .any(|(f, s)| s.name == "op_Implicit" && f.types.iter().any(|td| td.name == n))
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
        if bt == bp {
            return self.cs_variant(t, p);
        }
        if self.cs_subtype(&bt, &bp) == Some(true) {
            // `Prod<B>` to `IProd<A>`: the supertype's own arguments decide.
            if !generic_args(p).is_empty() {
                return self
                    .cs_super_inst(t, &bp)
                    .and_then(|i| self.cs_converts(&i, p));
            }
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
        let tps = cs_tps(def);
        // §12.6.4.2: written type arguments pick the methods with that many type parameters.
        // Without them every type parameter is inferred (§12.6.3), so the parameter list has to
        // mention it. The written types are read: a constrained parameter's `type_ref` is its
        // bound, not `T`.
        let written = cs_written(def).unwrap_or_default();
        let inferable = |tp: &&str| written.iter().any(|w| mentions_word(w, &[*tp]));
        let fits = match call.type_args.len() {
            0 => tps.iter().all(inferable),
            n => n == tps.len(),
        };
        if !fits {
            return None;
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
            if let ArgExpr::Lambda { params, value, .. } = written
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

    /// The rules' `Fits` ([`rules::Only::fits`]): whether method `s` of file `g` is accessible at
    /// `call` (§7.5) and applicable to it; `None` when a conversion is not known here.
    pub(super) fn rule_fit(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        g: &FileFacts,
        s: &SymbolDef,
        types: &[Option<String>],
    ) -> Option<bool> {
        if cs_private(g, s) && !within_type(facts, call, cs_declaring(s)) {
            return Some(false);
        }
        match self.cs_fit(call, s, types) {
            Some(fit) => fit.sure.then_some(true),
            None => Some(false),
        }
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
        for (f, s) in self
            .named_members(&call.callee_name)
            .filter(|(f, _)| f.lang == LangId::CSharp)
        {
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
    /// Interfaces of classes below class `owner` that `owner`'s `symbol` may implement through
    /// inheritance (§19.6.5): a descendant whose class chain declares no `symbol` maps its
    /// interface member to `owner`'s.
    pub(super) fn cs_mapped_interfaces(
        &self,
        owner: &str,
        symbol: &str,
        below: &[String],
    ) -> Vec<String> {
        let cs_types = || {
            self.files
                .values()
                .filter(|f| f.lang == LangId::CSharp)
                .flat_map(|f| &f.types)
        };
        let is_class = |n: &str| cs_types().any(|t| t.name == n && t.kind == TypeKind::Class);
        let declares = |n: &str| {
            self.files
                .values()
                .filter(|f| f.lang == LangId::CSharp)
                .flat_map(|f| &f.symbols)
                .any(|s| {
                    s.kind == SymbolKind::Method
                        && s.name == symbol
                        && s.owner_type.as_deref() == Some(n)
                })
        };
        if !is_class(owner) || !declares(owner) {
            return Vec::new();
        }
        let mut out: Vec<String> = Vec::new();
        for d in below.iter().filter(|d| is_class(d)) {
            // The class chain from `d` up to, not including, `owner`.
            let mut chain: Vec<String> = Vec::new();
            let mut cur = d.clone();
            while cur != owner && !chain.contains(&cur) {
                chain.push(cur.clone());
                let next = cs_types()
                    .filter(|t| t.name == cur)
                    .flat_map(|t| &t.supertypes)
                    .map(|s| normalize_type_name(s))
                    .find(|s| is_class(s));
                match next {
                    Some(n) => cur = n,
                    None => break,
                }
            }
            if cur != owner || chain.iter().any(|c| declares(c)) {
                continue;
            }
            for t in cs_types().filter(|t| chain.contains(&t.name)) {
                for s in t.supertypes.iter().map(|s| normalize_type_name(s)) {
                    if s != owner
                        && !chain.contains(&s)
                        && !IGNORED_UNIVERSAL_TYPES.contains(&s.as_str())
                    {
                        out.push(s);
                    }
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }

    /// Interface `i` and its base interfaces declaring a method `symbol`.
    // shortcut: a base interface whose file is not loaded is missed.
    pub(super) fn cs_declaring_ifaces(&self, i: &str, symbol: &str) -> Vec<String> {
        let (mut stack, mut seen, mut out) = (vec![i.to_string()], HashSet::new(), Vec::new());
        while let Some(x) = stack.pop() {
            if !seen.insert(x.clone()) {
                continue;
            }
            let is_iface = self
                .files
                .values()
                .filter(|f| f.lang == LangId::CSharp)
                .flat_map(|f| &f.types)
                .filter(|t| t.name == x && t.kind == TypeKind::Interface)
                .inspect(|t| stack.extend(t.supertypes.iter().map(|s| normalize_type_name(s))))
                .count()
                > 0;
            let declares = is_iface
                && self
                    .files
                    .values()
                    .filter(|f| f.lang == LangId::CSharp)
                    .flat_map(|f| &f.symbols)
                    .any(|s| {
                        s.kind == SymbolKind::Method
                            && s.name == symbol
                            && s.owner_type.as_deref() == Some(x.as_str())
                    });
            if declares {
                out.push(x);
            }
        }
        out
    }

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
        let cs = |f: &FileFacts| f.lang == LangId::CSharp;
        let all = |ks: &[TypeKind], k: TypeKind| !ks.is_empty() && ks.iter().all(|x| *x == k);
        let (rk, ok) = (self.type_kinds(&cs, recv), self.type_kinds(&cs, owner));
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
        let between = self.types_between(&cs, recv, owner, &|t| {
            self.cs_subtype(t, owner) == Some(true)
        });
        let types = self.cs_arg_types(facts, call);
        let mut open: Vec<&SymbolDef> = Vec::new();
        for (f, s) in self
            .named_members(&call.callee_name)
            .filter(|(f, _)| f.lang == LangId::CSharp)
        {
            let Some(o) = s.owner_type.as_deref() else {
                continue;
            };
            let found = s.kind == SymbolKind::Method
                && s.trait_name.is_none()
                && s.name == call.callee_name
                && between.iter().any(|b| b == o)
                && !s.decl.has(MOD_EXPLICIT)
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

    /// C# §8.4.2, §12.6.3; Java JLS 15.12.2.6 (through this same code): the type of the call
    /// `receiver.method(..)` as written, type arguments kept, when the method's result type names
    /// a type parameter: one of the receiver's type, replaced by that type's argument
    /// (`Crate<Cart>.Get()` is `Cart`, through base classes), or one of the method's own,
    /// replaced by the written type argument (`written`: the text between `<` and `>` at the call)
    /// or by the type inferred from the arguments (`Id(a)`).
    /// A result that is a tuple type is answered as written, for the code reading its elements.
    /// `None`: the receiver's type is not written anywhere, no method or only an extension method
    /// has the name, the result names no type parameter, or one is not fixed here; the caller then
    /// resolves the call as before.
    // shortcut: every loaded C# symbol is read per call, as in `cs_instance_takes`; build a
    // per-query table of methods by owner if query time shows it.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn call_raw(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        written: Option<&str>,
    ) -> Option<String> {
        let per_def = |def: &SymbolDef, type_params: &[&str], subst: &[(String, String)]| {
            self.cs_result_raw(
                facts,
                enclosing_sym,
                byte_offset,
                receiver,
                arg_count,
                def,
                type_params,
                subst,
                written,
                false,
            )
        };
        let depth = CALL_RAW_DEPTH.get();
        // shortcut: a fluent chain deeper than 12 generic calls is not typed (its call is
        // counted as filtered); raise with the stack budget if real code needs it.
        if depth >= 12 {
            return None;
        }
        CALL_RAW_DEPTH.set(depth + 1);
        let found = self.defs_fold(
            facts,
            enclosing_sym,
            enclosing_type,
            byte_offset,
            receiver,
            method,
            arg_count,
            written,
            &per_def,
        );
        CALL_RAW_DEPTH.set(depth);
        found
    }

    /// Member lookup for the call `receiver.method(..)` (C# §12.8.7; Java JLS 15.12.1 and
    /// TypeScript use it through this same function): the methods of that name taking
    /// `arg_count` arguments that the receiver's type as written declares, else those of the
    /// nearest base type that has one. `per_def` answers for each (the method, the type
    /// parameters of its type, their arguments here); all of them have to give one answer.
    /// `None`: the receiver's type is not written anywhere, no method or only an extension method
    /// has the name, or `per_def` has no answer for one of them.
    #[allow(clippy::too_many_arguments)]
    fn defs_fold(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        written: Option<&str>,
        per_def: &PerDef,
    ) -> Option<String> {
        let files =
            || std::iter::once(facts).chain(self.files.values().filter(|f| f.lang == facts.lang));
        // Where lookup starts: the receiver's type as written; without a receiver the enclosing
        // type, then the types around it (§12.8.4); a name that is no variable is a type (a
        // static call).
        let start: Vec<String> = match receiver {
            None | Some(ReceiverExpr::This) => {
                let own = enclosing_type?;
                std::iter::once(own.to_string())
                    .chain(lexical_outers(facts, own))
                    .collect()
            }
            Some(r) => match self.receiver_declared_type(
                facts,
                enclosing_sym,
                enclosing_type,
                byte_offset,
                r,
            ) {
                Some(raw) => vec![raw],
                None => match r {
                    ReceiverExpr::Ident(n)
                        if std::iter::once(facts)
                            .flat_map(|f| &f.types)
                            .any(|t| t.name == *n)
                            || (self.named_type_defs(n).into_iter())
                                .any(|(f, t)| f.lang == facts.lang && t.name == *n) =>
                    {
                        vec![n.clone()]
                    }
                    _ => return None,
                },
            },
        };
        for first in start {
            // The type, then its base types level by level; the first that has the method decides.
            let (mut queue, mut at, mut seen) = (vec![first], 0, HashSet::new());
            while at < queue.len() && at < 12 {
                let raw = queue[at].clone();
                at += 1;
                let name = normalize_type_name(&raw);
                if !seen.insert(name.clone()) {
                    continue;
                }
                let subst = self.generic_subst(facts, &raw);
                let defs: Vec<&SymbolDef> = std::iter::once(facts)
                    .flat_map(|f| &f.symbols)
                    .chain(
                        (self.named_members(method))
                            .filter(|(f, _)| f.lang == facts.lang)
                            .map(|(_, s)| s),
                    )
                    .filter(|s| {
                        s.kind == SymbolKind::Method
                            && s.trait_name.is_none()
                            && s.name == method
                            && s.owner_type.as_deref() == Some(name.as_str())
                            && arity_fits(s, arg_count)
                            // §12.6.4.2: written type arguments pick the methods with that many.
                            && written.is_none_or(|w| {
                                s.decl.type_params.len() == split_top_level(w, ',').len()
                            })
                    })
                    .collect();
                if defs.is_empty() {
                    // The base types, their arguments read through this type's: the same expression
                    // as in `member_raw_in` (infer.rs 1900-1913).
                    queue.extend(
                        files()
                            .flat_map(|f| &f.generics.supers)
                            .filter(|(t, _, _)| *t == name)
                            .map(|(_, sup, args)| {
                                if args.is_empty() {
                                    sup.clone()
                                } else {
                                    let args: Vec<String> =
                                        args.iter().map(|a| apply_subst(a, &subst)).collect();
                                    format!("{sup}<{}>", args.join(", "))
                                }
                            }),
                    );
                    continue;
                }
                // A nested type also sees the type parameters of the generic types around it.
                let outers: Vec<String> = std::iter::once(facts)
                    .filter(|f| f.types.iter().any(|t| t.name == name))
                    .chain(self.declaring_facts(&name, facts.lang))
                    .flat_map(|f| lexical_outers(f, &name))
                    .collect();
                let type_params: Vec<&str> = files()
                    .flat_map(|f| &f.generics.params)
                    .filter(|(t, _)| *t == name || outers.contains(t))
                    .flat_map(|(_, ps)| ps.iter().map(String::as_str))
                    .collect();
                // Overloads of one arity (and same-named types): all of them have to give one type.
                let mut found: Option<String> = None;
                for def in defs {
                    let ty = per_def(def, &type_params, &subst)?;
                    if found.as_ref().is_some_and(|f| squeeze(f) != squeeze(&ty)) {
                        return None;
                    }
                    found = Some(ty);
                }
                return found;
            }
        }
        // Only an extension method has the name.
        match receiver {
            Some(r) if facts.lang == LangId::CSharp && !matches!(r, ReceiverExpr::This) => self
                .cs_extension_fold(
                    facts,
                    enclosing_sym,
                    enclosing_type,
                    byte_offset,
                    r,
                    method,
                    arg_count,
                    per_def,
                ),
            _ => None,
        }
    }

    /// `defs_fold` when no type of the walk declares `method`: the extension methods that
    /// take the receiver (§12.8.10.3), or, for `Ext.M(xs, ..)`, those of the class `Ext`.
    /// `None` where an instance method may exist (a framework type's, `System.Linq`).
    // shortcut: an extension declared in a file no query term loads is not typed.
    #[allow(clippy::too_many_arguments)]
    fn cs_extension_fold(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        recv: &ReceiverExpr,
        method: &str,
        arg_count: usize,
        per_def: &PerDef,
    ) -> Option<String> {
        let methods = || {
            std::iter::once(facts)
                .flat_map(|f| &f.symbols)
                .chain(
                    (self.named_members(method))
                        .filter(|(f, _)| f.lang == LangId::CSharp)
                        .map(|(_, s)| s),
                )
                .filter(|s| {
                    s.kind == SymbolKind::Method && s.trait_name.is_some() && s.name == method
                })
        };
        let declared =
            self.receiver_declared_type(facts, enclosing_sym, enclosing_type, byte_offset, recv);
        let cands: Vec<&SymbolDef> = match (declared, recv) {
            (Some(raw), _) => {
                let (walk, complete) = self.cs_ancestry(&raw);
                if !complete
                    || CS_OBJECT_METHODS.contains(&method)
                    || crate::lang::ELEMENT_LAMBDA_METHODS.contains(&method)
                    || ELEMENT_PRESERVING_METHODS.contains(&method)
                    || (walk.iter())
                        .filter_map(|e| cs_table_entry(&cs_head(e)))
                        .any(|t| t.3.contains(&method))
                {
                    return None;
                }
                methods()
                    .filter(|s| cs_ext_shift(s, Some(recv)) == 1)
                    .filter(|s| arity_fits(s, arg_count + 1) && cs_ext_takes(s, &walk))
                    .collect()
            }
            (None, ReceiverExpr::Ident(n)) => methods()
                .filter(|s| s.trait_name.as_deref() == Some(n) && arity_fits(s, arg_count))
                .collect(),
            _ => return None,
        };
        let mut found: Option<String> = None;
        for def in cands {
            let ty = per_def(def, &[], &[])?;
            if found.as_ref().is_some_and(|f| squeeze(f) != squeeze(&ty)) {
                return None;
            }
            found = Some(ty);
        }
        found
    }

    /// `call_raw` for one method `def` of a type whose type parameters `type_params` have the
    /// arguments `subst`.
    #[allow(clippy::too_many_arguments)]
    fn cs_result_raw(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        byte_offset: usize,
        receiver: Option<&ReceiverExpr>,
        arg_count: usize,
        def: &SymbolDef,
        type_params: &[&str],
        subst: &[(String, String)],
        written: Option<&str>,
        plain: bool,
    ) -> Option<String> {
        let tps = cs_tps(def);
        let scope: Vec<&str> = tps.iter().chain(type_params).copied().collect();
        let mut ret = cs_written_return(def, &scope)?;
        if let Some(q) = def
            .owner_type
            .as_deref()
            .and_then(|o| self.cs_qualified_nested(o, &ret))
        {
            ret = q;
        }
        if !mentions_word(&ret, &scope) {
            // A plain type is answered only where asked for (`plain`): a caller of `call_raw`
            // resolves such a call as before. §8.3.11: a tuple type has no name that caller
            // could resolve; it is answered as written, for the code that reads its elements.
            return (plain || cs_tuple_elems(&ret).is_some()).then_some(ret);
        }
        // A type parameter of the type with no argument here (`this` in a generic class): the
        // caller's own handling stays.
        if type_params
            .iter()
            .any(|p| mentions_word(&ret, &[*p]) && !subst.iter().any(|(s, _)| s == p))
        {
            return None;
        }
        let mut subst = subst.to_vec();
        let needed: Vec<&str> = tps
            .iter()
            .copied()
            .filter(|t| mentions_word(&ret, &[*t]))
            .collect();
        if !needed.is_empty() {
            let own: Vec<(String, String)> = match written {
                Some(text) => tps
                    .iter()
                    .zip(split_top_level(text, ','))
                    .map(|(t, a)| (t.to_string(), a.trim().to_string()))
                    .collect(),
                None => {
                    let site = call_site_at(
                        facts,
                        enclosing_sym,
                        byte_offset,
                        receiver,
                        arg_count,
                        &def.name,
                    )?;
                    self.cs_infer(facts, site, def, &tps, true, None)?
                }
            };
            if needed.iter().any(|t| !own.iter().any(|(p, _)| p == t)) {
                return None;
            }
            // The method's own parameters first: one named like the type's hides it.
            subst.splice(0..0, own);
        }
        Some(apply_subst(&ret, &subst))
    }

    pub(super) fn ts_generic_def<'a>(
        &'a self,
        facts: &'a FileFacts,
        method: &str,
    ) -> Option<&'a SymbolDef> {
        if let Some((file, name)) = self.ts_fn_home(facts, method) {
            let f = if *file == facts.path {
                facts
            } else {
                self.files.get(file)?
            };
            let mut defs = f.symbols.iter().filter(|s| {
                names::code_lang(&f.path, f.lang) == LangId::TypeScript
                    && s.name == *name
                    && s.owner_type.is_none()
            });
            let def = defs.next()?;
            return defs.next().is_none().then_some(def);
        }
        let mut defs = std::iter::once(facts)
            .flat_map(|f| f.symbols.iter().map(move |s| (f, s)))
            .chain(self.named_members(method))
            .filter(|(f, s)| {
                names::code_lang(&f.path, f.lang) == LangId::TypeScript
                    && s.name == method
                    && s.owner_type.is_none()
            });
        let (def_facts, def) = defs.next()?;
        if defs.any(|(f, s)| {
            f.path != def_facts.path
                || s.span.start_byte != def.span.start_byte
                || s.span.end_byte != def.span.end_byte
        }) {
            return None;
        }
        Some(def)
    }

    fn ts_bind_site(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        site: &CallSite,
        def: &SymbolDef,
        tps: &[&str],
        skip: Option<usize>,
    ) -> Option<Vec<(String, String)>> {
        if !site.type_args.is_empty() {
            if site.type_args.len() != tps.len() {
                return None;
            }
            return Some(
                tps.iter()
                    .zip(&site.type_args)
                    .map(|(t, a)| ((*t).to_string(), a.clone()))
                    .collect(),
            );
        }
        let mut subst: Vec<(String, Option<String>)> = Vec::new();
        for (i, (param_raw, arg)) in def.decl.written_params.iter().zip(&site.args).enumerate() {
            if skip == Some(i) {
                continue;
            }
            let arg_type = match arg {
                ArgExpr::Constructed(t) => Some(t.clone()),
                ArgExpr::Ident(n) => self.receiver_declared_type(
                    facts,
                    enclosing_sym,
                    None,
                    site.byte_offset,
                    &ReceiverExpr::Ident(n.clone()),
                ),
                _ => None,
            };
            let ctor_arg = match arg {
                ArgExpr::Ident(n) => {
                    let sym = enclosing_sym.and_then(|i| facts.symbols.get(i));
                    let local_or_param =
                        sym.is_some_and(|s| {
                            s.params.iter().any(|p| p.name == *n)
                                || find_visible_local(&s.locals, n, site.byte_offset, false)
                                    .is_some()
                        }) || find_visible_local(&facts.top_locals, n, site.byte_offset, false)
                            .is_some();
                    let is_type = facts.types.iter().any(|t| t.name == *n)
                        || !self.named_type_defs(n).is_empty();
                    (!local_or_param && is_type).then_some(n.as_str())
                }
                _ => None,
            };
            ts_bind(param_raw, arg_type.as_deref(), ctor_arg, tps, &mut subst);
        }
        Some(
            subst
                .into_iter()
                .filter_map(|(p, v)| v.map(|ty| (p, ty)))
                .collect(),
        )
    }

    /// TS Handbook "Function Overloads": for an overloaded free function, return the first
    /// signature's return type raw whose parameters all accept the call's arguments.
    pub(super) fn ts_overload_raw(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        byte_offset: usize,
        method: &str,
        arg_count: usize,
    ) -> Option<String> {
        fn collect<'f>(f: &'f FileFacts, method: &str, arg_count: usize) -> Vec<&'f SymbolDef> {
            if names::code_lang(&f.path, f.lang) != LangId::TypeScript {
                return Vec::new();
            }
            let mut v: Vec<&SymbolDef> = f
                .symbols
                .iter()
                .filter(|s| {
                    s.owner_type.is_none() && s.name == method && s.params.len() == arg_count
                })
                .collect();
            v.sort_by_key(|s| s.span.start_byte);
            v
        }
        let sigs = if let Some((file, name)) = self.ts_fn_home(facts, method) {
            let f = if *file == facts.path {
                facts
            } else {
                self.files.get(file)?
            };
            collect(f, name, arg_count)
        } else {
            let mut sigs = collect(facts, method, arg_count);
            if sigs.is_empty()
                && let Some((f, _)) = self.named_members(method).find(|(f, s)| {
                    names::code_lang(&f.path, f.lang) == LangId::TypeScript
                        && s.owner_type.is_none()
                        && s.name == method
                        && s.params.len() == arg_count
                })
            {
                sigs = collect(f, method, arg_count);
            }
            sigs
        };
        if sigs.len() < 2 {
            return None;
        }
        let first_ret = sigs.first()?.return_type.as_ref()?.raw.as_str();
        if sigs
            .iter()
            .all(|s| s.return_type.as_ref().map(|r| r.raw.as_str()) == Some(first_ret))
        {
            return None;
        }
        let site = call_site_at(facts, enclosing_sym, byte_offset, None, arg_count, method)?;
        // Return raws of the signatures not rejected before the first fully accepting one.
        let mut open: Vec<&str> = Vec::new();
        for sig in sigs {
            let mut saw_unknown = false;
            let mut rejected = false;
            for (param, arg) in sig.params.iter().zip(site.args.iter()) {
                let Some(pr) = param.type_ref.as_ref() else {
                    saw_unknown = true;
                    continue;
                };
                match ts_accepts(&pr.raw, arg, &|a, p| self.is_subtype_of(a, p)) {
                    Some(true) => {}
                    Some(false) => {
                        rejected = true;
                        break;
                    }
                    None => saw_unknown = true,
                }
            }
            if rejected {
                continue;
            }
            let Some(ret) = sig.return_type.as_ref().map(|r| r.raw.as_str()) else {
                // Implicit `any`, or the implementation: no result type; it ends the search if
                // it accepts.
                if saw_unknown {
                    continue;
                }
                break;
            };
            if !saw_unknown && open.is_empty() {
                return Some(ret.to_string());
            }
            if !open.contains(&ret) {
                open.push(ret);
            }
            if !saw_unknown {
                break;
            }
        }
        // An undecided call is listed under each candidate result (`probable`).
        (open.len() >= 2).then(|| open.join(" | "))
    }

    /// TS §4.15.2 / Handbook "Generics": a free generic function call's result type with its own
    /// type parameters filled from written type arguments or inferred from argument types.
    pub(super) fn ts_call_raw(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        byte_offset: usize,
        method: &str,
        arg_count: usize,
    ) -> Option<String> {
        let def = self.ts_generic_def(facts, method)?;
        let tps: Vec<&str> = def.decl.type_params.iter().map(|t| t.0.as_str()).collect();
        if tps.is_empty() {
            return None;
        }
        let ret = def.return_type.as_ref()?.raw.as_str();
        if !mentions_word(ret, &tps) {
            return None;
        }
        let site = call_site_at(facts, enclosing_sym, byte_offset, None, arg_count, method)?;
        let resolved = self.ts_bind_site(facts, enclosing_sym, site, def, &tps, None)?;
        if tps
            .iter()
            .any(|t| mentions_word(ret, &[*t]) && !resolved.iter().any(|(p, _)| p == t))
        {
            return None;
        }
        Some(apply_subst(ret, &resolved))
    }

    /// TS §4.15.2: a callback parameter typed by a type parameter of the free generic function
    /// it is passed to, bound from the call's written type arguments or its other arguments.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn ts_lambda_param_raw(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        byte_offset: usize,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        arg_index: usize,
        param_index: usize,
    ) -> Option<String> {
        if receiver.is_some() {
            return None;
        }
        let def = self.ts_generic_def(facts, method)?;
        let tps: Vec<&str> = def.decl.type_params.iter().map(|t| t.0.as_str()).collect();
        if tps.is_empty() {
            return None;
        }
        let raw = def.decl.written_params.get(arg_index)?;
        let cb = callback_param_type(raw, param_index)?.raw;
        if !tps.contains(&cb.as_str()) {
            return None;
        }
        // shortcut: the nearest preceding call of that name; a same-named call inside an earlier
        // argument could be taken for it.
        let site = facts
            .calls
            .iter()
            .filter(|c| {
                c.callee_name == method
                    && matches!(c.receiver, None | Some(ReceiverExpr::This))
                    && c.args.len() == arg_count
                    && c.enclosing_symbol == enclosing_sym
                    && c.byte_offset < byte_offset
            })
            .max_by_key(|c| c.byte_offset)?;
        let resolved = self.ts_bind_site(facts, enclosing_sym, site, def, &tps, Some(arg_index))?;
        resolved
            .into_iter()
            .find(|(p, _)| p == &cb)
            .map(|(_, ty)| ty)
    }

    /// §12.6.3: the type parameters `tps` of `def` that the arguments at `site` fix, with their
    /// types. First the bounds the argument types give (§12.6.3.2). Then, with `outputs`, the
    /// bound the value of a lambda or the result of a method group gives the type parameters of
    /// its delegate's result (§12.6.3.8, §12.6.3.14, §12.6.3.15). Without `outputs` (asked for a
    /// lambda's own parameter, §12.6.3.7) such a type parameter is left out: it is fixed only
    /// once that value is known. Left out as well: one no argument bounds, one an argument of
    /// unknown type would bound, one whose bounds do not agree.
    // shortcut: the argument types `cs_arg_types` knows (a call's result is not typed there);
    // `IEnumerable<T>` is not matched against a `List<X>` (the same generic type or an array
    // only); an explicitly typed lambda parameter adds no bound; a lambda's parameters are typed
    // by the first phase alone, so one typed by another lambda's result stays untyped.
    fn cs_infer(
        &self,
        facts: &FileFacts,
        site: &CallSite,
        def: &SymbolDef,
        tps: &[&str],
        outputs: bool,
        skip_arg: Option<usize>,
    ) -> Option<Vec<(String, String)>> {
        let depth = CS_INFER_DEPTH.get();
        if depth >= 8 {
            return None;
        }
        CS_INFER_DEPTH.set(depth + 1);
        let found = self.cs_infer_args(facts, site, def, tps, outputs, skip_arg);
        CS_INFER_DEPTH.set(depth);
        found
    }

    fn cs_infer_args(
        &self,
        facts: &FileFacts,
        site: &CallSite,
        def: &SymbolDef,
        tps: &[&str],
        outputs: bool,
        skip_arg: Option<usize>,
    ) -> Option<Vec<(String, String)>> {
        let params = cs_written(def)?.to_vec();
        let types = self.cs_arg_types(facts, site);
        let named = |text: &str| -> Vec<&str> {
            tps.iter()
                .copied()
                .filter(|t| mentions_word(text, &[*t]))
                .collect()
        };
        let (mut bounds, mut open): (Vec<(&str, String, bool)>, Vec<&str>) =
            (Vec::new(), Vec::new());
        // A bare name is a method group only where no variable of the method hides it.
        // shortcut: the variables of the site's own method; one captured from an outer method
        // by a local function is not seen.
        let hidden = |n: &str| {
            site.enclosing_symbol
                .and_then(|i| facts.symbols.get(i))
                .is_some_and(|s| {
                    s.locals.iter().any(|b| b.name == n) || s.params.iter().any(|p| p.name == n)
                })
        };
        // §12.8.10.3: `xs.Sel(f)` is `Sel(xs, f)`; the receiver is the first argument.
        let shift = cs_ext_shift(def, site.receiver.as_ref());
        if shift == 1
            && let Some(p0) = params.first()
        {
            let bounded = (site.receiver.as_ref())
                .and_then(|r| {
                    self.receiver_declared_type(
                        facts,
                        site.enclosing_symbol,
                        site.enclosing_type.as_deref(),
                        site.byte_offset,
                        r,
                    )
                })
                .is_some_and(|raw| {
                    let t = self.cs_view_as(&raw, &cs_head(p0)).unwrap_or(raw);
                    cs_bounds(p0, &squeeze(&t), tps, false, &mut bounds, &cs_same)
                });
            if !bounded {
                open.extend(named(p0));
            }
        }
        for (i, arg) in site.args.iter().enumerate() {
            let (arg, slot) = match arg {
                ArgExpr::Named { name, value } => (
                    value.as_ref(),
                    def.params.iter().position(|p| p.name == *name),
                ),
                a => (a, Some(i + shift)),
            };
            // An argument a `params` array takes, or one past the list: not read.
            let Some(p) = slot
                .filter(|&s| def.params.get(s).is_some_and(|d| !d.is_variadic))
                .map(|s| params[s].as_str())
            else {
                open.extend(
                    def.params
                        .iter()
                        .zip(&params)
                        .filter(|(d, _)| d.is_variadic)
                        .flat_map(|(_, p)| named(p)),
                );
                continue;
            };
            match (arg, types.get(i).and_then(|t| t.as_deref())) {
                // `null` has no type (§12.6.3.2).
                (_, Some("null")) => {}
                (_, Some(t)) => {
                    // `List<C2>` for `IEnumerable<T>`: through the one view of it (§12.6.3.10).
                    let bounded = cs_bounds(p, t, tps, false, &mut bounds, &cs_same)
                        || p.contains('<')
                            && (self.cs_view_as(t, &cs_head(p))).is_some_and(|v| {
                                cs_bounds(p, &v, tps, false, &mut bounds, &cs_same)
                            });
                    if !bounded {
                        open.extend(named(p));
                    }
                }
                (arg, None) => {
                    let sig = cs_delegate_sig(p);
                    let ret = sig.as_ref().and_then(|(_, ret)| *ret);
                    let ret_tps = ret.map(&named).unwrap_or_default();
                    // §12.6.3.8: the type, as written, of what the argument gives.
                    let value = match (arg, &sig) {
                        _ if !outputs || ret_tps.is_empty() => None,
                        // §12.6.3.14: a lambda's value, read where its body starts, so its own
                        // parameters are in scope.
                        (
                            ArgExpr::Lambda {
                                body: Some((at, body)),
                                ..
                            },
                            Some(_),
                        ) => match body.as_ref() {
                            ReceiverExpr::CallChain {
                                receiver,
                                method,
                                arg_count,
                            } => self.cs_value_call(
                                facts,
                                site,
                                *at,
                                receiver.as_deref(),
                                method,
                                *arg_count,
                                false,
                            ),
                            b => self.receiver_declared_type(
                                facts,
                                site.enclosing_symbol,
                                site.enclosing_type.as_deref(),
                                *at,
                                b,
                            ),
                        },
                        // §12.6.3.15: the method a group converts to takes the delegate's
                        // parameters.
                        (ArgExpr::Member { receiver, name }, Some((ps, _))) => self.cs_value_call(
                            facts,
                            site,
                            site.byte_offset,
                            Some(receiver.as_ref()),
                            name,
                            ps.len(),
                            true,
                        ),
                        (ArgExpr::Ident(name), Some((ps, _))) if !hidden(name) => self
                            .cs_value_call(
                                facts,
                                site,
                                site.byte_offset,
                                None,
                                name,
                                ps.len(),
                                true,
                            ),
                        _ => None,
                    };
                    let bound = match (value, ret) {
                        (Some(v), Some(ret)) => {
                            cs_bounds(ret, &squeeze(&v), tps, false, &mut bounds, &cs_same)
                        }
                        _ => false,
                    };
                    match arg {
                        // §12.6.3.2, §12.6.3.7: an anonymous function bounds nothing in the first
                        // phase; while its value is not known, the type parameters of the
                        // delegate's result are not fixed.
                        ArgExpr::Lambda { .. } if sig.is_some() => {
                            if !bound {
                                open.extend(ret_tps);
                            }
                        }
                        // A method group bounds the delegate's result and nothing else.
                        _ if bound => {}
                        // Java's `parse_args` has no `ArgExpr::Lambda`: the lambda being typed
                        // here does not leave the other arguments' type parameters open.
                        _ if facts.lang == LangId::Java && skip_arg == Some(i) => {}
                        _ => open.extend(named(p)),
                    }
                }
            }
        }
        Some(
            tps.iter()
                .filter(|t| !open.contains(t))
                .filter_map(|t| {
                    let of: Vec<&(&str, String, bool)> =
                        bounds.iter().filter(|b| b.0 == *t).collect();
                    // §12.6.3.12: an exact bound is the type; else the bound every other converts to.
                    let fixed = match of.iter().find(|b| b.2) {
                        Some(e) => &e.1,
                        None => {
                            &of.iter()
                                .find(|c| {
                                    of.iter().all(|o| {
                                        o.1 == c.1 || self.cs_converts(&o.1, &c.1) == Some(true)
                                    })
                                })?
                                .1
                        }
                    };
                    of.iter()
                        .all(|o| {
                            o.1 == *fixed || (!o.2 && self.cs_converts(&o.1, fixed) == Some(true))
                        })
                        .then(|| (t.to_string(), fixed.clone()))
                })
                .collect(),
        )
    }

    /// The result type, as written, of the call `receiver.method(..)` with `arg_count` arguments
    /// that a lambda's body makes at `at` (§12.6.3.14), or that converting a method group to a
    /// delegate with that many parameters makes (`group`, §12.6.3.15): `call_raw` that answers
    /// a plain type too.
    // shortcut: a group's method with type parameters of its own is not read (they would come
    // from the delegate's parameter types); the group's overloads of that arity have to agree,
    // the delegate's parameter types do not pick one.
    #[allow(clippy::too_many_arguments)]
    fn cs_value_call(
        &self,
        facts: &FileFacts,
        site: &CallSite,
        at: usize,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        group: bool,
    ) -> Option<String> {
        let (sym, ty) = (site.enclosing_symbol, site.enclosing_type.as_deref());
        let per_def = |def: &SymbolDef, type_params: &[&str], subst: &[(String, String)]| {
            (!group || def.decl.type_params.is_empty()).then_some(())?;
            self.cs_result_raw(
                facts,
                sym,
                at,
                receiver,
                arg_count,
                def,
                type_params,
                subst,
                None,
                true,
            )
        };
        self.defs_fold(
            facts, sym, ty, at, receiver, method, arg_count, None, &per_def,
        )
        .filter(|raw| raw != "void")
    }

    /// C# §12.6.3.7: the type, as written, of parameter `param_index` of the lambda that starts
    /// at `at` and is argument `arg_index` of `receiver.method(..)`: what the method's delegate
    /// parameter declares there, a type parameter of the method replaced by what the other
    /// arguments fix (`Inf.Map(a, x => ..)`: `S` is the type of `a`), one of the receiver's type
    /// by that type's argument (`depot.Each(x => ..)` on a `Depot<Wheel>`). `None`: as in
    /// `defs_fold`, the delegate type is not read, or a type parameter is not fixed.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lambda_param_raw(
        &self,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        at: usize,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        arg_index: usize,
        param_index: usize,
    ) -> Option<String> {
        // The call the lambda is passed to, found by where the lambda starts.
        let site = if facts.lang == LangId::Java {
            // shortcut: by position, as call_site_at; a same-named call nested between them could be
            // taken; carry the lambda in the args if a real miss shows up.
            facts
                .calls
                .iter()
                .filter(|c| {
                    c.callee_name == method
                        && c.args.len() == arg_count
                        && c.enclosing_symbol == enclosing_sym
                        && c.byte_offset <= at
                })
                .max_by_key(|c| c.byte_offset)?
        } else {
            facts.calls.iter().find(|c| {
                c.callee_name == method
                    && c.type_args.is_empty()
                    && c.args.len() == arg_count
                    && matches!(c.args.get(arg_index), Some(ArgExpr::Lambda { at: a, .. }) if *a == at)
            })?
        };
        let per_def = |def: &SymbolDef, type_params: &[&str], subst: &[(String, String)]| {
            let tps = cs_tps(def);
            // A lambda a `params` array takes is not read.
            let slot = arg_index + cs_ext_shift(def, receiver);
            let param = def.params.get(slot).filter(|p| !p.is_variadic)?;
            // The delegate type as written; with no type parameters of its own the parameter
            // holds it (a class-level constrained `T` makes the two differ: deliberate).
            let delegate = if tps.is_empty() {
                squeeze(&param.type_ref.as_ref()?.raw)
            } else {
                cs_written(def)?.get(slot)?.clone()
            };
            let raw = if facts.lang == LangId::Java {
                // shortcut: an interface declared in a file not loaded yet is not read; load it via
                // files_for_type if a real miss shows up.
                self.java_sam_param(facts, &delegate, param_index, true)?
            } else {
                let (ps, _) = cs_delegate_sig(&delegate)?;
                (*ps.get(param_index)?).to_string()
            };
            // A type parameter of the type with no argument here (`this` in a generic class).
            if type_params.iter().any(|p| {
                !tps.contains(p) && mentions_word(&raw, &[*p]) && !subst.iter().any(|(s, _)| s == p)
            }) {
                return None;
            }
            let mut subst = subst.to_vec();
            let needed: Vec<&str> = tps
                .iter()
                .copied()
                .filter(|t| mentions_word(&raw, &[*t]))
                .collect();
            if !needed.is_empty() {
                // The first phase alone: see `cs_infer`.
                let own = self.cs_infer(
                    facts,
                    site,
                    def,
                    &tps,
                    false,
                    (facts.lang == LangId::Java).then_some(arg_index),
                )?;
                if needed.iter().any(|t| !own.iter().any(|(p, _)| p == t)) {
                    return None;
                }
                subst.splice(0..0, own);
            }
            Some(apply_subst(&raw, &subst))
        };
        self.defs_fold(
            facts,
            enclosing_sym,
            enclosing_type,
            at,
            receiver,
            method,
            arg_count,
            None,
            &per_def,
        )
    }

    /// JLS 9.9: parameter `index` of a functional interface's single abstract method, with
    /// type arguments from `iface` substituted.
    // shortcut: abstract methods inherited from superinterfaces are not counted.
    pub(super) fn java_sam_param(
        &self,
        facts: &FileFacts,
        iface: &str,
        index: usize,
        keep_tparams: bool,
    ) -> Option<String> {
        let base = normalize_type_name(iface);
        let has_iface = self.named_type_defs(&base).into_iter().any(|(f, td)| {
            f.lang == LangId::Java && td.name == base && td.kind == TypeKind::Interface
        });
        if !has_iface {
            return None;
        }
        let mut sam: Option<&SymbolDef> = None;
        for p in self.files_declaring(&base) {
            let Some(f) = self.files.get(&p).filter(|f| f.lang == LangId::Java) else {
                continue;
            };
            if !f
                .types
                .iter()
                .any(|td| td.name == base && td.kind == TypeKind::Interface)
            {
                continue;
            }
            for s in &f.symbols {
                if s.owner_type.as_deref() == Some(base.as_str())
                    && s.kind == SymbolKind::Method
                    && s.decl.has(MOD_NO_BODY)
                    && !s.decl.has(MOD_DEFAULT)
                    && !s.decl.has(MOD_STATIC)
                    && !s.decl.has(MOD_PRIVATE)
                {
                    if sam.is_some() {
                        return None;
                    }
                    sam = Some(s);
                }
            }
        }
        let raw = sam?.params.get(index)?.type_ref.as_ref()?.raw.as_str();
        let out = apply_subst(raw, &self.generic_subst(facts, iface));
        let ok = keep_tparams
            || !is_type_param(&out)
            || self
                .named_type_defs(&out)
                .into_iter()
                .any(|(f, td)| f.lang == LangId::Java && td.name == out)
            || !self.files_for_type(&out, facts).is_empty();
        (!out.is_empty() && ok).then_some(out)
    }

    /// C# §12.6.3.8: `cs_infer` reads a lambda's value and a method group from loaded files
    /// only; this loads them, by resolving each such argument of the generic call
    /// `receiver.method(..)` the usual way and dropping the answer.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn cs_load_values(
        &mut self,
        file_path: &Path,
        facts: &FileFacts,
        enclosing_sym: Option<usize>,
        enclosing_type: Option<&str>,
        byte_offset: usize,
        receiver: Option<&ReceiverExpr>,
        method: &str,
        arg_count: usize,
        depth: u8,
    ) {
        // Only a method with type parameters of its own infers from them.
        let generic = std::iter::once(facts)
            .filter(|f| f.lang == LangId::CSharp)
            .flat_map(|f| &f.symbols)
            .chain(
                (self.named_members(method))
                    .filter(|(f, _)| f.lang == LangId::CSharp)
                    .map(|(_, s)| s),
            )
            .any(|s| s.name == method && !s.decl.type_params.is_empty());
        if !generic {
            return;
        }
        let Some(site) = call_site_at(
            facts,
            enclosing_sym,
            byte_offset,
            receiver,
            arg_count,
            method,
        ) else {
            return;
        };
        let values: Vec<(usize, ReceiverExpr)> = site
            .args
            .iter()
            .filter_map(|a| match a {
                ArgExpr::Lambda {
                    body: Some((at, body)),
                    ..
                } => Some((*at, body.as_ref().clone())),
                // A method group, read as a call of it: the walk loads the file of the type
                // that declares it, whatever the number of arguments.
                ArgExpr::Member { receiver, name } => Some((
                    site.byte_offset,
                    ReceiverExpr::CallChain {
                        receiver: Some(receiver.clone()),
                        method: name.clone(),
                        arg_count: 0,
                    },
                )),
                _ => None,
            })
            .collect();
        let blind = self.blind_hits;
        for (at, value) in values {
            let here = CallSite {
                type_args: Vec::new(),
                ref_args: 0,
                callee_name: String::new(),
                receiver: None,
                args: Vec::new(),
                enclosing_symbol: enclosing_sym,
                enclosing_type: enclosing_type.map(str::to_string),
                line: 0,
                byte_offset: at,
            };
            self.resolve_receiver_type(file_path, facts, &here, &value, depth + 1);
        }
        // The walk only loads files: what it guessed is not this call's answer.
        self.blind_hits = blind;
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
            .named_members("this")
            .filter(|(f, _)| f.lang == LangId::CSharp)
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
                    split: false,
                })
                .collect();
            self.cs_binds(facts, site, &overloads, None) == Some(true)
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
        types: Option<Vec<Option<String>>>,
    ) -> Option<bool> {
        let types = types.unwrap_or_else(|| self.cs_arg_types(facts, call));
        // §7.5: a private overload is a candidate only inside its type, nested types included.
        let reachable =
            |o: &&CsOverload| !o.private || within_type(facts, call, cs_declaring(&o.def));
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

/// Whether `arg` is accepted by TS parameter type `param_raw`: `None` when unknown.
fn ts_accepts(
    param_raw: &str,
    arg: &ArgExpr,
    subtype: &dyn Fn(&str, &str) -> bool,
) -> Option<bool> {
    let raw = param_raw.trim();
    match arg {
        ArgExpr::Literal(PrimitiveType::Null) => Some(true),
        ArgExpr::Literal(lit) => {
            let ok = split_top_level(raw, '|').into_iter().any(|part| {
                let p = part.trim().trim_matches(|c| c == '(' || c == ')').trim();
                match lit {
                    PrimitiveType::String => {
                        p == "string"
                            || (p.len() >= 2
                                && ((p.starts_with('"') && p.ends_with('"'))
                                    || (p.starts_with('\'') && p.ends_with('\''))
                                    || (p.starts_with('`') && p.ends_with('`'))))
                    }
                    PrimitiveType::Int | PrimitiveType::Float => p == "number",
                    PrimitiveType::Bool => p == "boolean",
                    _ => false,
                }
            });
            match lit {
                PrimitiveType::String
                | PrimitiveType::Int
                | PrimitiveType::Float
                | PrimitiveType::Bool => Some(ok),
                _ => None,
            }
        }
        ArgExpr::Constructed(t) => {
            let base = normalize_type_name(raw);
            let is_prim = matches!(
                base.as_str(),
                "string" | "number" | "boolean" | "bigint" | "symbol"
            );
            if base == *t || matches!(base.as_str(), "any" | "unknown" | "object") || raw == "{}" {
                Some(true)
            } else if is_prim {
                Some(false)
            } else if subtype(t, &base) {
                Some(true)
            } else {
                // weaker by design: TypeScript is structural, so whether an unrelated class is
                // assignable is not computed; the call then has no overload-typed result.
                None
            }
        }
        _ => None,
    }
}
