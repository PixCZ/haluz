//! Arguments and arity: whether a call's arguments fit a definition's parameters.

use super::*;
use crate::ir::{
    MOD_EXPLICIT, MOD_INTERNAL, MOD_PROTECTED, MOD_PUBLIC, PrimitiveType, cs_delegate_sig,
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
        if facts.lang.typed_by_rules()
            && let Some(site) = java_arg_site(call, arg)
        {
            let (ty, _) = self.rule_type(facts, &site, site.receiver.as_ref()?)?;
            return Some(java_value_type(&ty, arg));
        }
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
            // A C# `new List<C1>()` keeps its type arguments in the IR; here the name.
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

/// The site that asks the rules for the type of `arg` as a value ([`rules::Only::asks`]);
/// `None` for one they need not infer (a literal, `new T()`) or do not read (a lambda).
pub(super) fn java_arg_site(call: &CallSite, arg: &ArgExpr) -> Option<CallSite> {
    let receiver = match arg {
        ArgExpr::Ident(n) => ReceiverExpr::Ident(n.clone()),
        ArgExpr::Call {
            receiver,
            method,
            arg_count,
        } => ReceiverExpr::CallChain {
            receiver: receiver.clone(),
            method: method.clone(),
            arg_count: *arg_count,
        },
        _ => return None,
    };
    Some(CallSite {
        callee_name: String::new(),
        receiver: Some(receiver),
        args: Vec::new(),
        ..call.clone()
    })
}

/// The type name (no type arguments, `[]` kept) of a value the rules type as `ty`. They read
/// `o.orElseThrow()` and `xs.stream()` as what they are called on.
fn java_value_type(ty: &str, arg: &ArgExpr) -> String {
    let base = |t: &str| match t.split_once('<') {
        Some((b, _)) if t.ends_with("[]") => format!("{b}[]"),
        Some((b, _)) => b.to_string(),
        None => t.to_string(),
    };
    let name = base(ty);
    match arg {
        ArgExpr::Call { method, .. } if method == "stream" && infer::is_collection(ty) => {
            "Stream".to_string()
        }
        ArgExpr::Call { method, .. }
            if method.starts_with("orElse") && normalize_type_name(&name) == "Optional" =>
        {
            infer::generic_args(ty).first().map_or(name, |a| base(a))
        }
        _ => name,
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

/// The library's value types a parameter often is.
const CS_LIB_VALUES: [&str; 6] = [
    "DateTime",
    "DateTimeOffset",
    "DateOnly",
    "TimeOnly",
    "TimeSpan",
    "Guid",
];

/// Whether `t` is a C# keyword that names a type: no file declares it.
pub(super) fn cs_keyword_type(t: &str) -> bool {
    CS_SIMPLE.contains(&t) || matches!(t, "object" | "void" | "var" | "dynamic" | "nint" | "nuint")
}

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

/// The site of the call `receiver.name(..)` with `arg_count` arguments, asked about at
/// `byte_offset` in the method `enclosing_sym`.
// shortcut: the site is found by position, the arguments are not carried in the receiver. In
// `M(M(x, y), z)` the inner `M`, asked as an argument of the outer one, finds the outer site;
// carry the arguments in `ReceiverExpr::CallChain` when a real miss shows up.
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

impl QuerySession {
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
        let lifted = t.ends_with('?') && !nullable;
        let (t, p) = (cs_name(t), cs_name(p));
        let simple = |x: &str| CS_SIMPLE.contains(&x);
        // §10.2.6: no implicit conversion of a `T?` to the value type `T`.
        if lifted && (simple(p) && p != "string" || CS_LIB_VALUES.contains(&p)) {
            return Some(false);
        }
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

    /// C# §12.6.4: whether `call` binds to an overload the signature query names rather than to
    /// a rival; `None` when the argument types known here do not decide it (the call is listed as
    /// probable).
    pub(super) fn cs_binds(
        &self,
        facts: &FileFacts,
        call: &CallSite,
        overloads: &[CsOverload],
        types: Vec<Option<String>>,
    ) -> Option<bool> {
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
