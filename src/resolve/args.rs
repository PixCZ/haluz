//! Arguments and arity: whether a call's arguments fit a definition's parameters.

use super::*;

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
            ArgExpr::Unknown => None,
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
