//! Overloads and changed declarations in impact. Callers are found by name, so a change to one
//! overload would count the callers of its untouched siblings too: a call whose argument count
//! fits only an untouched overload calls that one. Read from declaration text, the same way for
//! the new source, the diff's removed lines and a lookup's signatures; whatever cannot be read
//! keeps every caller. A changed declaration is compared with its old text the same way: a call
//! its change cannot break (a new optional parameter it does not pass, a renamed one it passes
//! by position) is no breaking caller.

use crate::ir::{LangId, SymbolDef, eq_ignore_case};

/// How many arguments a declaration takes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Arity {
    required: usize,
    /// `None`: varargs.
    max: Option<usize>,
}

impl Arity {
    fn fits(self, n: usize) -> bool {
        n >= self.required && self.max.is_none_or(|m| n <= m)
    }
}

/// The changed (or removed) overloads of a target and its siblings in the same owner, each
/// sibling with how risky its own change is (`change_rank`, 4 for none).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Overloads {
    pub(super) touched: Vec<Arity>,
    pub(super) untouched: Vec<(Arity, u8)>,
    /// The target's own `change_rank`.
    pub(super) rank: u8,
}

impl Overloads {
    /// Whether a call with `n` arguments is this target's: `None` when it means a sibling (one
    /// that alone fits it, or a riskier change that fits it too, or that takes a call no
    /// overload fits), else whether a sibling fits it as well.
    pub(super) fn claims(&self, n: usize) -> Option<bool> {
        let mine = self.touched_fits(n);
        let fitting = || self.untouched.iter().filter(|(a, _)| a.fits(n));
        let riskier = |r: u8| r < self.rank;
        if fitting().any(|&(_, r)| riskier(r)) {
            return None;
        }
        match (mine, fitting().next().is_some()) {
            (true, other) => Some(other),
            (false, true) => None,
            // No overload fits it: the riskiest change answers for it.
            (false, false) => match self.untouched.iter().any(|&(_, r)| riskier(r)) {
                true => None,
                false => Some(false),
            },
        }
    }

    /// A call with `n` arguments fits a changed or removed overload.
    pub(super) fn touched_fits(&self, n: usize) -> bool {
        self.touched.iter().any(|a| a.fits(n))
    }
}

/// Languages whose overloads are separate methods told apart by their arguments (TypeScript's
/// overload signatures share one body; Scala's implicit parameter lists hide arguments). C is
/// in: a `.h` header parses as C and may hold C++ classes, and a C file's one definition per
/// name has no sibling to tell apart.
pub(super) fn overloaded(lang: LangId) -> bool {
    matches!(
        lang,
        LangId::Java
            | LangId::CSharp
            | LangId::Kotlin
            | LangId::Cpp
            | LangId::C
            | LangId::VisualBasic
    )
}

/// The arity of the declaration `d` in `src`; `None` when it cannot be read.
pub(super) fn arity_of(src: &str, d: &SymbolDef, vb: bool) -> Option<Arity> {
    let text = src.get(d.span.start_byte..d.span.end_byte)?;
    declared_arities(text, &d.name, vb)?.first().copied()
}

/// Parameter counts of the declarations of `name` in `text` (`\0` ends a run of lines), in
/// order; `None` when one does not close its parameter list or takes a C# `this` receiver.
/// `vb`: Visual Basic, whose names match in any case and are declared by `Sub`, `Function`
/// or `Property` right before them.
pub(super) fn declared_arities(text: &str, name: &str, vb: bool) -> Option<Vec<Arity>> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = Vec::new();
    let at_name = |at: usize| {
        let cand = text.get(at..at + name.len())?;
        (cand == name || (vb && eq_ignore_case(cand, name))).then_some(at)
    };
    for at in text.char_indices().filter_map(|(at, _)| at_name(at)) {
        let after = &text[at + name.len()..];
        if text[..at].ends_with(word) || after.starts_with(word) {
            continue;
        }
        // `Foo<T>(`: C# and Kotlin type parameters after the name; VB's `Foo(Of T)(`.
        let after = after.trim_start();
        let after = match after.strip_prefix('<') {
            Some(rest) => rest.get(rest.find('>')? + 1..)?.trim_start(),
            None if vb
                && after
                    .get(..4)
                    .is_some_and(|o| o.eq_ignore_ascii_case("(of ")) =>
            {
                after.get(after.find(')')? + 1..)?.trim_start()
            }
            None => after,
        };
        let Some(params) = after.strip_prefix('(') else {
            continue;
        };
        let line_start = text[..at].rfind(['\n', '\0']).map_or(0, |i| i + 1);
        let head = &text[line_start..at];
        let declared = if vb {
            let last = head.split_whitespace().last().unwrap_or("");
            ["sub", "function", "property"]
                .iter()
                .any(|k| last.eq_ignore_ascii_case(k))
        } else {
            declares(head)
        };
        if declared {
            out.push(parse_params(params)?);
        }
    }
    Some(out)
}

/// The line before a name and its `(` reads as a declaration's modifiers and return type
/// (`public int`, `void Cart::`, `fun`), not a call (`x = `, `return `, `a.`, `if (`).
fn declares(head: &str) -> bool {
    const NOT_DECL: &[&str] = &[
        "return", "new", "await", "throw", "yield", "else", "case", "in", "is", "as", "not", "and",
        "or", "typeof", "sizeof", "delete", "co_await",
    ];
    let head = head.trim();
    // `void Cart::total(`: the owner's path belongs to the name.
    let head = match head.strip_suffix("::") {
        Some(h) => h.trim_end_matches(|c: char| c.is_alphanumeric() || c == '_'),
        None => head,
    }
    .trim_end();
    let last_word = head
        .rsplit(|c: char| !(c.is_alphanumeric() || c == '_'))
        .next()
        .unwrap_or("");
    head.chars().any(char::is_alphanumeric)
        && !["//", "/*", "*", "#"].iter().any(|p| head.starts_with(p))
        && head.ends_with(|c: char| {
            c.is_alphanumeric() || matches!(c, '_' | '>' | ']' | '?' | '*' | '&')
        })
        && !head.contains('=')
        && !NOT_DECL.contains(&last_word)
}

/// `int a, String... rest)`, `x: Int = 1, block: () -> Unit)`: the parameter list after `(`.
fn parse_params(params: &str) -> Option<Arity> {
    let mut parts: Vec<&str> = Vec::new();
    let (mut start, mut depth) = (0usize, 0i32);
    let mut end = None;
    for (i, c) in params.char_indices() {
        match c {
            '\0' => return None,
            '(' | '[' | '{' | '<' => depth += 1,
            ')' if depth == 0 => {
                end = Some(i);
                break;
            }
            // `->` in a Kotlin function type is no closing bracket.
            '>' if params[..i].ends_with('-') => {}
            ')' | ']' | '}' | '>' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(&params[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&params[start..end?]);
    let parts: Vec<&str> = parts
        .into_iter()
        .map(str::trim)
        .filter(|p| !p.is_empty() && *p != "void")
        .collect();
    if parts.first().is_some_and(|p| p.starts_with("this ")) {
        return None;
    }
    let variadic = |p: &str| {
        p.contains("...")
            || p.starts_with("params ")
            || p.contains("vararg ")
            || p.get(..11)
                .is_some_and(|w| w.eq_ignore_ascii_case("paramarray "))
    };
    let optional = |p: &str| p.contains('=') && !p.contains("==");
    let mut required = parts
        .iter()
        .filter(|p| !variadic(p) && !optional(p))
        .count();
    // Kotlin `f(a) { .. }`: a trailing lambda is passed after the parentheses.
    if parts.last().is_some_and(|p| p.contains("->")) {
        required = required.saturating_sub(1);
    }
    let max = (!parts.iter().any(|p| variadic(p))).then_some(parts.len());
    Some(Arity { required, max })
}

/// A parameter as a call sees it.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Param {
    /// The name a named argument binds to.
    name: Option<String>,
    /// Its type and the modifiers that matter to a caller: what an argument must still fit.
    shape: String,
    optional: bool,
    variadic: bool,
    /// Python's keyword-only parameters, after `*` or `*args`, and `**kwargs`: no positional
    /// argument binds to them.
    keyword: bool,
}

/// How an old and a new declaration of one name differ.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum DeclChange {
    /// Only layout, comments or a trailing comma.
    Same,
    /// Only what each call decides by its arguments (`Contract::breaks`).
    Calls(Box<Contract>),
    /// Anything else, or anything not understood.
    Breaks,
}

/// A changed declaration's old and new parameters (`None` for one without a list, whose other
/// change was harmless): a call breaks unless its arguments fit both alike.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Contract {
    name: String,
    lang: LangId,
    old: Option<Vec<Param>>,
    new: Option<Vec<Param>>,
    /// The visibility it narrowed to (0 private .. 2 protected): callers outside that scope
    /// break, which only their place tells.
    pub(super) narrowed: Option<u8>,
    /// Its old and new return type, when that changed: a call that uses the result may break.
    returns: Option<Retyped>,
}

/// An old and a new return type.
type Retyped = (String, String);

/// Compares the old and new text of the declaration of `name` (from its line start up to its
/// body), in `lang`.
pub(super) fn compare_decls(old: &str, new: &str, name: &str, lang: LangId) -> DeclChange {
    let (old, new) = (squeeze(old, lang), squeeze(new, lang));
    if old == new {
        return DeclChange::Same;
    }
    let name = if lang.is_case_insensitive() {
        name.to_lowercase()
    } else {
        name.to_string()
    };
    let (Some((o_rest, o_params)), Some((n_rest, n_params))) =
        (split_decl(&old, &name), split_decl(&new, &name))
    else {
        return DeclChange::Breaks;
    };
    if o_params.is_some() != n_params.is_some() {
        return DeclChange::Breaks;
    }
    let Some((narrowed, returns)) = rest_change(&o_rest, &n_rest, lang) else {
        return DeclChange::Breaks;
    };
    // A parameter of a Go type parameter's type takes what its constraint allows: only types
    // tell, so any argument fits it.
    let generic = |text: &str| {
        (lang == LangId::Go)
            .then(|| {
                text.find(&format!("{name}["))
                    .map(|i| &text[i + name.len()..])
            })
            .flatten()
            .and_then(type_params)
            .map_or_else(Vec::new, |(ts, _)| ts)
    };
    let params = |p: Option<&str>, text: &str| {
        let generic = generic(text);
        p.map(|p| {
            parse_param_list(p, lang).map(|ps| {
                (ps.into_iter())
                    .map(|mut p| {
                        if let Some((ty, marks)) = p.shape.split_once('|')
                            && generic.iter().any(|g| g == ty)
                        {
                            p.shape = format!("any|{marks}");
                        }
                        p
                    })
                    .collect::<Vec<_>>()
            })
        })
    };
    match (params(o_params, &old), params(n_params, &new)) {
        (Some(None), _) | (_, Some(None)) => DeclChange::Breaks,
        (old, new) => DeclChange::Calls(Box::new(Contract {
            name,
            lang,
            old: old.flatten(),
            new: new.flatten(),
            narrowed,
            returns,
        })),
    }
}

/// The declaration `head` of `name` as a contract that did not change: what a call fitting this
/// unchanged variant (a `cfg` or `#ifdef` twin of a changed one) passes. `None` when not read.
pub(super) fn unchanged(head: &str, name: &str, lang: LangId) -> Option<Contract> {
    let name = match lang.is_case_insensitive() {
        true => name.to_lowercase(),
        false => name.to_string(),
    };
    let head = squeeze(head, lang);
    let params = parse_param_list(split_decl(&head, &name)?.1?, lang)?;
    Some(Contract {
        name,
        lang,
        old: Some(params.clone()),
        new: Some(params),
        narrowed: None,
        returns: None,
    })
}

/// The constructor a type's members make (Python's dataclass fields, the fields of a Lombok
/// `@AllArgsConstructor`), old and new, each member written as a parameter of `lang`. `None`
/// when one is not read.
pub(super) fn member_ctor(
    name: &str,
    lang: LangId,
    old: &[String],
    new: &[String],
) -> Option<Contract> {
    let read = |ps: &[String]| parse_param_list(&squeeze(&ps.join(","), lang), lang);
    Some(Contract {
        name: name.to_string(),
        lang,
        old: Some(read(old)?),
        new: Some(read(new)?),
        narrowed: None,
        returns: None,
    })
}

/// A constructor named apart from its type, called as the type (`new Cart(..)`, `Cart(..)`).
pub(super) fn ctor_named_apart(name: &str, lang: LangId) -> bool {
    match lang {
        LangId::Python => name == "__init__",
        LangId::TypeScript | LangId::JavaScript => name == "constructor",
        LangId::Php => name.eq_ignore_ascii_case("__construct"),
        LangId::Ruby => name == "initialize",
        LangId::VisualBasic => name.eq_ignore_ascii_case("new"),
        _ => false,
    }
}

impl Contract {
    /// Whether the use of the target on `line` (a caller's source line) may break: some call of
    /// it there whose arguments do not fit the new declaration as they fit the old one, or a use
    /// not read as a call. `owner`: the target's type, the name a constructor is called by;
    /// `is_type`: a type's other mentions do not call it.
    /// `retyped`: whether an argument (and the new parameter's shape) may fit anyway: a variable
    /// whose declaration the diff changed too, or one declared with the new parameter's type.
    pub(super) fn breaks(
        &self,
        line: &str,
        owner: Option<&str>,
        is_type: bool,
        retyped: &dyn Fn(&str, &str) -> bool,
    ) -> bool {
        // No parameter list and no return type: a field, constant or type whose declaration
        // changed harmlessly (narrowing is judged by the caller's place).
        if self.old.is_none() && self.new.is_none() && self.returns.is_none() {
            return false;
        }
        let ctor = ctor_named_apart(&self.name, self.lang) || owner.is_some_and(|o| o == self.name);
        let name = match owner {
            Some(o) if ctor => o,
            _ => &self.name,
        };
        let uses = call_args(line, name, self.lang);
        if uses.is_empty() {
            return !is_type;
        }
        // A changed return type breaks a use that states the old type or uses a result that is
        // gone; any other use may still fit (a wider or narrower type): only a type check tells.
        let used = || {
            (self.returns.as_ref()).is_some_and(|(old, new)| {
                !result_ignored(line, name, self.lang)
                    && (no_value(new, self.lang)
                        || states_type(line, name, old)
                        || results(old, self.lang) != results(new, self.lang)
                        || clashes(line, name, old, new, self.lang))
            })
        };
        // Go's `Handlers[k](1)` indexes a field: only a declaration with parameters takes type
        // arguments.
        let indexed =
            self.lang == LangId::Go && self.old.is_none() && line.contains(&format!("{name}["));
        uses.iter().any(|u| match u {
            Some(args) if !indexed => !self.fits(args, retyped) || used(),
            // A type's or constructor's name not called: `Cart x`, `c: Cart`; a method passed
            // as a value (`s::count`) fits a changed return type as its use decides; a retyped
            // field's read does not.
            _ => {
                !is_type
                    && !ctor
                    && !(self.old.is_some() && self.returns_only())
                    && !self.nil_checked(line, name)
            }
        })
    }

    /// Whether `line` compares Go's `name` with `nil` while its new type still takes `nil`.
    fn nil_checked(&self, line: &str, name: &str) -> bool {
        let nilable = |t: &str| {
            ["func", "*", "[]", "map[", "chan"]
                .iter()
                .any(|p| t.starts_with(p))
        };
        let word = |c: char| c.is_alphanumeric() || c == '_';
        self.lang == LangId::Go
            && (self.returns.as_ref()).is_some_and(|(_, new)| nilable(new))
            && line.match_indices(name).any(|(at, _)| {
                let after = &line[at + name.len()..];
                !line[..at].ends_with(word)
                    && ["!= nil", "== nil"]
                        .iter()
                        .any(|n| after.trim_start().starts_with(n))
            })
    }

    /// Whether `line` calls it with arguments its old declaration took: a call that another
    /// constructor serves is not this one's, and a mention beside the call (`Cart c = new
    /// Cart(1)`) calls nothing.
    pub(super) fn accepted_before(&self, line: &str) -> bool {
        let old = Contract {
            new: self.old.clone(),
            ..self.clone()
        };
        let calls: Vec<Vec<String>> = (call_args(line, &self.name, self.lang).into_iter())
            .flatten()
            .collect();
        !calls.is_empty() && calls.iter().all(|a| old.fits(a, &|_, _| false))
    }

    /// Whether only its return type changed: a use it does not mark may still not fit.
    pub(super) fn returns_only(&self) -> bool {
        self.returns.is_some() && self.old == self.new && self.narrowed.is_none()
    }

    /// Its new parameter count (its old one without a new list).
    pub(super) fn arity(&self) -> Option<usize> {
        self.new.as_ref().or(self.old.as_ref()).map(Vec::len)
    }

    /// Whether its parameters changed (not only its visibility or return type).
    pub(super) fn changes_params(&self) -> bool {
        self.old != self.new
    }

    /// Whether `line` calls it with arguments this unchanged declaration takes.
    pub(super) fn accepts(&self, line: &str) -> bool {
        let uses = call_args(line, &self.name, self.lang);
        !uses.is_empty()
            && uses
                .iter()
                .all(|u| u.as_ref().is_some_and(|a| self.fits(a, &|_, _| false)))
    }

    /// Whether an implementor whose own declarations of the method are `decls` no longer
    /// implements the changed one. TypeScript's structural typing accepts a method taking fewer
    /// parameters, each of the same type where both say one: only a conflict breaks. Java, C#,
    /// Kotlin, Rust and Swift need the new parameters exactly. One that declares none inherits
    /// it, and one not read is no conflict.
    pub(super) fn implementor_breaks(&self, decls: &[String]) -> bool {
        let Some(new) = &self.new else {
            return false;
        };
        let read: Option<Vec<Vec<Param>>> = (decls.iter())
            .map(|d| {
                let d = squeeze(d, self.lang);
                let params = split_decl(&d, &self.name)?.1?;
                parse_param_list(params, self.lang)
            })
            .collect();
        let ty = |p: &Param| p.shape.split('|').next().unwrap_or("").to_string();
        let fits = |own: &[Param]| match self.lang {
            LangId::TypeScript | LangId::JavaScript => {
                own.iter().skip(new.len()).all(|p| p.optional || p.variadic)
                    && own.iter().zip(new).all(|(o, n)| {
                        let (o, n) = (ty(o), ty(n));
                        o.is_empty() || n.is_empty() || o == n
                    })
            }
            _ => own
                .iter()
                .map(|p| &p.shape)
                .eq(new.iter().map(|p| &p.shape)),
        };
        read.is_some_and(|ps| !ps.is_empty() && !ps.iter().any(|p| fits(p)))
    }

    fn fits(&self, args: &[String], retyped: &dyn Fn(&str, &str) -> bool) -> bool {
        let (Some(old), Some(new)) = (&self.old, &self.new) else {
            return true;
        };
        let mut positional = 0usize;
        let mut named: Vec<String> = Vec::new();
        for a in args {
            // A spread (`*args`, `...xs`); Rust's, Go's and C's `*x` dereferences.
            if a.starts_with('*')
                && !matches!(
                    self.lang,
                    LangId::Rust | LangId::Go | LangId::C | LangId::Cpp
                )
                || a.starts_with("...")
                || a.starts_with('&') && self.lang == LangId::Ruby
            {
                return false;
            }
            match named_arg(a, self.lang) {
                Some(n) => named.push(n),
                None if named.is_empty() => positional += 1,
                None => return false,
            }
        }
        let at = |ps: &[Param], i: usize| {
            let mut ps = ps.iter().filter(|p| !p.keyword);
            let last = ps.clone().next_back().filter(|p| p.variadic);
            ps.nth(i).or(last).cloned()
        };
        for (i, arg) in args.iter().enumerate().take(positional) {
            match (at(old, i), at(new, i)) {
                (Some(o), Some(n))
                    if (o.variadic == n.variadic || n.variadic)
                        && (widens(&o.shape, &n.shape, o.variadic != n.variadic, self.lang)
                            || retyped(arg, &n.shape)
                            || literal_binds(arg, &n.shape, self.lang))
                        && literal_fits(arg, &n.shape) => {}
                _ => return false,
            }
        }
        let ci = self.lang.is_case_insensitive();
        let by_name = |ps: &[Param], n: &str| {
            ps.iter().position(|p| {
                p.name
                    .as_deref()
                    .is_some_and(|m| m == n || ci && eq_ignore_case(m, n))
            })
        };
        // Whether a positional argument binds `ps[i]`.
        let bound = |ps: &[Param], i: usize| {
            !ps[i].keyword && ps[..i].iter().filter(|p| !p.keyword).count() < positional
        };
        for n in &named {
            match (by_name(old, n), by_name(new, n)) {
                (Some(o), Some(i))
                    if !bound(new, i) && same_shape(&old[o].shape, &new[i].shape, self.lang) => {}
                _ => return false,
            }
        }
        new.iter().enumerate().all(|(i, p)| {
            bound(new, i)
                || p.optional
                || p.variadic
                || named.iter().any(|n| by_name(new, n) == Some(i))
        })
    }
}

/// `a` as a named argument in a language that has them: `b = 1` (Python, Kotlin, Scala),
/// `b: 1` (C#, Swift, PHP, Ruby), `b := 1` (Visual Basic).
fn named_arg(a: &str, lang: LangId) -> Option<String> {
    let seps: &[&str] = match lang {
        LangId::Python | LangId::Kotlin | LangId::Scala => &["="],
        LangId::CSharp | LangId::Swift | LangId::Php | LangId::Ruby => &[":"],
        LangId::VisualBasic => &[":="],
        _ => return None,
    };
    let end = a.find(|c: char| !(c.is_alphanumeric() || c == '_'))?;
    let rest = a[end..].trim_start();
    let sep = seps.iter().find(|s| rest.starts_with(**s))?;
    let after = &rest[sep.len()..];
    (end > 0 && !after.starts_with(['=', ':'])).then(|| a[..end].to_string())
}

/// Whether the call of `name` on `line` is a statement of its own, its result dropped: nothing
/// but a receiver chain before it (`self.`, `a::b::`, `await`, Go's `go`/`defer`, a discard
/// `_ =`), nothing but
/// `;` after it. Rust's and the C family's need the `;` (else it may be a value), Python's and
/// Go's none.
fn result_ignored(line: &str, name: &str, lang: LangId) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let Some((pre, rest)) = around_call(line.trim(), name) else {
        return false;
    };
    let mut pre = pre.trim_start();
    for lead in ["let _ =", "_ =", "await ", "go ", "defer ", "try "] {
        pre = pre.strip_prefix(lead).unwrap_or(pre).trim_start();
    }
    // A chain of names and calls: no assignment, `return`, operator or argument list of its own;
    // not a line continuing a statement begun above (`.build();`). The chain's own closed
    // argument lists do not count (`self.account(*id)?.debit(b);`).
    let mut depth = 0usize;
    let mut outer = String::new();
    for c in pre.chars() {
        match c {
            '(' => depth += 1,
            ')' => match depth.checked_sub(1) {
                Some(d) => depth = d,
                None => return false,
            },
            _ if depth == 0 => outer.push(c),
            _ => {}
        }
    }
    let chain = depth == 0
        && !(lang == LangId::Rust && pre.starts_with('.'))
        && (outer.chars()).all(|c| word(c) || matches!(c, '.' | ':' | '?' | '!' | '-' | '>'));
    let semi = matches!(
        lang,
        LangId::Rust | LangId::Java | LangId::CSharp | LangId::C | LangId::Cpp | LangId::Php
    );
    chain && (rest == ";" || rest.is_empty() && !semi)
}

/// The text before the first call of `name` on `t` and the text after its argument list.
fn around_call<'a>(t: &'a str, name: &str) -> Option<(&'a str, &'a str)> {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let at = (t.match_indices(name))
        .map(|(at, _)| at)
        .find(|&at| !t[..at].ends_with(word) && !t[at + name.len()..].starts_with(word))?;
    let after = t[at + name.len()..].trim_start();
    let (_, end) = after.strip_prefix('(').and_then(|a| split_top(a, &[',']))?;
    Some((&t[..at], after[end + 2..].trim()))
}

/// Whether the call's result meets what only the old return type takes: a literal of the old
/// kind it is compared with (`s.count() != 1` once it gives a string); in Rust and Go, which
/// convert no number implicitly, any other operand of arithmetic once the type changed; in Rust,
/// a value now wrapped in `Option` or `Result`.
fn clashes(line: &str, name: &str, old: &str, new: &str, lang: LangId) -> bool {
    let wrapped = |t: &str| t.starts_with("Option<") || t.starts_with("Result<");
    if lang == LangId::Rust && wrapped(new) && !wrapped(old) {
        return true;
    }
    let Some((_, rest)) = around_call(line.trim(), name) else {
        return false;
    };
    let operand = rest.trim_start_matches(|c| "=!<>+-*/%".contains(c));
    let op = &rest[..rest.len() - operand.len()];
    let literal = literal_kind(operand.trim_start());
    let (old, new) = (type_kind(old), type_kind(new));
    match op {
        "==" | "!=" | "===" | "!==" | "<" | ">" | "<=" | ">=" => {
            literal == old && new != old && new != '?'
        }
        "+" | "-" | "*" | "/" | "%" => {
            matches!(lang, LangId::Rust | LangId::Go) && old == 'n' && literal == '?'
        }
        _ => false,
    }
}

/// Whether `ty` is a number type (`'n'`), a string type (`'s'`) or another (`'?'`).
fn type_kind(ty: &str) -> char {
    match ty.trim_start_matches('&') {
        "int" | "long" | "short" | "byte" | "sbyte" | "uint" | "ulong" | "ushort" | "float"
        | "double" | "decimal" | "number" | "Integer" | "Long" | "Short" | "Float" | "Double"
        | "i8" | "i16" | "i32" | "i64" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64"
        | "u128" | "usize" | "f32" | "f64" | "int8" | "int16" | "int32" | "int64" | "uint8"
        | "uint16" | "uint32" | "uint64" | "float32" | "float64" => 'n',
        "string" | "String" | "str" | "CharSequence" => 's',
        _ => '?',
    }
}

/// Whether `expr` is a number literal (`'n'`), a string literal (`'s'`) or else (`'?'`).
fn literal_kind(expr: &str) -> char {
    match expr.chars().next() {
        Some(c) if c.is_ascii_digit() => 'n',
        Some('"') => 's',
        _ => '?',
    }
}

/// Whether a literal argument may bind a parameter of shape `shape`: `30` no `String`.
fn literal_fits(arg: &str, shape: &str) -> bool {
    let (a, t) = (
        literal_kind(arg.trim()),
        type_kind(shape.split('|').next().unwrap_or("")),
    );
    a == '?' || t == '?' || a == t
}

/// Whether literal `arg` binds a parameter of shape `new` whatever the old one was: Go's untyped
/// `10` any number type and `"a"` a `string`, Rust's `10` any integer type, `"a"` a `&str` and
/// `"a"` or `String::from("a")` an `impl AsRef<str>` or `impl Into<String>`.
fn literal_binds(arg: &str, new: &str, lang: LangId) -> bool {
    let arg = arg.trim();
    let digits = arg.trim_start_matches('-');
    let int = !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit() || c == '_');
    let string = arg.len() > 1 && arg.starts_with('"') && arg.ends_with('"');
    let owned = arg.starts_with("String::from(") || arg.starts_with("format!(");
    match (lang, new.split_once('|').unwrap_or((new, ""))) {
        (LangId::Go, (ty, "")) => int && type_kind(ty) == 'n' || string && ty == "string",
        (LangId::Rust, (ty, ":")) => int && type_kind(ty) == 'n' && !ty.starts_with('f'),
        (LangId::Rust, ("str", ":&")) => string,
        (LangId::Rust, ("impl AsRef str" | "impl Into String", ":<>")) => string || owned,
        _ => false,
    }
}

/// Whether a parameter of shape `new` takes every argument one of shape `old` took: the same
/// type, or a wider one (`String` to `CharSequence` or `Object`, `string` to `string | number`,
/// `int` to `long` where numbers widen implicitly, `T` to `T?`, `&str` to `impl AsRef<str>`).
/// `spread`: the new one is variadic and the old one not, compared by element (`String...`).
fn widens(old: &str, new: &str, spread: bool, lang: LangId) -> bool {
    if same_shape(old, new, lang) && !spread {
        return true;
    }
    let (ow, om) = old.split_once('|').unwrap_or((old, ""));
    let (nw, nm) = new.split_once('|').unwrap_or((new, ""));
    let mut nw = nw;
    let mut nm = nm.to_string();
    if spread {
        nw = nw.strip_prefix("params ").unwrap_or(nw);
        nm = nm.replacen("...", "", 1).replacen("[]", "", 1);
    }
    // A nullable or optional parameter still takes what the plain one took.
    let marks = nm.replace('?', "") == om;
    let numbers = ["byte", "short", "int", "long", "float", "double"];
    let rank = |w: &str| numbers.iter().position(|n| *n == w);
    let into = |w: &str| {
        let mut it = w.split(' ');
        let (imp, tr, ty) = (it.next(), it.next(), it.next());
        let strs = |t: &str| matches!(t, "str" | "String");
        imp == Some("impl")
            && matches!(tr, Some("AsRef" | "Into" | "Borrow"))
            && ty.is_some_and(|t| t == ow || strs(t) && strs(ow))
            && it.next().is_none()
    };
    match lang {
        _ if marks && nw == ow => true,
        _ if matches!(
            nw,
            "Object" | "object" | "any" | "unknown" | "Any" | "interface"
        ) && !nm.contains(['*', '&', '[']) =>
        {
            true
        }
        LangId::Java => {
            marks
                && (nw == "CharSequence" && ow == "String"
                    || rank(ow) < rank(nw) && rank(ow).is_some())
        }
        LangId::CSharp | LangId::Cpp | LangId::C => {
            marks && rank(ow).is_some() && rank(ow) < rank(nw)
        }
        // A union that keeps every old member: `string` to `string | number`.
        LangId::TypeScript | LangId::JavaScript => {
            marks && words(ow).all(|w| words(nw).any(|n| n == w))
        }
        LangId::Rust => into(nw),
        _ => false,
    }
}

/// Parameter types equal, or differing only by a `const` the new one added (C, C++: it still
/// takes every argument the old one took).
fn same_shape(old: &str, new: &str, lang: LangId) -> bool {
    if old == new {
        return true;
    }
    if !matches!(lang, LangId::C | LangId::Cpp) {
        return false;
    }
    let count = |s: &str| words(s).filter(|w| *w == "const").count();
    let strip = |s: &str| s.replace("const ", "").replace("const", "");
    strip(old) == strip(new) && count(new) >= count(old)
}

fn words(s: &str) -> impl Iterator<Item = &str> {
    s.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
        .filter(|w| !w.is_empty())
}

/// Every use of `name` on `line`: its arguments when called (`f(a, b)`, `new F<T>(a)`, Kotlin's
/// trailing lambda one more), `None` when not called or the arguments do not close there.
fn call_args(line: &str, name: &str, lang: LangId) -> Vec<Option<Vec<String>>> {
    let ci = lang.is_case_insensitive();
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let mut out = Vec::new();
    for (at, _) in line.char_indices() {
        let Some(cand) = line.get(at..at + name.len()) else {
            continue;
        };
        if !(cand == name || ci && eq_ignore_case(cand, name))
            || line[..at].ends_with(word)
            || line[at + name.len()..].starts_with(word)
        {
            continue;
        }
        let mut after = line[at + name.len()..].trim_start();
        if let Some(rest) = after.strip_prefix('<')
            && let Some(close) = rest.find('>')
            && rest[close + 1..].trim_start().starts_with('(')
        {
            after = rest[close + 1..].trim_start();
        } else if lang == LangId::Go
            && after.starts_with('[')
            && let Some((_, end)) = type_params(after)
            && after[end..].starts_with('(')
        {
            // Go's type arguments: `New[int](..)`.
            after = &after[end..];
        }
        // C++ builds by a declared variable or a template argument: `User u(..)`, `T x{..}`,
        // `make_unique<T>(..)`; `User find(const std::string& name)` declares a function.
        let cpp = matches!(lang, LangId::Cpp | LangId::C);
        let mut built = false;
        // A declaration's parameter list is no call: `User(std::string name)`, `User make()`.
        let call = |a: Vec<String>, built: bool| {
            let decl = a.iter().any(|a| declares_param(a)) || built && a.is_empty();
            (!cpp || !decl).then_some(a)
        };
        if cpp {
            let var = after.find(|c: char| !word(c)).unwrap_or(after.len());
            let rest = after[var..].trim_start();
            if let Some(r) = after.strip_prefix('>')
                && line[..at].ends_with('<')
                && r.trim_start().starts_with('(')
            {
                after = r.trim_start();
            } else if var > 0 && rest.starts_with(['(', '{']) {
                (after, built) = (rest, true);
            } else if var > 0
                && rest.starts_with([';', ','])
                && !line[..at].trim_end().ends_with(['(', ','])
            {
                // `Repo r;`: built by its default constructor.
                out.push(Some(Vec::new()));
                continue;
            }
            if let Some(inner) = after.strip_prefix('{') {
                out.push(brace_args(inner).and_then(|a| call(a, built)));
                continue;
            }
        }
        let args = after.strip_prefix('(').and_then(|inner| {
            let (parts, end) = split_top(inner, &[','])?;
            let mut args: Vec<String> = parts.into_iter().map(|p| p.trim().to_string()).collect();
            // `f()` and a trailing comma (`f(\n    1,\n)`) leave one empty part.
            if args.last().is_some_and(String::is_empty) {
                args.pop();
            }
            if matches!(lang, LangId::Kotlin | LangId::Swift)
                && inner[end + 1..].trim_start().starts_with('{')
            {
                args.push("{}".to_string());
            }
            Some(args)
        });
        out.push(args.and_then(|a| call(a, built)));
    }
    out
}

/// The arguments of a brace initializer (`{repo, 1}`, after its `{`).
fn brace_args(inner: &str) -> Option<Vec<String>> {
    let mut depth = 0usize;
    let close = inner.char_indices().find_map(|(i, c)| {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' if depth > 0 => depth -= 1,
            '}' if depth == 0 => return Some(i),
            '}' => depth -= 1,
            _ => {}
        }
        None
    })?;
    let list = format!("{})", &inner[..close]);
    let (parts, _) = split_top(&list, &[','])?;
    let args = parts.into_iter().map(|p| p.trim().to_string());
    Some(args.filter(|a| !a.is_empty()).collect())
}

/// Whether `a` reads as a C++ parameter declaration (`int age`, `const User& u`), not an
/// argument: two words with nothing an expression adds.
fn declares_param(a: &str) -> bool {
    !a.contains(['(', '.', '+', '-', '"', '\'', '=', '[', '/'])
        && !a.starts_with("new ")
        && a.split(|c: char| c.is_whitespace() || c == '&' || c == '*')
            .filter(|w| !w.is_empty())
            .count()
            >= 2
}

/// Whether `line` builds a C++ `owner` by its constructor (`User u(..)`, `Repo r{..}`,
/// `make_unique<User>(..)`, `User(..)`).
pub(super) fn constructs(line: &str, owner: &str) -> bool {
    call_args(line, owner, LangId::Cpp)
        .iter()
        .any(Option::is_some)
}

/// `text` (after an opening bracket) split at top-level `seps` up to its closing `)`, and the
/// offset of that `)`; `None` when it does not close.
fn split_top<'a>(text: &'a str, seps: &[char]) -> Option<(Vec<&'a str>, usize)> {
    let b = text.as_bytes();
    let (mut depth, mut start, mut i) = (0usize, 0usize, 0usize);
    let mut parts = Vec::new();
    while let Some(&c) = b.get(i) {
        match c {
            // A string, or a char literal (`'x'`, `'\n'`; a lone `'` is a Rust lifetime).
            b'"' | b'`' | b'\''
                if c != b'\'' || b.get(i + 1) == Some(&b'\\') || b.get(i + 2) == Some(&b'\'') =>
            {
                let mut j = i + 1;
                while let Some(&q) = b.get(j)
                    && q != c
                {
                    j += if q == b'\\' { 2 } else { 1 };
                }
                i = j;
            }
            b'(' | b'[' | b'{' => depth += 1,
            b'<' if b.get(i + 1) != Some(&b'=')
                && b.get(i + 1) != Some(&b'<')
                && i > 0
                && b[i - 1] != b' ' =>
            {
                depth += 1
            }
            b'>' if depth > 0 && i > 0 && !matches!(b[i - 1], b'-' | b'=') => depth -= 1,
            b')' if depth == 0 => {
                parts.push(text.get(start..i)?);
                return Some((parts, i));
            }
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            _ if depth == 0 && seps.contains(&char::from(c)) => {
                parts.push(text.get(start..i)?);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// `text` without comments, a trailing comma or whitespace a token boundary does not need
/// (one space stays between two words); lower case where `lang` ignores case.
fn squeeze(text: &str, lang: LangId) -> String {
    let hash = matches!(
        lang,
        LangId::Python | LangId::Ruby | LangId::Elixir | LangId::Bash
    );
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let mut out = String::new();
    let mut gap = false;
    let mut chars = text.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        let rest = &text[i..];
        let skip_to = |end: &str| rest.find(end).map_or(text.len(), |e| i + e + end.len());
        let comment_end = if rest.starts_with("//")
            || hash && c == '#' && !rest.starts_with("#[")
            || lang == LangId::VisualBasic && c == '\''
            || lang == LangId::Sql && rest.starts_with("--")
        {
            Some(skip_to("\n"))
        } else if rest.starts_with("/*") {
            Some(skip_to("*/"))
        } else if lang == LangId::Pascal && c == '{' {
            Some(skip_to("}"))
        } else if lang == LangId::Pascal && rest.starts_with("(*") {
            Some(skip_to("*)"))
        } else {
            None
        };
        if let Some(end) = comment_end {
            while chars.peek().is_some_and(|&(j, _)| j < end) {
                chars.next();
            }
            gap = true;
            continue;
        }
        if c.is_whitespace() {
            gap = true;
            continue;
        }
        if gap && out.ends_with(word) && word(c) {
            out.push(' ');
        }
        gap = false;
        // `a, b,)`: a trailing comma.
        if c == ')' && out.ends_with(',') {
            out.pop();
        }
        out.push(c);
    }
    if lang.is_case_insensitive() {
        out.to_lowercase()
    } else {
        out
    }
}

/// A squeezed declaration as the text around `name` and its parameter list (`None`: it has no
/// list, a field or a type without one).
fn split_decl<'a>(text: &'a str, name: &str) -> Option<(String, Option<&'a str>)> {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    for (at, _) in text.match_indices(name) {
        if text[..at].ends_with(word) || text[at + name.len()..].starts_with(word) {
            continue;
        }
        let mut after = &text[at + name.len()..];
        if let Some(rest) = after.strip_prefix('<') {
            let close = rest.find('>')?;
            after = &rest[close + 1..];
        } else if let Some(rest) = after.strip_prefix("(of ") {
            after = &rest[rest.find(')')? + 1..];
        } else if after.starts_with('[') {
            // Go's type parameters: `Map[T, U any](..)`.
            after = &after[type_params(after)?.1..];
        }
        let Some(inner) = after.strip_prefix('(') else {
            return Some((text.replacen(name, "\0", 1), None));
        };
        let (_, end) = split_top(inner, &[','])?;
        let params = &inner[..end];
        let rest = format!("{}\0{}", &text[..at], &inner[end + 1..]);
        return Some((rest, Some(params)));
    }
    None
}

/// The names of the type parameters `[T, U any]` that `text` opens with, and the length through
/// its `]`.
fn type_params(text: &str) -> Option<(Vec<String>, usize)> {
    let mut depth = 0usize;
    for (i, c) in text.char_indices() {
        match c {
            '[' => depth += 1,
            ']' if depth == 1 => {
                let names = (text[1..i].split(','))
                    .filter_map(|p| words(p).next().map(str::to_string))
                    .collect();
                return Some((names, i + 1));
            }
            ']' => depth = depth.checked_sub(1)?,
            _ => {}
        }
    }
    None
}

/// How the text around the name changed, when only in ways a call can judge: the visibility it
/// narrowed to, and its old and new return type when that changed. Wider visibility, Java
/// annotations, deprecation and a C++ method's `const` are harmless. `None`: anything else.
fn rest_change(old: &str, new: &str, lang: LangId) -> Option<(Option<u8>, Option<Retyped>)> {
    let (old, new) = (unmarked(old, lang, false)?, unmarked(new, lang, true)?);
    let (old, new) = (squeeze(&old, lang), squeeze(&new, lang));
    let (old_rank, old) = visibility(&old, lang);
    let (new_rank, new) = visibility(&new, lang);
    let narrowed = (new_rank < old_rank).then_some(new_rank);
    // `int total() const`: a const method still serves every caller; one that lost its
    // `const` fails only a call on a const object, which only types tell (listed, unmarked).
    let constant = |new: &str, old: &str| {
        matches!(lang, LangId::Cpp | LangId::C)
            && new.split_once('\0').is_some_and(|(pre, post)| {
                post.strip_prefix("const").is_some_and(|p| {
                    !p.starts_with(char::is_alphanumeric) && format!("{pre}\0{p}") == old
                })
            })
    };
    if old == new || constant(&new, &old) || constant(&old, &new) {
        return Some((narrowed, None));
    }
    // The return type alone: after the parameters (`-> T`, `: T`), else the last word before
    // the name (`static int`).
    let (o_pre, o_post) = old.split_once('\0')?;
    let (n_pre, n_post) = new.split_once('\0')?;
    // A Go method's pointer or value receiver: a call on a variable takes either (on a value
    // that is not addressable, or through an interface, only types tell: listed, unmarked).
    let receiver = |pre: &str| match lang == LangId::Go && pre.starts_with("func(") {
        true => pre.replace(['*', ' '], ""),
        false => pre.to_string(),
    };
    if o_post == n_post && receiver(o_pre) == receiver(n_pre) {
        return Some((narrowed, None));
    }
    let after = matches!(
        lang,
        LangId::Rust
            | LangId::TypeScript
            | LangId::Python
            | LangId::Go
            | LangId::Kotlin
            | LangId::Swift
            | LangId::Scala
            | LangId::Php
            | LangId::Pascal
            | LangId::VisualBasic
    );
    let drop_last = |pre: &str| {
        let pre = pre.trim_end();
        pre.rfind(' ').map_or("", |i| &pre[..i]).to_string()
    };
    let returns = match after {
        true => o_pre == n_pre,
        false => {
            matches!(
                lang,
                LangId::Java | LangId::CSharp | LangId::C | LangId::Cpp
            ) && o_post == n_post
                && drop_last(o_pre) == drop_last(n_pre)
        }
    };
    let types = match after {
        true => {
            let ret = |post: &str| {
                let post = post.trim();
                let post =
                    (post.strip_prefix("->").or_else(|| post.strip_prefix(':'))).unwrap_or(post);
                post.trim().to_string()
            };
            (ret(o_post), ret(n_post))
        }
        false => {
            let last = |pre: &str| pre.trim_end().rsplit(' ').next().unwrap_or("").to_string();
            (last(o_pre), last(n_pre))
        }
    };
    returns.then_some((narrowed, Some(types)))
}

/// A return type that gives no value to use (`void`, Rust's `()`, a Go function or Rust one
/// without one).
fn no_value(ty: &str, lang: LangId) -> bool {
    matches!(ty, "void" | "()" | "Unit" | "Void")
        || ty.is_empty() && matches!(lang, LangId::Rust | LangId::Go)
}

/// How many values a Go function returns (`(int, error)`: 2); 1 elsewhere.
fn results(ty: &str, lang: LangId) -> usize {
    match (lang, ty.strip_prefix('(')) {
        (LangId::Go, Some(inner)) => split_top(inner, &[',']).map_or(1, |(parts, _)| parts.len()),
        _ => 1,
    }
}

/// Whether the use of `name` on `line` writes the type `ty` before it: a variable declared with
/// the old return type (`int n = s.count()`, `let n: usize = ..`, `var n int = ..`).
fn states_type(line: &str, name: &str, ty: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let at = (line.match_indices(name))
        .map(|(at, _)| at)
        .find(|&at| !line[..at].ends_with(word) && !line[at + name.len()..].starts_with(word));
    let before = at.map_or("", |at| &line[..at]);
    !ty.is_empty()
        && before
            .match_indices(ty)
            .any(|(i, _)| !before[..i].ends_with(word) && !before[i + ty.len()..].starts_with(word))
}

/// `text` without the marks no caller compiles against: Java's annotations (calls bind to the
/// name and parameters alone) and deprecation elsewhere. `None` when one does not close, or
/// when a `new` `[Obsolete(.., true)]` makes its calls errors.
fn unmarked(text: &str, lang: LangId, new: bool) -> Option<String> {
    let mut out = text.to_string();
    let marks: &[&str] = match lang {
        LangId::Java => &["@"],
        _ => &[
            "@Deprecated",
            "@deprecated",
            "[Obsolete",
            "<obsolete",
            "#[deprecated",
        ],
    };
    for mark in marks {
        let mut from = 0;
        while let Some(at) = out[from..].find(mark).map(|i| from + i) {
            let mut end = at + mark.len();
            // A Java annotation's name, but not `@interface`.
            end += out[end..]
                .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
                .unwrap_or(out.len() - end);
            if out[at..end].starts_with("@interface") {
                from = end;
                continue;
            }
            if let Some(inner) = out[end..].strip_prefix('(') {
                let (_, close) = split_top(inner, &[])?;
                if new && mark.contains("bsolete") && inner[..close].contains("true") {
                    return None;
                }
                end += close + 2;
            }
            if mark.starts_with(['[', '<']) || mark.starts_with("#[") {
                let close = if mark.starts_with('<') { '>' } else { ']' };
                if !out[end..].starts_with(close) {
                    return None;
                }
                end += 1;
            }
            out.replace_range(at..end, " ");
            from = at;
        }
    }
    Some(out)
}

/// How widely a declaration is visible (0 private .. 3 public) and its text without the words
/// saying so.
fn visibility(text: &str, lang: LangId) -> (u8, String) {
    let mut rank: Option<u8> = None;
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while !rest.is_empty() {
        let start = rest
            .find(|c: char| c.is_alphanumeric() || c == '_')
            .unwrap_or(rest.len());
        out.push_str(&rest[..start]);
        rest = &rest[start..];
        let end = rest
            .find(|c: char| !(c.is_alphanumeric() || c == '_'))
            .unwrap_or(rest.len());
        let w = &rest[..end];
        let lead_ok = !out.ends_with(['.', '$']);
        let r = match w.to_ascii_lowercase().as_str() {
            "private" if lead_ok => Some(0),
            "internal" | "friend" if lead_ok => Some(1),
            "protected" if lead_ok => Some(2),
            "public" if lead_ok => Some(3),
            "pub" if lead_ok && lang == LangId::Rust => {
                // `pub(crate)`, `pub(super)`: inside the crate.
                match rest[end..].strip_prefix('(').and_then(|r| r.find(')')) {
                    Some(close) => {
                        rest = &rest[end + 1 + close + 1..];
                        rank = Some(rank.map_or(1, |k| k.max(1)));
                        continue;
                    }
                    None => Some(3),
                }
            }
            _ => None,
        };
        match r {
            Some(r) => {
                // `private protected` is narrower than either word.
                rank = Some(match rank {
                    Some(0) => 0,
                    Some(k) if r != 0 => k.max(r),
                    _ => r,
                });
                rest = rest[end..].strip_prefix(' ').unwrap_or(&rest[end..]);
            }
            None => {
                out.push_str(w);
                rest = &rest[end..];
            }
        }
    }
    let default = match lang {
        LangId::Java | LangId::Swift => 1,
        LangId::CSharp | LangId::Rust => 0,
        _ => 3,
    };
    (rank.unwrap_or(default), out)
}

/// A squeezed parameter list read per language; `None` when a parameter cannot be read.
fn parse_param_list(list: &str, lang: LangId) -> Option<Vec<Param>> {
    let seps: &[char] = if lang == LangId::Pascal {
        &[',', ';']
    } else {
        &[',']
    };
    let closed = format!("{list})");
    let (parts, _) = split_top(&closed, seps)?;
    let parts: Vec<String> = parts
        .iter()
        .map(|p| p.trim().to_string())
        .filter(|p| !p.is_empty() && p != "void")
        .collect();
    let mut params: Vec<Param> = Vec::new();
    let mut keyword = false;
    for (i, p) in parts.iter().enumerate() {
        let receiver = match lang {
            LangId::Python => i == 0 && matches!(p.split([':', '=']).next(), Some("self" | "cls")),
            LangId::Rust => {
                i == 0
                    && p.trim_start_matches(['&', ' '])
                        .trim_start_matches("mut ")
                        .trim_start_matches('\'')
                        .split(':')
                        .next()
                        .is_some_and(|w| w.ends_with("self"))
            }
            _ => false,
        };
        // Python's `/` ends the positional-only ones and says nothing to a caller; `*` starts
        // the keyword-only ones.
        if receiver || lang == LangId::Python && (p == "/" || p == "*") {
            keyword |= p == "*";
            continue;
        }
        let mut param = parse_param(p, lang)?;
        param.keyword = keyword || lang == LangId::Python && p.starts_with("**");
        keyword |= lang == LangId::Python && p.starts_with('*');
        params.push(param);
    }
    // `a, b int` (Go), `a, b: Integer` (Pascal): a bare name has the type after it.
    // A shape is `type|marks`: a bare one starts with `|`; Go reads a lone word as a type.
    let typed = |p: &Param| p.name.is_some() && !p.shape.starts_with('|');
    if matches!(lang, LangId::Go | LangId::Pascal) && params.iter().any(typed) {
        let mut next = String::new();
        for p in params.iter_mut().rev() {
            if p.name.is_none() {
                p.name = p.shape.split('|').next().map(str::to_string);
                p.shape.clear();
            }
            if p.shape.is_empty() || p.shape.starts_with('|') {
                p.shape.clone_from(&next);
            } else {
                next.clone_from(&p.shape);
            }
        }
    }
    Some(params)
}

fn parse_param(p: &str, lang: LangId) -> Option<Param> {
    let ci = lang.is_case_insensitive();
    // Its default value: whatever follows a lone top-level `=`.
    let mut decl = p;
    let mut optional = false;
    let b = p.as_bytes();
    let mut depth = 0i32;
    for (i, &c) in b.iter().enumerate() {
        match c {
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b'>' if i > 0 && !matches!(b[i - 1], b'-' | b'=') => depth -= 1,
            b'=' if depth == 0
                && !matches!(b.get(i + 1), Some(b'=' | b'>'))
                && !(i > 0 && matches!(b[i - 1], b'=' | b'!' | b'<' | b'>' | b':')) =>
            {
                decl = &p[..i];
                optional = true;
                break;
            }
            _ => {}
        }
    }
    let mut toks: Vec<&str> = words(decl).collect();
    let first = toks.first().copied().unwrap_or("");
    let variadic = decl.contains("...")
        || decl.starts_with('*')
        || matches!(first, "params" | "vararg" | "paramarray");
    optional |=
        first == "optional" || decl.contains("?:") || lang == LangId::Ruby && decl.starts_with('&');
    // Modifiers no caller sees: Java's `final`, Rust's `mut` binding, TypeScript's `readonly`,
    // Pascal's `const`, Visual Basic's `Optional` (a flag above).
    let local = |w: &str| match lang {
        LangId::Java | LangId::Kotlin | LangId::Dart => w == "final",
        LangId::Rust => w == "mut",
        LangId::TypeScript => w == "readonly",
        LangId::Pascal => w == "const",
        LangId::VisualBasic => w == "optional" || w == "byval",
        _ => false,
    };
    let name: Option<String>;
    let typed = decl.contains(':') && !matches!(lang, LangId::Cpp | LangId::C | LangId::Php);
    if lang == LangId::VisualBasic {
        let as_at = toks.iter().position(|w| *w == "as");
        let at = as_at.unwrap_or(toks.len()).checked_sub(1)?;
        name = Some(toks.remove(at).to_string());
    } else if lang == LangId::Php {
        let at = toks.iter().position(|w| w.starts_with('$'))?;
        name = Some(toks.remove(at).to_string());
    } else if typed {
        // `name: Type`, `vararg xs: Int`, `a?: T`: the last word before the first `:`.
        let head = decl.split(':').next().unwrap_or("");
        let n = words(head).last()?;
        let at = toks.iter().position(|w| *w == n)?;
        name = Some(toks.remove(at).to_string());
        if words(head).count() > 1 && lang == LangId::Swift {
            // `label name: T`: callers name the label.
            return None;
        }
    } else if lang == LangId::Go {
        name = (toks.len() > 1).then(|| toks.remove(0).to_string());
    } else if matches!(
        lang,
        LangId::Python
            | LangId::JavaScript
            | LangId::Ruby
            | LangId::TypeScript
            | LangId::Lua
            | LangId::Elixir
    ) {
        if toks.len() != 1 {
            return None;
        }
        name = Some(toks.remove(0).to_string());
    } else {
        // `final int a`, `const T& b`, `ref int c`, `int d[]`: the last word.
        name = toks.pop().map(str::to_string);
    }
    toks.retain(|w| !local(w));
    let mut shape = toks.join(" ");
    // Pointers, references, arrays, nullability and the like are part of the type.
    let marks: String = decl
        .chars()
        .filter(|c| matches!(c, '*' | '&' | '[' | ']' | '?' | '<' | '>' | '.' | ':'))
        .collect();
    shape.push('|');
    shape.push_str(&marks);
    let name = name.map(|n| if ci { n.to_lowercase() } else { n });
    Some(Param {
        name,
        shape,
        optional,
        variadic,
        keyword: false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn arities(text: &str, name: &str) -> Vec<(usize, Option<usize>)> {
        declared_arities(text, name, false)
            .unwrap_or_default()
            .iter()
            .map(|a| (a.required, a.max))
            .collect()
    }

    #[test]
    fn reads_declarations_not_calls() {
        let text = "\tprivate <T> @Nullable NamedBeanHolder<T> resolveNamedBean(\n\t\t\tResolvableType t, @Nullable Object @Nullable [] args, boolean b) {\n\0x = resolveNamedBean(a);\n\0 * resolveNamedBean(Class) docs\n";
        assert_eq!(arities(text, "resolveNamedBean"), vec![(3, Some(3))]);
        assert_eq!(arities("void f(String... xs)", "f"), vec![(0, None)]);
        assert_eq!(
            arities("public void F<T>(int a, int b = 2)", "F"),
            vec![(1, Some(2))]
        );
        assert_eq!(
            arities("fun f(a: Int, block: () -> Unit)", "f"),
            vec![(1, Some(2))]
        );
        assert_eq!(
            arities("int Cart::total(void) const {", "total"),
            vec![(0, Some(0))]
        );
        // An unclosed list (cut by `\0`) or an extension receiver cannot be judged.
        assert!(declared_arities("void f(int a,\n\0int b)", "f", false).is_none());
        assert!(declared_arities("static int F(this string s, int n)", "F", false).is_none());
    }

    #[test]
    fn reads_vb_declarations_in_any_case() {
        let vb = |text: &str, name: &str| -> Vec<(usize, Option<usize>)> {
            declared_arities(text, name, true)
                .unwrap_or_default()
                .iter()
                .map(|a| (a.required, a.max))
                .collect()
        };
        let text = "Public Overloads Function SCALE(ByVal a As Integer, Optional ByVal f As String = \"\") As Integer\n\0Dim y = c.Scale(1)\nPublic Sub Log(Of T)(ParamArray xs() As T)\n";
        assert_eq!(vb(text, "Scale"), vec![(1, Some(2))]);
        assert_eq!(vb(text, "log"), vec![(0, None)]);
    }

    #[test]
    fn a_go_receiver_made_a_pointer_breaks_no_call() {
        let old = "func (o Order) WithStatus(s Status) Order {";
        let new = "func (o *Order) WithStatus(s Status) Order {";
        let call = "return o.WithStatus(model.StatusPaid)";
        assert!(match compare_decls(old, new, "WithStatus", LangId::Go) {
            DeclChange::Calls(k) => !k.breaks(call, None, false, &|_, _| false),
            DeclChange::Same => true,
            DeclChange::Breaks => false,
        });
    }
}
