//! Kotlin: which type an unqualified call in a lambda is made on, and which of several
//! same-named nested types (`LoginContract.Event`, `MailContract.Event`) a name means.

use super::*;
use crate::lang::kotlin::PLAIN_LAMBDA;
use crate::text::word_hits;

/// Whether a type has a member: declared by it or a supertype, or by none of them while some
/// supertype is not the repository's (`Open`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Member {
    Yes,
    No,
    Open,
}

/// The receiver a function gives its lambda parameter.
enum LambdaOn {
    /// `(T) -> Unit`: none, `this` stays what it is outside.
    Nothing,
    Type(String),
    Unknown,
}

impl QuerySession {
    /// The type an unqualified call is made on inside a lambda: that of the lambda's receiver
    /// `inner` when it has the member, else of the scope around it. Undecided (the row is
    /// `probable`) where the scope around has the member and the receiver may have it too.
    pub(super) fn kotlin_implicit_type(
        &mut self,
        path: &Path,
        facts: &FileFacts,
        call: &CallSite,
        (inner, outer): (&ReceiverExpr, &ReceiverExpr),
        depth: u8,
    ) -> Option<(String, String)> {
        // The source's own nesting bounds this, not `depth`: a long chain of lambdas stays typed.
        let around = self.resolve_receiver_type(path, facts, call, outer, depth);
        let on = match inner {
            ReceiverExpr::Lookup {
                method,
                arg_count,
                class,
                ..
            } => match self.kotlin_lambda_on(method, *arg_count, class) {
                LambdaOn::Nothing => return around,
                LambdaOn::Type(t) => Some((t, "lambda receiver".to_string())),
                LambdaOn::Unknown => None,
            },
            _ => self.resolve_receiver_type(path, facts, call, inner, depth + 1),
        };
        let name = call.callee_name.as_str();
        let has = |ty: &Option<(String, String)>| {
            (ty.as_ref()).map_or(Member::Open, |(t, _)| self.kotlin_has_member(t, name))
        };
        let (own, outside) = (has(&on), has(&around));
        match (own, outside) {
            (Member::Yes, _) => on,
            (Member::No, _) => around,
            (Member::Open, Member::Yes) => around.map(|(t, how)| {
                let bare = normalize_type_name(&t);
                (format!("{UNDECIDED}.{bare}"), how)
            }),
            // Neither is known to have it: a library's receiver, unless a function outside any
            // class has the name.
            (Member::Open, _) => {
                let free = self
                    .named_members(name)
                    .any(|(f, s)| f.lang == LangId::Kotlin && s.owner_type.is_none());
                if free { around } else { on }
            }
        }
    }

    fn kotlin_has_member(&self, ty: &str, name: &str) -> Member {
        let mut todo = vec![normalize_type_name(ty)];
        let mut seen: HashSet<String> = HashSet::new();
        let mut open = false;
        while let Some(t) = todo.pop() {
            if !seen.insert(t.clone()) {
                continue;
            }
            if (self.named_members(name)).any(|(_, s)| s.owner_type.as_deref() == Some(&t)) {
                return Member::Yes;
            }
            let defs = self.named_type_defs(&t);
            open |= !(defs.iter()).any(|(_, d)| d.name == t && d.kind != TypeKind::TypeAlias);
            todo.extend((defs.iter()).flat_map(|(_, d)| &d.supertypes).cloned());
        }
        if open { Member::Open } else { Member::No }
    }

    /// The receiver of the lambda that the loaded functions named `function` take as the parameter
    /// `name`, else as the `nth` one (from 1), else as the last.
    fn kotlin_lambda_on(&self, function: &str, nth: usize, name: &str) -> LambdaOn {
        let mut found: Vec<Option<String>> = (self.named_members(function))
            .filter(|(f, s)| f.lang == LangId::Kotlin && s.kind != SymbolKind::Variable)
            .filter_map(|(_, s)| {
                let param = match (name, nth) {
                    ("", 0) => s.params.last(),
                    ("", n) => s.params.get(n - 1),
                    _ => s.params.iter().find(|p| p.name == name),
                };
                let ty = param?.type_ref.as_ref()?;
                let on = lambda_receiver(&ty.raw)?;
                // `T.() -> Unit` of a generic function: the call decides.
                Some(match is_type_param(on) {
                    true => Some(UNDECIDED.to_string()),
                    false => Some(on.to_string()).filter(|t| !t.is_empty()),
                })
            })
            .collect();
        found.sort();
        found.dedup();
        match found.as_slice() {
            [] if PLAIN_LAMBDA.contains(&function) => LambdaOn::Nothing,
            [None] => LambdaOn::Nothing,
            [Some(t)] if t != UNDECIDED => LambdaOn::Type(t.clone()),
            _ => LambdaOn::Unknown,
        }
    }

    /// The types that read the fields of a bare name without a receiver by inheriting them, added
    /// to `known`; a query with an owner has them.
    pub(super) fn kotlin_heirs(
        &self,
        owner_type: Option<&str>,
        fields: &[MatchedDef],
        mut known: HashSet<String>,
    ) -> HashSet<String> {
        let mut family: HashSet<&str> = (fields.iter())
            .filter(|d| {
                self.files
                    .get(&d.path)
                    .is_some_and(|f| f.lang == LangId::Kotlin)
            })
            .filter_map(|d| d.def.owner_type.as_deref())
            .collect();
        if owner_type.is_some() || family.is_empty() {
            return known;
        }
        let kotlin = self.files.values().filter(|f| f.lang == LangId::Kotlin);
        let types: Vec<&TypeDef> = kotlin.flat_map(|f| &f.types).collect();
        loop {
            let more: Vec<&str> = (types.iter())
                .filter(|t| !family.contains(t.name.as_str()))
                .filter(|t| t.supertypes.iter().any(|s| family.contains(s.as_str())))
                .map(|t| t.name.as_str())
                .collect();
            if more.is_empty() {
                return known;
            }
            known.extend(more.iter().map(|t| t.to_string()));
            family.extend(more);
        }
    }

    /// Of the usages of a type `ident`, drops those that mean another outer type's than
    /// `raw_query` names (`LoginContract.Event`); one that nothing decides stays as `probable`.
    pub(super) fn keep_kotlin_nested(
        &self,
        raw_query: &str,
        ident: &str,
        usages: &mut Vec<MatchedCall>,
    ) {
        let Some(outer) = self.kotlin_outer(raw_query, ident) else {
            return;
        };
        let mut starts: HashMap<PathBuf, Vec<usize>> = HashMap::new();
        usages.retain_mut(|u| {
            let (Some(facts), Some(src)) = (self.files.get(&u.path), self.sources.get(&u.path))
            else {
                return true;
            };
            // Java names a type nested in a Kotlin one by the same rules.
            if !matches!(facts.lang, LangId::Kotlin | LangId::Java) {
                return true;
            }
            let starts = starts.entry(u.path.clone()).or_insert_with(|| {
                let after = src.match_indices('\n').map(|(i, _)| i + 1);
                std::iter::once(0).chain(after).collect()
            });
            let Some(&start) = starts.get(u.line.saturating_sub(1)) else {
                return true;
            };
            let meant = Nested {
                facts,
                src,
                outer,
                ident,
            }
            .named_at(start, u.reason == "param");
            if meant.is_none() {
                u.confidence = Confidence::Probable;
            }
            meant != Some(false)
        });
    }

    /// `LoginContract` of the query `LoginContract.Event` when a Kotlin type is declared so.
    pub(super) fn kotlin_outer<'q>(&self, raw_query: &'q str, ident: &str) -> Option<&'q str> {
        (raw_query.split_whitespace().last())
            .and_then(|q| q.strip_suffix(ident)?.strip_suffix('.'))
            .and_then(|q| q.rsplit('.').next())
            .filter(|o| starts_uppercase(o) && self.kotlin_nested(Some(o), ident))
    }

    /// Whether a Kotlin type `name` is declared inside a type `outer`.
    pub(super) fn kotlin_nested(&self, outer: Option<&str>, name: &str) -> bool {
        self.named_type_defs(name).into_iter().any(|(f, t)| {
            f.lang == LangId::Kotlin && outer_of(f, &t.span).is_some_and(|o| outer == Some(&o.name))
        })
    }
}

/// A name read outside any class (`convert({ localization.text() })`): the receiver of a lambda
/// or an extension function may hold it. Not a named argument, nor an import.
pub(super) fn open_name(facts: &FileFacts, site: &CallSite, src: Option<&String>) -> bool {
    if facts.lang != LangId::Kotlin || site.enclosing_type.is_some() {
        return false;
    }
    let Some((before, rest)) = src.and_then(|s| s.split_at_checked(site.byte_offset)) else {
        return false;
    };
    let line = before.rsplit('\n').next().unwrap_or("");
    let after = (rest.get(site.callee_name.len()..).unwrap_or("")).trim_start();
    site.enclosing_symbol.is_some()
        && !line.trim_start().starts_with("import ")
        && (!after.starts_with('=') || after.starts_with("=="))
}

/// `Conf` of `suspend Conf.() -> Unit`, empty for `(Conf) -> Unit`; `None` for a type that is no
/// function type.
fn lambda_receiver(raw: &str) -> Option<&str> {
    let mut raw = raw.trim().trim_end_matches('?');
    // `(Conf.() -> Unit)?`
    if let Some(inner) = raw.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        raw = inner;
    }
    let head = raw.split("->").next().filter(|h| h.len() < raw.len())?;
    let on = match head.rfind(".(") {
        Some(at) => head.get(..at)?,
        None => return Some(""),
    };
    let on = on.rsplit(char::is_whitespace).next()?;
    Some(on.split(['<', '?']).next().unwrap_or(on))
}

/// The type directly around `span`.
fn outer_of<'a>(facts: &'a FileFacts, span: &Span) -> Option<&'a TypeDef> {
    (facts.types.iter())
        .filter(|t| t.span.start_byte <= span.start_byte && span.end_byte <= t.span.end_byte)
        .filter(|t| (t.span.start_byte, t.span.end_byte) != (span.start_byte, span.end_byte))
        .max_by_key(|t| t.span.start_byte)
}

/// The type `ident` nested in `outer`, looked for in one file.
struct Nested<'a> {
    facts: &'a FileFacts,
    src: &'a str,
    outer: &'a str,
    ident: &'a str,
}

impl Nested<'_> {
    /// Whether the usage on the line from byte `start` means the type: by its qualifier, the
    /// types around it, then the imports. `None` where that does not decide.
    fn named_at(&self, start: usize, param: bool) -> Option<bool> {
        let rest = self.src.get(start..)?;
        // `import a.LoginContract.Event as Login`
        let aliases = (self.facts.imports.iter())
            .filter(|i| i.original_name == self.ident)
            .map(|i| i.local_name.as_str());
        let names: Vec<&str> = aliases.chain([self.ident]).collect();
        let first = |text| {
            let hits = |n: &&str| word_hits(text, n, false, false).next();
            names.iter().filter_map(hits).min()
        };
        let line = rest.lines().next()?;
        if first(line).is_none() {
            // A constant of `enum State` itself; else the row starts a call that names it further on.
            let own = (self.facts.types.iter())
                .filter(|t| t.name == self.ident)
                .filter(|t| t.span.start_byte <= start && start < t.span.end_byte)
                .max_by_key(|t| t.span.start_byte);
            if let Some(own) = own {
                return Some(outer_of(self.facts, &own.span).is_some_and(|o| o.name == self.outer));
            }
        }
        let from = first(rest)?;
        // One row stands for every parameter of a signature; any other is its line's.
        let end = match param {
            true => signature_len(&rest[from..]),
            false => rest[from..].find('\n').unwrap_or(rest.len() - from),
        };
        let text = &rest[..from + end];
        let mut meant: Vec<Option<bool>> = Vec::new();
        for name in &names {
            let hits = word_hits(text, name, false, false);
            meant.extend(hits.map(|at| self.means(name, start + at)));
        }
        if meant.contains(&Some(true)) {
            return Some(true);
        }
        (!meant.is_empty() && !meant.contains(&None)).then_some(false)
    }

    fn means(&self, name: &str, at: usize) -> Option<bool> {
        let import = (self.facts.imports.iter()).find(|i| i.local_name == name);
        // The qualifier may stand on the line above.
        let Some(head) = self.src[..at].trim_end().strip_suffix('.') else {
            return self.in_scope(at, import);
        };
        let head = head.trim_end();
        let from = head.rfind(|c| !is_ident(c)).map_or(0, |i| i + 1);
        let written = &head[from..];
        let alias = (self.facts.imports.iter()).find(|i| i.local_name == written);
        let written = alias.map_or(written, |i| i.original_name.as_str());
        // Kotlin takes neither a type alias nor a subclass of `outer` for one here.
        Some(written == self.outer)
    }

    /// Without a qualifier at byte `at`; `import` is the file's import of the name.
    fn in_scope(&self, at: usize, import: Option<&Import>) -> Option<bool> {
        let types = &self.facts.types;
        let mut around: Vec<&TypeDef> = (types.iter())
            .filter(|t| t.span.start_byte <= at && at < t.span.end_byte)
            .collect();
        around.sort_by_key(|t| std::cmp::Reverse(t.span.start_byte));
        let declared: Vec<Option<&TypeDef>> = (types.iter())
            .filter(|t| t.name == self.ident)
            .map(|t| outer_of(self.facts, &t.span))
            .collect();
        for t in &around {
            let inside = |o: &&TypeDef| o.span.start_byte == t.span.start_byte && o.name == t.name;
            if (declared.iter().flatten()).any(inside) {
                return Some(t.name == self.outer);
            }
        }
        // A superclass hands its nested types down.
        if (around.iter()).any(|t| t.supertypes.iter().any(|s| s == self.outer)) {
            return None;
        }
        if let Some(i) = import {
            return Some(i.module_path.rsplit('.').nth(1) == Some(self.outer));
        }
        if declared.iter().any(Option::is_none) {
            return Some(false);
        }
        let opened = |w: &str| w.rsplit('.').next() == Some(self.outer);
        if wildcard_imports(self.src).into_iter().any(opened) {
            return Some(true);
        }
        // A superclass outside this file may declare or inherit the name.
        let inherits = around.iter().any(|t| !t.supertypes.is_empty());
        if inherits { None } else { Some(false) }
    }
}

/// How far the signature goes whose parameter list `text` starts in: to its body or the end of
/// the line that closes it.
fn signature_len(text: &str) -> usize {
    let mut depth = 0i32;
    for (i, c) in text.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            '{' if depth <= 0 => return i,
            '\n' if depth <= 0
                && !text[..i].trim_end().ends_with(',')
                && !text[i..].trim_start().starts_with([')', '.']) =>
            {
                return i;
            }
            _ => {}
        }
    }
    text.len()
}
