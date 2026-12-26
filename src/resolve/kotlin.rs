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
    /// Of a function of that name, not surely the one called.
    Guess(String),
    Unknown,
}

impl QuerySession {
    /// The type an unqualified call is made on inside a lambda: that of the lambda's receiver
    /// `inner` when it has the member, else of the scope around it. Undecided (the row is
    /// `probable`) where the scope around has the member and the receiver may have it too.
    pub(super) fn kotlin_implicit_type(
        &mut self,
        facts: &FileFacts,
        call: &CallSite,
        (inner, outer): (&ReceiverExpr, &ReceiverExpr),
        depth: u8,
    ) -> Option<(String, String)> {
        let path = facts.path.as_path();
        // The source's own nesting bounds this, not `depth`: a long chain of lambdas stays typed.
        let around = self.resolve_receiver_type(facts, call, outer, depth);
        let on = match inner {
            ReceiverExpr::Lookup {
                method,
                arg_count,
                class,
                receiver,
            } => {
                // The function is itself called on something: its receiver, else the scope around.
                let callee = CallSite {
                    callee_name: method.clone(),
                    ..call.clone()
                };
                let on = receiver.as_deref().unwrap_or(outer);
                let of = self.resolve_receiver_type(facts, &callee, on, depth + 1);
                if let Some((t, _)) = &of {
                    self.load_files_parallel(&self.files_named(t));
                }
                let free = receiver.is_none();
                let of = of.as_ref().map(|(t, _)| t.as_str());
                match self.kotlin_lambda_on(method, *arg_count, class, of, free) {
                    LambdaOn::Nothing => return around,
                    LambdaOn::Type(t) => {
                        self.load_files_parallel(&self.files_named(&t));
                        Some((t, "lambda receiver".to_string()))
                    }
                    LambdaOn::Guess(t) => {
                        Some((format!("{UNDECIDED}.{t}"), "lambda receiver".to_string()))
                    }
                    LambdaOn::Unknown => None,
                }
            }
            _ => self.resolve_receiver_type(facts, call, inner, depth + 1),
        };
        let name = call.callee_name.as_str();
        let called = (self.sources.get(path))
            .and_then(|s| s.get(call.byte_offset..)?.strip_prefix(name))
            .is_some_and(|rest| rest.trim_start_matches(' ').starts_with(['(', '{']));
        let has = |ty: &Option<(String, String)>| {
            (ty.as_ref()).map_or(Member::Open, |(t, _)| {
                self.kotlin_has_member(t, name, called)
            })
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

    /// `called`: the name is written as `name(..)`, which a property answers only with a function.
    fn kotlin_has_member(&self, ty: &str, name: &str, called: bool) -> Member {
        let (family, mut open) = self.kotlin_family(ty);
        let own = |s: &SymbolDef| s.owner_type.as_ref().is_some_and(|o| family.contains(o));
        for (_, s) in self.named_members(name).filter(|(_, s)| own(s)) {
            let ty = s.return_type.as_ref().map_or("", |t| t.raw.as_str());
            if s.kind != SymbolKind::Variable || !called || ty.contains("->") {
                return Member::Yes;
            }
            // Of any other type, `invoke` may be declared.
            let plain = normalize_type_name(ty);
            open |= plain != "String" && canonical_primitive_name(&plain).is_none();
        }
        if open { Member::Open } else { Member::No }
    }

    /// `ty` and its supertypes, and whether one of them is not the repository's.
    fn kotlin_family(&self, ty: &str) -> (HashSet<String>, bool) {
        let mut todo = vec![normalize_type_name(ty)];
        let mut seen: HashSet<String> = HashSet::new();
        let mut open = false;
        while let Some(t) = todo.pop() {
            if !seen.insert(t.clone()) {
                continue;
            }
            let defs = self.named_type_defs(&t);
            open |= !(defs.iter()).any(|(_, d)| d.name == t && d.kind != TypeKind::TypeAlias);
            todo.extend((defs.iter()).flat_map(|(_, d)| &d.supertypes).cloned());
        }
        (seen, open)
    }

    /// The receiver of the lambda that the loaded functions named `function` take as the parameter
    /// `name`, else as the `nth` one (from 1), else as the last. Of the functions, those a call on
    /// the type `of` may mean, and the ones of no type where `free`.
    fn kotlin_lambda_on(
        &self,
        function: &str,
        nth: usize,
        name: &str,
        of: Option<&str>,
        free: bool,
    ) -> LambdaOn {
        let decided = of.is_some_and(|t| pin_of(t) != Some(UNDECIDED));
        let family = of.map(|t| self.kotlin_family(t));
        // Whether the call may mean a function of the type `owner`: surely, perhaps or not.
        let on_owner = |owner: &str| match &family {
            _ if is_type_param(owner) => Some(true),
            Some((types, _)) if types.contains(owner) => Some(decided),
            // A type outside the repository may extend another such one only.
            Some((_, open)) if decided && !(*open && self.named_type_defs(owner).is_empty()) => {
                None
            }
            _ => Some(false),
        };
        let mut found: Vec<Option<String>> = Vec::new();
        let mut sure = true;
        for (f, s) in self.named_members(function) {
            if f.lang != LangId::Kotlin || s.kind == SymbolKind::Variable {
                continue;
            }
            let param = match (name, nth) {
                ("", 0) => s.params.last(),
                ("", n) => s.params.get(n - 1),
                _ => s.params.iter().find(|p| p.name == name),
            };
            let ty = param.and_then(|p| p.type_ref.as_ref());
            let Some(on) = ty.and_then(|t| lambda_receiver(&t.raw)) else {
                continue;
            };
            let meant = match (extended(s), s.owner_type.as_deref()) {
                (Some(on), _) if !free => on_owner(on),
                // An extension called alone is on any of the receivers around.
                (_, None) => free.then_some(true),
                (_, Some(owner)) => on_owner(owner),
            };
            let Some(meant) = meant else {
                continue;
            };
            sure &= meant;
            // `T.() -> Unit` of a generic function: the call decides.
            found.push(match is_type_param(on) {
                true => Some(UNDECIDED.to_string()),
                false => Some(on.to_string()).filter(|t| !t.is_empty()),
            });
        }
        found.sort();
        found.dedup();
        let library = PLAIN_LAMBDA.contains(&function);
        match found.as_slice() {
            [] if library => LambdaOn::Nothing,
            [None] => LambdaOn::Nothing,
            [Some(t)] if t == UNDECIDED => LambdaOn::Unknown,
            [Some(t)] if sure => LambdaOn::Type(t.clone()),
            [Some(t)] if free || !library => LambdaOn::Guess(t.clone()),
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

    /// Which of the twins `cands` a name means (see [`Self::decide_home`]): a type nested in one
    /// around it or in that one's supertype, else an import's, the package's, then a `.*` import's.
    pub(super) fn kotlin_home(
        &self,
        f: &FileFacts,
        qual: Option<&str>,
        local: &str,
        cands: &[String],
        at: Option<usize>,
    ) -> Option<String> {
        let home = |h: &str| cands.iter().find(|k| *k == h).cloned();
        let package = self.home_at(&f.path, LangId::Kotlin, at.unwrap_or(0));
        let scope = self.type_scope(f, LangId::Kotlin, at.unwrap_or(0));
        let inside = scope.strip_prefix(&package).unwrap_or("");
        let around = || {
            let ends = inside.match_indices('.').map(|(i, _)| i).skip(1);
            let ends: Vec<usize> = ends.chain([inside.len()]).filter(|e| *e > 0).collect();
            (ends.into_iter().rev()).map(|e| format!("{package}{}", &inside[..e]))
        };
        let import = |n: &str| {
            let i = (f.imports.iter()).find(|i| i.local_name == n && i.original_name != "*")?;
            let path = i.module_path.trim_start_matches("import ");
            let from = path.strip_suffix(i.original_name.as_str()).unwrap_or(path);
            Some((from.trim_end_matches('.'), i.original_name.as_str()))
        };
        let src = self.sources.get(&f.path).map_or("", String::as_str);
        if let Some(q) = qual {
            let (head, rest) = q.split_at(q.find('.').unwrap_or(q.len()));
            if let Some((from, name)) = import(head) {
                return home(&format!("{from}.{name}{rest}"));
            }
            return (around()
                .chain([package.clone()])
                .map(|s| format!("{s}.{q}")))
            .chain([q.to_string()])
            .chain(wildcard_imports(src).iter().map(|w| format!("{w}.{q}")))
            .find_map(|h| home(&h));
        }
        for outer in around() {
            if let Some(h) = home(&outer) {
                return Some(h);
            }
            let name = outer.rsplit('.').next().unwrap_or_default();
            let ty = (f.types.iter()).find(|t| t.name == name);
            for sup in ty.into_iter().flat_map(|t| &t.supertypes) {
                let of = format!(".{}", normalize_type_name(sup));
                if let [k] = cands
                    .iter()
                    .filter(|k| k.ends_with(&of))
                    .collect::<Vec<_>>()[..]
                {
                    return Some(k.clone());
                }
            }
        }
        if let Some((from, _)) = import(local) {
            // Text of unknown place may stand beside the nested one.
            if at.is_none() && f.types.iter().any(|t| t.name == local) {
                return None;
            }
            return Some(home(from).unwrap_or_else(|| LIBRARY.to_string()));
        }
        if at.is_none() {
            let own: Vec<_> = (f.types.iter().enumerate())
                .filter(|(_, t)| t.name == local)
                .collect();
            match own[..] {
                [] => {}
                [(i, _)] => return self.type_home(&f.path, i),
                _ => return None,
            }
        }
        home(&package).or_else(|| {
            let mut opened = wildcard_imports(src).into_iter().filter_map(home);
            opened.next().filter(|_| opened.next().is_none())
        })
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
        let mut by_file: HashMap<PathBuf, (Vec<usize>, Nesting)> = HashMap::new();
        usages.retain_mut(|u| {
            let (Some(facts), Some(src)) = (self.files.get(&u.path), self.sources.get(&u.path))
            else {
                return true;
            };
            // Java names a type nested in a Kotlin one by the same rules.
            if !matches!(facts.lang, LangId::Kotlin | LangId::Java) {
                return true;
            }
            let (starts, nesting) = by_file.entry(u.path.clone()).or_insert_with(|| {
                let after = src.match_indices('\n').map(|(i, _)| i + 1);
                let starts = std::iter::once(0).chain(after).collect();
                (starts, Nesting::of(facts, src, outer, ident))
            });
            let Some(&start) = starts.get(u.line.saturating_sub(1)) else {
                return true;
            };
            let meant = Nested {
                facts,
                src,
                outer,
                ident,
                nesting,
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

/// `Storage` of `fun <T> Storage<T>.update(..)`.
fn extended(s: &SymbolDef) -> Option<&str> {
    let at = (s.signature.match_indices(s.name.as_str())).find(|(i, _)| {
        let after = s.signature.get(i + s.name.len()..).unwrap_or("");
        after.trim_start().starts_with('(')
    })?;
    let on = s.signature.get(..at.0)?.trim_end().strip_suffix('.')?;
    let on = without_type_args(on.trim_end_matches('?'))?;
    on.rsplit(|c| !is_ident(c)).next().filter(|o| !o.is_empty())
}

/// The type directly around `span`.
fn outer_of<'a>(facts: &'a FileFacts, span: &Span) -> Option<&'a TypeDef> {
    (facts.types.iter())
        .filter(|t| t.span.start_byte <= span.start_byte && span.end_byte <= t.span.end_byte)
        .filter(|t| (t.span.start_byte, t.span.end_byte) != (span.start_byte, span.end_byte))
        .max_by_key(|t| t.span.start_byte)
}

/// What `Nested` asks of a file for each usage, read once: a file may hold thousands.
struct Nesting<'a> {
    /// The types by position, each with the index of the one directly around it.
    types: Vec<(&'a TypeDef, Option<usize>)>,
    /// Those directly around a type `ident`; `None` for one at the top level.
    holders: HashSet<Option<usize>>,
    /// `import a.LoginContract.*`
    opened: bool,
}

impl<'a> Nesting<'a> {
    fn of(facts: &'a FileFacts, src: &str, outer: &str, ident: &str) -> Self {
        let mut sorted: Vec<&TypeDef> = facts.types.iter().collect();
        sorted.sort_by_key(|t| (t.span.start_byte, std::cmp::Reverse(t.span.end_byte)));
        let mut types: Vec<(&TypeDef, Option<usize>)> = Vec::new();
        let mut holders = HashSet::new();
        for t in sorted {
            let mut up = types.len().checked_sub(1);
            while let Some((o, next)) = up.and_then(|i| types.get(i))
                && o.span.end_byte < t.span.end_byte
            {
                up = *next;
            }
            if t.name == ident {
                holders.insert(up);
            }
            types.push((t, up));
        }
        let opened =
            (wildcard_imports(src).into_iter()).any(|w| w.rsplit('.').next() == Some(outer));
        Nesting {
            types,
            holders,
            opened,
        }
    }

    /// The types around byte `at` by their index, innermost first.
    fn around(&self, at: usize) -> impl Iterator<Item = (usize, &'a TypeDef)> {
        let last = self.types.partition_point(|(t, _)| t.span.start_byte <= at);
        std::iter::successors(last.checked_sub(1), |&i| self.types.get(i)?.1)
            .filter_map(|i| Some((i, self.types.get(i)?.0)))
            .filter(move |(_, t)| at < t.span.end_byte)
    }
}

/// The type `ident` nested in `outer`, looked for in one file.
struct Nested<'a> {
    facts: &'a FileFacts,
    src: &'a str,
    outer: &'a str,
    ident: &'a str,
    nesting: &'a Nesting<'a>,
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
            if let Some((i, _)) = (self.nesting.around(start)).find(|(_, t)| t.name == self.ident) {
                let up = self.nesting.types.get(i).and_then(|(_, up)| *up);
                let up = up.and_then(|i| self.nesting.types.get(i));
                return Some(up.is_some_and(|(o, _)| o.name == self.outer));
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
        let mut head = without_type_args(head.trim_end())?;
        // `Host.Companion.Event` is nested in the companion of `Host`.
        if self.outer != "Companion"
            && let Some(host) = head.strip_suffix(".Companion")
        {
            head = host;
        }
        let from = head.rfind(|c| !is_ident(c)).map_or(0, |i| i + 1);
        let written = &head[from..];
        if written.is_empty() {
            return None;
        }
        let alias = (self.facts.imports.iter()).find(|i| i.local_name == written);
        let written = alias.map_or(written, |i| i.original_name.as_str());
        // Kotlin takes neither a type alias nor a subclass of `outer` for one here.
        Some(written == self.outer)
    }

    /// Without a qualifier at byte `at`; `import` is the file's import of the name.
    fn in_scope(&self, at: usize, import: Option<&Import>) -> Option<bool> {
        let around: Vec<(usize, &TypeDef)> = self.nesting.around(at).collect();
        let holder = (around.iter()).find(|(i, _)| self.nesting.holders.contains(&Some(*i)));
        if let Some((_, t)) = holder {
            return Some(t.name == self.outer);
        }
        // A superclass hands its nested types down.
        if (around.iter()).any(|(_, t)| t.supertypes.iter().any(|s| s == self.outer)) {
            return None;
        }
        if let Some(i) = import {
            return Some(i.module_path.rsplit('.').nth(1) == Some(self.outer));
        }
        if self.nesting.holders.contains(&None) {
            return Some(false);
        }
        if self.nesting.opened {
            return Some(true);
        }
        // A superclass outside this file may declare or inherit the name.
        let inherits = around.iter().any(|(_, t)| !t.supertypes.is_empty());
        if inherits { None } else { Some(false) }
    }
}

/// `Box` of `Box<Map<String, Int>>`; `None` where the brackets do not close.
fn without_type_args(text: &str) -> Option<&str> {
    let mut depth = 0usize;
    for (i, c) in text.char_indices().rev() {
        match c {
            '>' => depth += 1,
            '<' => depth = depth.checked_sub(1)?,
            _ => {}
        }
        if depth == 0 {
            return Some(if c == '<' { text[..i].trim_end() } else { text });
        }
    }
    None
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
