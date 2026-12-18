//! Unified diff parsing, and how a diff changed each definition: the old text of every changed
//! file is rebuilt from the current one and its hunks, both are parsed, and their definitions
//! compared by qualified name and parameters.

use super::*;
use crate::ir::{FileFacts, TypeDef, fold_case};
use overloads::{Contract, DeclChange, compare_decls, member_ctor};
use std::cmp::Reverse;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DiffDetail {
    /// By the path of the `File` input; a deleted file's by its old path.
    pub(super) files: BTreeMap<String, FileDiff>,
    /// Changed lines in diff order, keyed alike: what each target shows of its change.
    pub(super) lines: BTreeMap<String, Vec<DiffLine>>,
    /// Old paths of the deleted files.
    pub(super) deleted: Vec<String>,
}

/// A changed line as a target shows it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ChangeLine {
    /// `-` (removed) or `+` (added).
    pub op: &'static str,
    /// The old file's line for `-`, the new file's for `+`.
    pub line: usize,
    /// Trimmed; a long line is cut.
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct DiffLine {
    pub(super) change: ChangeLine,
    /// The new-file line it sits at: for a removed line, the one after it.
    pub(super) at: usize,
}

const OLD_PATH_USES: &str = " (uses by its old path, such as imports, are not traced)";

/// Changed lines kept for the targets: past this a huge diff costs no more memory.
const MAX_KEPT_LINES: usize = 100_000;

/// One file's hunks, enough to rebuild its old text.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct FileDiff {
    /// A renamed file's old path: the language its old text is parsed in.
    old_path: Option<String>,
    /// Each hunk's count of old and new lines before it, and its lines: `-`, `+` or ` ` and
    /// the text, each ending in `\n`. Code files only.
    hunks: Vec<(usize, usize, String)>,
}

/// A changed file's old text and where its lines changed.
pub(super) struct Rebuilt {
    text: String,
    /// Removed old lines and the new-file line after each.
    removed: Vec<(usize, usize)>,
    /// Added new lines.
    added: Vec<usize>,
}

impl FileDiff {
    /// The old text: `src` with the hunks undone. `None` when a context or added line is not
    /// `src`'s line at its place (the diff is stale or of another tree).
    fn rebuild(&self, src: &str) -> Option<Rebuilt> {
        let same = |file: &str, diff: &str| {
            file.trim_end() == diff.trim_start_matches('\u{feff}').trim_end()
        };
        let mut file = src.split_inclusive('\n');
        let mut out = Rebuilt {
            text: String::with_capacity(src.len()),
            removed: Vec::new(),
            added: Vec::new(),
        };
        let (mut old_no, mut new_no) = (0usize, 0usize);
        let copy = |line: &str, text: &mut String| {
            text.push_str(line.trim_end_matches(['\n', '\r']));
            text.push('\n');
        };
        for (_, new_before, body) in &self.hunks {
            while new_no < *new_before {
                copy(file.next()?, &mut out.text);
                (old_no, new_no) = (old_no + 1, new_no + 1);
            }
            // The old side's numbers follow from the lines; only the new side is checked.
            if new_no != *new_before {
                return None;
            }
            for line in body.lines() {
                let (op, text) = line.split_at_checked(1)?;
                if op == "-" {
                    old_no += 1;
                    out.removed.push((old_no, new_no + 1));
                    copy(text, &mut out.text);
                    continue;
                }
                let f = file.next()?;
                if !same(f, text) {
                    return None;
                }
                new_no += 1;
                if op == "+" {
                    out.added.push(new_no);
                } else {
                    old_no += 1;
                    copy(f, &mut out.text);
                }
            }
        }
        file.for_each(|l| copy(l, &mut out.text));
        Some(out)
    }
}

impl FileDiff {
    /// The hunks' old side (as a `Rebuilt`) and new side alone, each line at its number with
    /// blank lines between hunks.
    fn sides(&self) -> Option<(Rebuilt, String)> {
        let mut old = Rebuilt {
            text: String::new(),
            removed: Vec::new(),
            added: Vec::new(),
        };
        let mut new = String::new();
        let (mut old_no, mut new_no) = (0usize, 0usize);
        for (old_before, new_before, body) in &self.hunks {
            while old_no < *old_before {
                old.text.push('\n');
                old_no += 1;
            }
            while new_no < *new_before {
                new.push('\n');
                new_no += 1;
            }
            for line in body.lines() {
                let (op, text) = line.split_at_checked(1)?;
                if op != "+" {
                    old_no += 1;
                    old.text.push_str(text);
                    old.text.push('\n');
                    if op == "-" {
                        old.removed.push((old_no, new_no + 1));
                    }
                }
                if op != "-" {
                    new_no += 1;
                    new.push_str(text);
                    new.push('\n');
                    if op == "+" {
                        old.added.push(new_no);
                    }
                }
            }
        }
        Some((old, new))
    }
}

impl Rebuilt {
    /// Whether old line `old` was removed and new line `new` added elsewhere than where the
    /// removal left off: a definition that went from one place to another, not one rewritten
    /// in place.
    fn moved(&self, old: usize, new: usize) -> bool {
        let removed = self.removed.binary_search_by_key(&old, |r| r.0).ok();
        removed.is_some_and(|r| self.removed[r].1 != new && self.added.binary_search(&new).is_ok())
    }

    fn span(&self, key: &str, (start, end): (usize, usize)) -> OldSpan {
        let i = self.removed.partition_point(|r| r.0 < start);
        let at = self
            .removed
            .get(i)
            .filter(|r| r.0 <= end)
            .map_or(start, |r| r.1);
        OldSpan {
            key: key.to_string(),
            start,
            end,
            at,
        }
    }
}

/// Where a definition was: the diff's path of its file, its old lines, and the new-file line
/// its removal sits at.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct OldSpan {
    pub(super) key: String,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) at: usize,
}

/// A definition of a file's symbols, types or own-target fields.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum At {
    Sym(usize),
    Type(usize),
    /// A type's and its field's index.
    Field(usize, usize),
}

/// A definition as old and new are compared.
#[derive(Debug, Clone)]
pub(super) struct Entry {
    pub(super) at: At,
    /// Its kind (`M`ethod or function, `V`ariable, te`X`t, `T`ype, `F`ield) and qualified name,
    /// case folded where the language ignores case: what pairs old and new.
    key: String,
    pub(super) qname: String,
    pub(super) name: String,
    /// Its parameter types, and their count: what tells overloads apart.
    params: String,
    arity: usize,
    lines: (usize, usize),
    /// Its text from its line start, without the members it holds.
    pub(super) text: String,
    /// The declaration's length in `text`, up to its body.
    head: usize,
    /// It holds members: its own text compares without layout.
    holder: bool,
    pub(super) test: bool,
    /// A type's members and marks: what its uses take from it besides its header.
    parts: Option<Box<Parts>>,
}

/// A type as its uses see it besides its header.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Parts {
    kind: TypeKind,
    /// Its decorator lines (`@dataclass`), which a parser may leave out of its span.
    marks: String,
    /// Each member's name and text, in order.
    members: Vec<(String, String)>,
}

/// How a type's members are passed where it is built.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Form {
    /// A brace literal names them: Rust and Go structs, TypeScript interfaces.
    Literal,
    /// They are a generated constructor's parameters: Python dataclasses, Lombok.
    Ctor,
    /// An exhaustive match lists them: Rust enums.
    Variants,
    Other,
}

/// What a changed type takes from its uses besides its header's contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Shape {
    pub(super) form: Form,
    /// Every mention breaks: its generic parameters changed, or its members were not read.
    pub(super) mentions: bool,
    /// Members a literal must now name that it did not have to, or variants it gained.
    pub(super) fresh: Vec<String>,
    /// Members it lost, or variants whose payload changed: a use naming one breaks.
    pub(super) gone: Vec<String>,
    /// Go: its members changed in order or count, which an unkeyed literal lists.
    pub(super) reordered: bool,
}

impl Shape {
    /// Whether a use can break by it beyond its header's contract.
    pub(super) fn takes(&self) -> bool {
        self.mentions
            || match self.form {
                Form::Literal | Form::Variants => {
                    !self.fresh.is_empty() || !self.gone.is_empty() || self.reordered
                }
                Form::Ctor | Form::Other => false,
            }
    }
}

impl Entry {
    pub(super) fn head(&self) -> &str {
        self.text.get(..self.head).unwrap_or(&self.text)
    }
}

/// How a diff changed a target. Variants in the order of their names, which they print as.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Change {
    Added,
    Body,
    Moved,
    Removed,
    Signature,
}

impl Change {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Change::Added => "added",
            Change::Body => "body",
            Change::Moved => "moved",
            Change::Removed => "removed",
            Change::Signature => "signature",
        }
    }

    /// The change a printed name stands for: `as_str` undone.
    pub(super) fn parse(name: &str) -> Option<Change> {
        use Change::*;
        [Added, Body, Moved, Removed, Signature]
            .into_iter()
            .find(|c| c.as_str() == name)
    }
}

/// How the diff changed a definition of the new file.
#[derive(Debug, Clone)]
pub(super) struct Label {
    /// Never `Removed`: a removed definition is a `Gone`.
    pub(super) kind: Change,
    pub(super) contract: Option<Box<Contract>>,
    pub(super) old: Option<OldSpan>,
    /// A changed signature's old declaration.
    pub(super) old_head: String,
}

/// An old definition the new files lack.
#[derive(Debug, Clone)]
pub(super) struct Gone {
    pub(super) entry: Entry,
    pub(super) old: OldSpan,
}

/// How the diff changed one file.
pub(super) struct Compared {
    pub(super) key: String,
    lang: LangId,
    /// The new file's changed and added definitions; one not here is unchanged.
    pub(super) labels: HashMap<At, Label>,
    /// The new file's changed types: what their uses take from them, labelled or not.
    pub(super) shapes: HashMap<At, Shape>,
    pub(super) gone: Vec<Gone>,
    /// The added definitions, which another file may have lost.
    added: Vec<Entry>,
}

/// Whether field `fd` is a component its type's first line declares (`record Order(.., double
/// total)`, C#'s positional record, Kotlin's `class User(val name: String)`), or a C++ enum's
/// constant: an entry of its own while its type's text keeps it.
fn in_header(lang: LangId, td: &TypeDef, fd: &FieldDef) -> bool {
    let inside = fd.span.start_byte > td.span.start_byte;
    match lang {
        LangId::Java | LangId::CSharp | LangId::Kotlin | LangId::Scala => {
            inside && fd.span.start_line == td.span.start_line
        }
        LangId::Cpp | LangId::C => inside && td.kind == TypeKind::Enum,
        _ => false,
    }
}

/// The definitions of `facts` (parsed from `src`) old and new are compared by.
fn entries(facts: &FileFacts, src: &str) -> Vec<Entry> {
    let lang = facts.lang;
    let mut raw: Vec<(At, Span)> = Vec::new();
    for (i, s) in facts.symbols.iter().enumerate() {
        if !is_synthetic(s) && !is_module_decl(s) {
            raw.push((At::Sym(i), decorated(s.span, src)));
        }
    }
    for (t, td) in facts.types.iter().enumerate() {
        raw.push((At::Type(t), td.span));
        if field_targets(lang, td.kind) || td.fields.iter().any(|f| in_header(lang, td, f)) {
            for (f, fd) in td.fields.iter().enumerate() {
                let below = fd.span.start_line > td.span.start_line;
                if (below || in_header(lang, td, fd)) && fd.span.end_line <= td.span.end_line {
                    raw.push((At::Field(t, f), fd.span));
                }
            }
        }
    }
    // Each one's innermost holder, outer ones first: a type before a symbol of the same span,
    // a symbol before a field.
    let rank = |at: At| match at {
        At::Type(_) => 0,
        At::Sym(_) => 1,
        At::Field(..) => 2,
    };
    let mut order: Vec<usize> = (0..raw.len()).collect();
    order.sort_by_key(|&i| {
        let (at, s) = raw[i];
        (s.start_byte, Reverse(s.end_byte), rank(at))
    });
    let mut parent: Vec<Option<usize>> = vec![None; raw.len()];
    let mut stack: Vec<usize> = Vec::new();
    for &i in &order {
        let s = raw[i].1;
        while let Some(&top) = stack.last() {
            let t = raw[top].1;
            if t.start_byte <= s.start_byte && s.end_byte <= t.end_byte {
                break;
            }
            stack.pop();
        }
        parent[i] = stack.last().copied();
        stack.push(i);
    }
    // A field inside a member (a property's accessors, Python's `self.x` in `__init__`, a
    // constructor parameter) is that member's.
    let held = |i: usize| {
        matches!(raw[i].0, At::Field(..)) && parent[i].is_some_and(|p| rank(raw[p].0) == 1)
    };
    // A member its type's header or constructor declares (a record component, a TypeScript
    // parameter property): its holder's text keeps it, yet its own entry tells it went.
    let declared = |i: usize| match raw[i].0 {
        At::Field(t, f) => {
            in_header(lang, &facts.types[t], &facts.types[t].fields[f])
                || held(i) && lang.is_ts_js()
        }
        _ => false,
    };
    // Each type's members: its own fields, or (a Rust enum's variants) what the parser lists.
    let mut members: HashMap<usize, Vec<(String, String)>> = HashMap::new();
    let member = |fd: &FieldDef| {
        let text = src.get(fd.span.start_byte..fd.span.end_byte).unwrap_or("");
        (fd.name.clone(), collapse_ws(text))
    };
    for &i in &order {
        if let At::Field(t, f) = raw[i].0
            && !held(i)
            && !declared(i)
        {
            members
                .entry(t)
                .or_default()
                .push(member(&facts.types[t].fields[f]));
        }
    }
    for (t, td) in facts.types.iter().enumerate() {
        if !field_targets(lang, td.kind) {
            let inside = |f: &&FieldDef| {
                f.span.start_byte >= td.span.start_byte && f.span.end_byte <= td.span.end_byte
            };
            let own = td.fields.iter().filter(inside).map(member);
            members.insert(t, own.collect());
        }
    }
    let mut kids: Vec<Vec<usize>> = vec![Vec::new(); raw.len()];
    for &i in &order {
        if let Some(p) = parent[i]
            && !held(i)
            && !declared(i)
            && (raw[p].1.start_byte, raw[p].1.end_byte) != (raw[i].1.start_byte, raw[i].1.end_byte)
        {
            kids[p].push(i);
        }
    }
    // From the line start, past another definition ending on that line.
    let from = |s: Span| {
        let line = src
            .get(..s.start_byte)
            .map_or(0, |b| b.rfind('\n').map_or(0, |i| i + 1));
        let before = src.get(line..s.start_byte).unwrap_or("");
        line + before.rfind(['{', '}', ';']).map_or(0, |i| i + 1)
    };
    let ci = lang.is_case_insensitive();
    let mut out = Vec::with_capacity(raw.len());
    for &i in &order {
        if held(i) && !declared(i) {
            continue;
        }
        let (at, span) = raw[i];
        let start = if declared(i) {
            span.start_byte
        } else {
            from(span)
        };
        let (mut text, mut pos) = (String::new(), start);
        for &k in &kids[i] {
            let ks = raw[k].1;
            let cut = from(ks).max(pos);
            if cut < ks.end_byte {
                text.push_str(src.get(pos..cut).unwrap_or(""));
                pos = ks.end_byte;
            }
        }
        text.push_str(src.get(pos..span.end_byte.max(pos)).unwrap_or(""));
        text.retain(|c| c != '\r');
        // A C++ member's access is the section it sits in (`private:` above it): moved under
        // another label, its declaration changed.
        if let (LangId::Cpp | LangId::C, At::Sym(_), Some(p)) = (lang, at, parent[i])
            && let At::Type(t) = raw[p].0
        {
            let td = &facts.types[t];
            let before = src.get(td.span.start_byte..span.start_byte).unwrap_or("");
            let label = (["public", "protected", "private"].into_iter())
                .filter_map(|l| before.rfind(&format!("{l}:")).map(|at| (at, l)))
                .max()
                .map(|(_, l)| l)
                .or(match td.kind {
                    TypeKind::Class => Some("private"),
                    TypeKind::Struct => Some("public"),
                    _ => None,
                });
            if let Some(l) = label {
                text.insert_str(0, &format!("{l} "));
            }
        }
        let (class, qname, name, params, member, whole) = match at {
            At::Sym(s) => {
                let s = &facts.symbols[s];
                let class = match s.kind {
                    SymbolKind::Test => 'X',
                    SymbolKind::Variable => 'V',
                    _ => 'M',
                };
                let params: Vec<&str> = (s.params.iter())
                    .map(|p| p.type_ref.as_ref().map_or("", |t| t.raw.as_str()))
                    .collect();
                let member = s.kind == SymbolKind::Variable;
                let qname = s.qualified_name();
                (class, qname, &s.name, params.join(","), member, false)
            }
            At::Type(t) => {
                let td = &facts.types[t];
                // An enum whose variants were not read compares whole.
                let whole = td.kind == TypeKind::TypeAlias
                    || td.kind == TypeKind::Enum && members.get(&t).is_none_or(Vec::is_empty);
                ('T', td.name.clone(), &td.name, String::new(), false, whole)
            }
            At::Field(t, f) => {
                let (td, fd) = (&facts.types[t], &facts.types[t].fields[f]);
                let qname = format!("{}.{}", td.name, fd.name);
                ('F', qname, &fd.name, String::new(), true, false)
            }
        };
        let colon = lang == LangId::Python && !member;
        let eol = !member
            && matches!(
                lang,
                LangId::Ruby | LangId::Lua | LangId::Elixir | LangId::VisualBasic
            );
        let head = match whole {
            true => text.len(),
            false => body_opener(&text, colon, eol, !member).unwrap_or(text.len()),
        };
        let arity = match at {
            At::Sym(s) => facts.symbols[s].params.len(),
            _ => 0,
        };
        let key = format!(
            "{class}{}",
            if ci { fold_case(&qname) } else { qname.clone() }
        );
        out.push(Entry {
            at,
            key,
            qname,
            name: name.clone(),
            params,
            arity,
            lines: (span.start_line, span.end_line),
            text,
            head,
            holder: !kids[i].is_empty(),
            test: class == 'X',
            parts: match at {
                At::Type(t) => {
                    let td = &facts.types[t];
                    let marks = super::decorated(td.span, src).start_byte;
                    Some(Box::new(Parts {
                        kind: td.kind,
                        marks: src.get(marks..td.span.start_byte).unwrap_or("").to_string(),
                        members: members.remove(&t).unwrap_or_default(),
                    }))
                }
                _ => None,
            },
        });
    }
    out
}

/// What became of old definition `o` as new `n`: `None` when unchanged. `moved`: it went to
/// another place, where the same text is a move.
fn judge(
    o: &Entry,
    n: &Entry,
    moved: bool,
    lang: LangId,
) -> Option<(Change, Option<Box<Contract>>)> {
    let ci = lang.is_case_insensitive();
    let eq = |a: &str, b: &str| a == b || ci && a.to_lowercase() == b.to_lowercase();
    let flat = |e: &Entry| collapse_ws(&e.text);
    if moved && eq(&flat(o), &flat(n)) {
        return Some((Change::Moved, None));
    }
    // A holder's own text is mostly the layout around its members and their doc comments.
    let code = |e: &Entry| {
        let lines = e.text.lines().filter(|l| !is_comment(l.trim(), lang));
        collapse_ws(&lines.collect::<Vec<_>>().join("\n"))
    };
    if o.text == n.text || (o.holder || n.holder) && code(o) == code(n) {
        return None;
    }
    // A lint suppression is no contract change; in VB, Pascal or SQL neither is a name's case.
    let head = |e: &Entry| {
        let head = (e.head().lines())
            .filter(|l| !is_suppression(l.trim()))
            .collect::<Vec<_>>()
            .join("\n");
        if ci { head.to_lowercase() } else { head }
    };
    Some(match compare_decls(&head(o), &head(n), &n.name, lang) {
        DeclChange::Same => (Change::Body, None),
        DeclChange::Calls(c) => (Change::Signature, Some(c)),
        DeclChange::Breaks => (Change::Signature, None),
    })
}

/// A label and, for a changed signature, its contract.
type Judgment = Option<(Change, Option<Box<Contract>>)>;

/// What became of old definition `o` as new `n` (`judge`), and for a type what its uses take
/// from it: its label says `signature` only when its header, its construction or its variants
/// changed in a way a use can break by.
fn label_of(o: &Entry, n: &Entry, moved: bool, lang: LangId) -> (Judgment, Option<Shape>) {
    let judged = judge(o, n, moved, lang);
    let (Some(po), Some(pn)) = (&o.parts, &n.parts) else {
        return (judged, None);
    };
    if judged.is_none() && po == pn || judged.as_ref().is_some_and(|j| j.0 == Change::Moved) {
        return (judged, None);
    }
    let form = form_of(lang, pn, n.head());
    fn required(p: &Parts, form: Form, lang: LangId) -> Vec<&str> {
        (p.members.iter())
            .filter(|(_, text)| match form {
                Form::Literal => lang != LangId::Go && !optional_member(text, lang),
                Form::Variants => true,
                _ => false,
            })
            .map(|(name, _)| name.as_str())
            .collect()
    }
    let (was, now) = (required(po, form, lang), required(pn, form, lang));
    // Sets, so a type with thousands of members costs no square.
    let was: HashSet<&str> = was.into_iter().collect();
    let kept: HashSet<&(String, String)> = pn.members.iter().collect();
    let names: HashSet<&str> = pn.members.iter().map(|m| m.0.as_str()).collect();
    let shape = Shape {
        form,
        // Generic parameters changed, or an enum's variants not read (it compares whole).
        mentions: generics(o.head(), &o.name) != generics(n.head(), &n.name)
            || pn.kind == TypeKind::Enum && pn.members.is_empty() && o.text != n.text,
        fresh: (now.iter())
            .filter(|m| !was.contains(*m))
            .map(|m| m.to_string())
            .collect(),
        // A variant whose payload changed breaks what names it as a lost one does; one whose
        // tuple only retyped its items, what passes or binds them as only types tell.
        gone: (po.members.iter())
            .filter(|m| {
                let retyped = || {
                    let now = pn.members.iter().find(|n| n.0 == m.0);
                    let arity = tuple_arity(&m.1, &m.0);
                    arity.is_some() && now.and_then(|n| tuple_arity(&n.1, &n.0)) == arity
                };
                !names.contains(m.0.as_str())
                    || form == Form::Variants && !kept.contains(m) && !retyped()
            })
            .map(|m| m.0.clone())
            .collect(),
        // Order and count only: a retyped member is its own target's (an untyped constant in
        // an unkeyed literal still fits), one renamed in place keeps its slot. shortcut: one
        // turned unexported counts too, though a literal in its own package may still list it;
        // tell them apart by the literal's package when that matters.
        reordered: lang == LangId::Go && {
            let (a, b) = (&po.members, &pn.members);
            let moved = |(i, m): (usize, &(String, String))| {
                (b.iter()).position(|n| n.0 == m.0).is_some_and(|j| j != i)
            };
            let exported = |p: &[(String, String)]| {
                (p.iter())
                    .filter(|m| m.0.starts_with(char::is_uppercase))
                    .count()
            };
            a.len() != b.len() || a.iter().enumerate().any(moved) || exported(b) < exported(a)
        },
    };
    let mut contract = judged.as_ref().and_then(|j| j.1.clone());
    if form == Form::Ctor && contract.as_ref().is_none_or(|c| !c.changes_params()) {
        let params = |p: &Parts| ctor_params(p, lang, n.head());
        contract = member_ctor(&n.name, lang, &params(po), &params(pn)).map(Box::new);
    }
    let takes = shape.takes()
        || (contract.as_ref()).is_some_and(|c| c.changes_params() || c.narrowed.is_some());
    let kind = match judged.as_ref().map(|j| j.0) {
        _ if takes => Change::Signature,
        Some(k) => k,
        None => return (None, Some(shape)),
    };
    (Some((kind, contract)), Some(shape))
}

/// How a type of `lang` is built from its members, its header `head` and marks telling.
fn form_of(lang: LangId, p: &Parts, head: &str) -> Form {
    let marked = |names: &[&str]| {
        (p.marks.lines().chain(head.lines()))
            .map(str::trim_start)
            .any(|l| names.iter().any(|n| l.starts_with(n)))
    };
    match (lang, p.kind) {
        (LangId::Rust | LangId::Go, TypeKind::Struct) => Form::Literal,
        (LangId::TypeScript, TypeKind::Interface) => Form::Literal,
        (LangId::Rust, TypeKind::Enum) => Form::Variants,
        (LangId::Python, TypeKind::Class)
            if marked(&[
                "@dataclass",
                "@dataclasses.dataclass",
                "@attr.s",
                "@define",
                "@frozen",
            ]) =>
        {
            Form::Ctor
        }
        // Lombok's generated constructor, unless a no-argument one stands beside it.
        (LangId::Java, TypeKind::Class)
            if marked(&[
                "@AllArgsConstructor",
                "@RequiredArgsConstructor",
                "@Value",
                "@Data",
            ]) && !marked(&["@NoArgsConstructor"]) =>
        {
            Form::Ctor
        }
        _ => Form::Other,
    }
}

/// A member a literal may leave out: TypeScript's `x?: T`, a default (`a: u32 = 0`).
fn optional_member(text: &str, lang: LangId) -> bool {
    match lang {
        LangId::TypeScript => text
            .split(':')
            .next()
            .is_some_and(|n| n.trim_end().ends_with('?')),
        _ => text.contains('='),
    }
}

/// The generated constructor's parameters, as `lang` writes them: a dataclass's fields
/// (`x`, `y=0`; a type no caller is checked against), the fields Lombok's `@AllArgsConstructor`
/// (`@Value`) or `@RequiredArgsConstructor` (`@Data`: final or `@NonNull` ones) takes.
fn ctor_params(p: &Parts, lang: LangId, head: &str) -> Vec<String> {
    // Annotations a parser leaves out of the type's span sit in its marks.
    let head = format!("{}{head}", p.marks);
    let all = head.contains("@AllArgsConstructor") || head.contains("@Value");
    let mut out = Vec::new();
    for (name, text) in &p.members {
        let text = text.trim_end_matches(';').trim();
        let (decl, init) = match text.split_once('=') {
            Some((d, _)) => (d.trim_end(), true),
            None => (text, false),
        };
        match lang {
            LangId::Python if !decl.contains("ClassVar") => {
                out.push(if init {
                    format!("{name}=0")
                } else {
                    name.clone()
                });
            }
            LangId::Java => {
                let words: Vec<&str> = decl.split_whitespace().collect();
                let fin = words.contains(&"final") || head.contains("@Value");
                let taken = match all {
                    true => !(fin && init),
                    false => !init && (fin || decl.contains("@NonNull")),
                };
                if !words.contains(&"static") && taken {
                    let typed = words.iter().filter(|w| !w.starts_with('@'));
                    let typed = typed.filter(|w| !MODIFIERS.contains(w));
                    out.push(typed.copied().collect::<Vec<_>>().join(" "));
                }
            }
            _ => {}
        }
    }
    out
}

const MODIFIERS: &[&str] = &[
    "public",
    "protected",
    "private",
    "final",
    "transient",
    "volatile",
];

/// How many items tuple variant `name` (`Parse(String, u32)`) holds, as written in `text`.
fn tuple_arity(text: &str, name: &str) -> Option<usize> {
    let inner = text[text.find(name)? + name.len()..]
        .trim_start()
        .strip_prefix('(')?;
    let (mut depth, mut items, mut item) = (0usize, 0usize, false);
    for c in inner.chars() {
        match c {
            '(' | '[' | '<' | '{' => depth += 1,
            ')' if depth == 0 => return Some(items + usize::from(item)),
            ')' | ']' | '>' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => (items, item) = (items + usize::from(item), false),
            c if !c.is_whitespace() => item = true,
            _ => {}
        }
    }
    None
}

/// A type's generic parameter list after its name in `head` (`<T>`, Go's `[T any]`): what every
/// mention of it spells.
fn generics(head: &str, name: &str) -> String {
    let flat = collapse_ws(head);
    let Some(at) = word_hits(&flat, name, false, false).next() else {
        return String::new();
    };
    let after = flat[at + name.len()..].trim_start();
    let (open, close) = match after.chars().next() {
        Some('<') => ('<', '>'),
        Some('[') => ('[', ']'),
        _ => return String::new(),
    };
    let mut depth = 0usize;
    for (i, c) in after.char_indices() {
        if c == open {
            depth += 1;
        } else if c == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return after[..=i].replace(' ', "");
            }
        }
    }
    after.replace(' ', "")
}

type Same = fn(&Entry, &Entry) -> bool;

/// Old and new definitions of one key paired: same text, then same parameter types, then in
/// order when as many, then same parameter count. The rest were removed or added.
fn pairs(
    mut olds: Vec<usize>,
    mut news: Vec<usize>,
    old: &[Entry],
    new: &[Entry],
) -> Vec<(usize, usize)> {
    if olds.len() == 1 && news.len() == 1 {
        return vec![(olds[0], news[0])];
    }
    let mut out = Vec::new();
    let by = |olds: &mut Vec<usize>, news: &mut Vec<usize>, out: &mut Vec<_>, f: Same| {
        news.retain(|&n| match olds.iter().position(|&o| f(&old[o], &new[n])) {
            Some(p) => {
                out.push((olds.remove(p), n));
                false
            }
            None => true,
        });
    };
    // shortcut: a group of thousands (generated code, callbacks of one name) pairs in order
    // only; pair them by text too if that shows up in real code.
    let small = olds.len().saturating_mul(news.len()) <= 4096;
    if small {
        by(&mut olds, &mut news, &mut out, |a, b| a.text == b.text);
        by(&mut olds, &mut news, &mut out, |a, b| a.params == b.params);
    }
    if olds.len() == news.len() {
        out.extend(olds.drain(..).zip(news.drain(..)));
    }
    if small {
        by(&mut olds, &mut news, &mut out, |a, b| a.arity == b.arity);
    }
    out
}

/// The old text of the changed file `key`, rebuilt from the file at `path` (`None`: deleted)
/// and parsed. `None` when the diff does not match the file.
pub(super) fn old_side(key: &str, file: &FileDiff, path: Option<&Path>) -> Option<OldSide> {
    let src = match path {
        Some(p) => crate::lang::read_source_utf8_or_cp1250(p)?,
        None => String::new(),
    };
    let rb = file.rebuild(&src)?;
    let path = Path::new(file.old_path.as_deref().unwrap_or(key));
    let facts = crate::lang::parse_file(path, rb.text.as_bytes())?;
    Some((rb, facts))
}

pub(super) type OldSide = (Rebuilt, FileFacts);

/// How the diff changed the file `key`: its old side against `new`, its current text and facts
/// (`None`: deleted).
pub(super) fn compare_file(
    key: &str,
    (rb, old): &OldSide,
    new: Option<(&str, &FileFacts)>,
) -> Compared {
    let lang = new.map_or(old.lang, |(_, f)| f.lang);
    let old = entries(old, &rb.text);
    let new: Vec<Entry> = new.map(|(s, f)| entries(f, s)).unwrap_or_default();
    compare(key, lang, old, new, rb)
}

/// For a diff that does not match its file: the definitions whose first line its hunks remove
/// and whose new side lacks them, read from the hunks alone.
pub(super) fn removed_in_hunks(key: &str, file: &FileDiff) -> Option<Compared> {
    let (rb, new_text) = file.sides()?;
    let path = Path::new(file.old_path.as_deref().unwrap_or(key));
    let parse = |text: &str| crate::lang::parse_file(path, text.as_bytes());
    let (old, new) = (parse(&rb.text)?, parse(&new_text)?);
    let (old, new) = (entries(&old, &rb.text), entries(&new, &new_text));
    let mut c = compare(key, new_lang(path), old, new, &rb);
    let header = |g: &Gone| {
        rb.removed
            .binary_search_by_key(&g.old.start, |r| r.0)
            .is_ok()
    };
    c.gone.retain(header);
    c.labels.clear();
    c.added.clear();
    Some(c)
}

fn new_lang(path: &Path) -> LangId {
    for_path(path).map_or(LangId::Markdown, |l| l.id())
}

/// Pairs the old definitions with the new by key; `rb` tells moves.
fn compare(key: &str, lang: LangId, old: Vec<Entry>, new: Vec<Entry>, rb: &Rebuilt) -> Compared {
    let mut groups: HashMap<&str, (Vec<usize>, Vec<usize>)> = HashMap::new();
    for (i, e) in old.iter().enumerate() {
        groups.entry(&e.key).or_default().0.push(i);
    }
    for (i, e) in new.iter().enumerate() {
        groups.entry(&e.key).or_default().1.push(i);
    }
    let mut pair_of: Vec<Option<usize>> = vec![None; new.len()];
    let mut paired = vec![false; old.len()];
    for (olds, news) in groups.into_values() {
        if !olds.is_empty() && !news.is_empty() {
            for (o, n) in pairs(olds, news, &old, &new) {
                pair_of[n] = Some(o);
                paired[o] = true;
            }
        }
    }
    let mut out = Compared {
        key: key.to_string(),
        lang,
        labels: HashMap::new(),
        shapes: HashMap::new(),
        gone: Vec::new(),
        added: Vec::new(),
    };
    for (n, pair) in new.into_iter().zip(pair_of) {
        let label = match pair.map(|o| &old[o]) {
            Some(o) => {
                let moved = rb.moved(o.lines.0, n.lines.0);
                let (judged, shape) = label_of(o, &n, moved, lang);
                if let Some(shape) = shape {
                    out.shapes.insert(n.at, shape);
                }
                let Some((kind, contract)) = judged else {
                    continue;
                };
                Label {
                    kind,
                    contract,
                    old: Some(rb.span(key, o.lines)),
                    old_head: match kind {
                        Change::Signature => o.head().to_string(),
                        _ => String::new(),
                    },
                }
            }
            None => {
                let label = Label {
                    kind: Change::Added,
                    contract: None,
                    old: None,
                    old_head: String::new(),
                };
                out.labels.insert(n.at, label);
                out.added.push(n);
                continue;
            }
        };
        out.labels.insert(n.at, label);
    }
    for (o, e) in old.into_iter().enumerate() {
        if !paired[o] {
            out.gone.push(Gone {
                old: rb.span(key, e.lines),
                entry: e,
            });
        }
    }
    out
}

/// Pairs what one file lost with what another gained. The same definition in another file of
/// its module (a C# partial class, a Go package, a Rust `impl`) is no removal; a copy under
/// another owner or module is labelled `moved` while the old one stays removed, its callers
/// still naming the old place.
pub(super) fn pair_across(all: &mut [Compared], notes: &mut Vec<String>) {
    let mut by_key: HashMap<&str, Vec<(usize, usize)>> = HashMap::new();
    let mut by_text: HashMap<(&str, String), (usize, usize)> = HashMap::new();
    for (f, c) in all.iter().enumerate() {
        for (i, e) in c.added.iter().enumerate() {
            by_key.entry(&e.key).or_default().push((f, i));
            by_text
                .entry((&e.name, collapse_ws(&e.text)))
                .or_insert((f, i));
        }
    }
    if by_key.is_empty() {
        return;
    }
    let module = |c: &Compared, d: &Compared, qname: &str| {
        c.lang == d.lang
            && match c.lang {
                LangId::TypeScript | LangId::JavaScript | LangId::Python | LangId::Lua => false,
                LangId::Rust => qname.contains('.'),
                LangId::Go => Path::new(&c.key).parent() == Path::new(&d.key).parent(),
                _ => true,
            }
    };
    let mut taken: HashSet<(usize, usize)> = HashSet::new();
    let mut found: Vec<(usize, At, Option<Label>, Option<Shape>)> = Vec::new();
    let mut renamed: Vec<String> = Vec::new();
    let mut dropped: HashSet<(usize, usize)> = HashSet::new();
    for (f, c) in all.iter().enumerate() {
        for (k, g) in c.gone.iter().enumerate() {
            let e = &g.entry;
            let same = by_key.get(e.key.as_str()).and_then(|v| {
                (v.iter()).find(|&&(t, i)| {
                    t != f && !taken.contains(&(t, i)) && module(c, &all[t], &e.qname)
                })
            });
            if let Some(&(t, i)) = same {
                taken.insert((t, i));
                let n = &all[t].added[i];
                let (judged, shape) = label_of(e, n, true, c.lang);
                let label = judged.map(|(kind, contract)| Label {
                    kind,
                    contract,
                    old: Some(g.old.clone()),
                    old_head: e.head().to_string(),
                });
                found.push((t, n.at, label, shape));
                dropped.insert((f, k));
                continue;
            }
            if let Some(&(t, i)) = by_text.get(&(e.name.as_str(), collapse_ws(&e.text)))
                && taken.insert((t, i))
            {
                let n = &all[t].added[i];
                let label = Label {
                    kind: Change::Moved,
                    contract: None,
                    old: None,
                    old_head: String::new(),
                };
                renamed.push(format!("`{}` -> `{}` ({})", e.qname, n.qname, all[t].key));
                found.push((t, n.at, Some(label), None));
                // Its owner renamed with it: a use reaching it through a value still does, one
                // naming the old owner is the owner's.
                if (e.qname.rsplit_once('.'))
                    .is_some_and(|(o, _)| c.gone.iter().any(|g| g.entry.qname == o))
                {
                    dropped.insert((f, k));
                }
            }
        }
    }
    for (f, c) in all.iter_mut().enumerate() {
        let mut k = 0;
        c.gone.retain(|_| {
            k += 1;
            !dropped.contains(&(f, k - 1))
        });
    }
    for (t, at, label, shape) in found {
        if let Some(shape) = shape {
            all[t].shapes.insert(at, shape);
        }
        match label {
            Some(l) => all[t].labels.insert(at, l),
            None => all[t].labels.remove(&at),
        };
    }
    if !renamed.is_empty() {
        const SHOWN: usize = 5;
        let more = renamed.len().saturating_sub(SHOWN);
        renamed.truncate(SHOWN);
        notes.push(format!(
            "moved under another owner or module, the old one is removed: {}{}",
            renamed.join(", "),
            if more > 0 {
                format!(" +{more} more")
            } else {
                String::new()
            }
        ));
    }
}

/// One lint-suppression attribute alone on its line: Rust `#[allow(..)]` (`expect`, `warn`,
/// `deny`), Java `@SuppressWarnings(..)`, Kotlin `@Suppress(..)`, C# `[SuppressMessage(..)]`
/// and `#pragma warning`.
fn is_suppression(t: &str) -> bool {
    const FORMS: &[(&str, &str, &[&str])] = &[
        ("#[", "]", &["allow", "expect", "warn", "deny"]),
        ("@", "", &["SuppressWarnings", "Suppress"]),
        ("[", "]", &["SuppressMessage"]),
    ];
    t.starts_with("#pragma warning")
        || FORMS.iter().any(|&(open, close, names)| {
            let Some(body) = t.strip_prefix(open) else {
                return false;
            };
            let Some(paren) = body.find('(') else {
                return false;
            };
            // `System.Diagnostics.CodeAnalysis.SuppressMessage`, `kotlin.Suppress`, `file:Suppress`.
            let name = body[..paren].trim().rsplit(['.', ':']).next().unwrap_or("");
            let mut depth = 0usize;
            let end = body[paren..].char_indices().find_map(|(i, c)| {
                match c {
                    '(' => depth += 1,
                    ')' => depth = depth.saturating_sub(1),
                    _ => return None,
                }
                (depth == 0).then_some(paren + i + 1)
            });
            names.contains(&name) && end.is_some_and(|e| body[e..].trim() == close)
        })
}

/// Whether the trimmed line `t` is a whole comment line in `lang`.
fn is_comment(t: &str, lang: LangId) -> bool {
    use LangId::*;
    let starts = |ps: &[&str]| ps.iter().any(|p| t.starts_with(p));
    // A block comment's ` * text`, `*/`; `*x = 5;` dereferences.
    let block = || starts(&["//", "/*", "* ", "*\t", "*/"]) || t == "*";
    match lang {
        VisualBasic => {
            t.starts_with('\'') || t.get(..4).is_some_and(|w| w.eq_ignore_ascii_case("rem "))
        }
        // `{$IFDEF X}` and `(*$R+*)` are compiler directives.
        Pascal => starts(&["//", "{", "(*"]) && !starts(&["{$", "(*$"]),
        Sql => t.starts_with("--") || block(),
        Lua => t.starts_with("--"),
        Python | Ruby | Elixir => t.starts_with('#'),
        // PHP 8 attributes are `#[..]`.
        Php => block() || (t.starts_with('#') && !t.starts_with("#[")),
        // C-like: `#` starts a directive or an attribute.
        _ => block(),
    }
}

fn collapse_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Appends a range, extending the last one in place when they touch: a large diff would otherwise
/// keep one entry per changed line.
fn push_range(ranges: &mut Vec<(usize, usize)>, (start, end): (usize, usize)) {
    if let Some(last) = ranges.last_mut()
        && start >= last.0
        && start <= last.1.saturating_add(1)
    {
        last.1 = last.1.max(end);
    } else {
        ranges.push((start, end));
    }
}

pub(super) fn is_code_path(path: &Path) -> bool {
    for_path(path).is_some_and(|l| !l.id().is_config() && l.id() != LangId::Markdown)
}

/// Path part of a `---` / `+++` line, without the tab-separated label.
fn header_path_part(raw: &str) -> &str {
    raw.split('\t').next().unwrap_or(raw).trim()
}

/// True when a `diff --git` line spells its two sides with one of git's prefix pairs. Without one
/// (`--no-prefix`), a leading `c/` or `b/` is a directory.
fn git_header_has_prefixes(rest: &str) -> bool {
    const PAIRS: &[(char, char)] = &[
        ('a', 'b'),
        ('i', 'w'),
        ('c', 'w'),
        ('c', 'i'),
        ('o', 'w'),
        ('1', '2'),
    ];
    let rest = rest.trim_start_matches('"');
    PAIRS.iter().any(|&(x, y)| {
        // `-R` swaps the sides.
        [(x, y), (y, x)].iter().any(|&(old, new)| {
            rest.starts_with(&format!("{old}/"))
                && (rest.contains(&format!(" {new}/")) || rest.contains(&format!(" \"{new}/")))
        })
    })
}

struct Hunk {
    /// The new-file line of the next line.
    new_line: usize,
    old_line: usize,
    old_rem: usize,
    new_rem: usize,
    /// The header's new range, recorded when no line was.
    fallback: (usize, usize),
    recorded: bool,
    /// An open run of `-` lines no `+` line replaced yet.
    deleting: bool,
}

impl Hunk {
    /// A run of `-` lines that no `+` line replaced leaves only a place in the new file: the
    /// inverted range `(cur, cur - 1)`, which only a span holding both lines around it overlaps,
    /// so that a deleted definition does not mark its neighbour.
    fn close_deletion(&mut self, ranges: Option<&mut Vec<(usize, usize)>>) {
        if std::mem::take(&mut self.deleting)
            && let Some(ranges) = ranges
        {
            let ln = self.new_line.max(1);
            push_range(ranges, (ln, ln - 1));
            self.recorded = true;
        }
    }
}

fn keep_line(
    kept: &mut BTreeMap<String, Vec<DiffLine>>,
    count: &mut usize,
    key: &str,
    op: &'static str,
    (line, at): (usize, usize),
    text: &str,
) {
    if text.trim().is_empty() {
        return;
    }
    *count += 1;
    if *count > MAX_KEPT_LINES {
        return;
    }
    let dl = DiffLine {
        change: ChangeLine {
            op,
            line,
            text: super::format::trim_snippet(text),
        },
        at,
    };
    match kept.get_mut(key) {
        Some(v) => v.push(dl),
        None => {
            kept.insert(key.to_string(), vec![dl]);
        }
    }
}

pub fn parse_unified_diff(diff: &str) -> (Vec<ImpactInput>, Vec<String>) {
    // Changed new-file lines and hunks per path; a deleted file's by its old path, without lines.
    let mut files: BTreeMap<String, (Vec<(usize, usize)>, FileDiff)> = BTreeMap::new();
    let mut notes: Vec<String> = Vec::new();
    let mut deleted_files: Vec<String> = Vec::new();
    let mut seen_deleted: HashSet<String> = HashSet::new();
    let mut pending_old: Option<String> = None;
    // The current file's path and whether it was deleted.
    let mut cur_file: Option<(String, bool)> = None;
    let mut hunk: Option<Hunk> = None;
    // Hunk text is kept for code only, which is compared old against new.
    let mut in_code = true;
    let mut git_no_prefix = false;
    let mut strip = true;
    let mut kept: BTreeMap<String, Vec<DiffLine>> = BTreeMap::new();
    let mut kept_count = 0usize;
    // The open `diff --git` section without `---`/`+++` yet: its path once a mode line names
    // a mode change, its `rename from` and `rename to`.
    let mut bare: Option<(Option<String>, Option<String>, Option<String>)> = None;
    let close_bare = |bare: &mut Option<(Option<String>, Option<String>, Option<String>)>,
                      notes: &mut Vec<String>| {
        // A header-only section changed no line: say what it did change.
        match bare.take() {
            Some((_, Some(from), Some(to))) => notes.push(format!(
                "renamed: {from} -> {to}, no line changed{OLD_PATH_USES}"
            )),
            Some((Some(path), _, _)) => notes.push(format!("no line changed (mode only): {path}")),
            _ => {}
        }
    };
    type Files = BTreeMap<String, (Vec<(usize, usize)>, FileDiff)>;
    let flush_hunk = |h: &mut Option<Hunk>, cur: &Option<(String, bool)>, map: &mut Files| {
        if let Some(mut h) = h.take()
            && let Some((file, deleted)) = cur
            && !deleted
            && let Some((ranges, _)) = map.get_mut(file)
        {
            h.close_deletion(Some(ranges));
            if !h.recorded {
                push_range(ranges, h.fallback);
            }
        }
    };

    let mut lines = diff.lines();
    while let Some(raw_line) = lines.next() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        // `---`, `+++`, `@@` in a row start a new file even when the hunk counts promised more
        // lines; without this the header would be swallowed as removed/added lines.
        let starts_file = line.starts_with("--- ") && {
            let mut ahead = lines.clone();
            ahead.next().is_some_and(|l| l.starts_with("+++ "))
                && ahead.next().is_some_and(|l| l.starts_with("@@ "))
        };

        if let Some(ref mut h) = hunk {
            if line.starts_with("diff --git ") || starts_file {
                flush_hunk(&mut hunk, &cur_file, &mut files);
            } else {
                let op = line.chars().next().unwrap_or(' ');
                let entry = cur_file
                    .as_ref()
                    .and_then(|(f, d)| Some((f.as_str(), *d, files.get_mut(f)?)));
                let (key, deleted, ranges, body) = match entry {
                    Some((key, deleted, (ranges, fd))) => {
                        (Some(key), deleted, Some(ranges), fd.hunks.last_mut())
                    }
                    None => (None, false, None, None),
                };
                // An empty line is blank context whose trailing space was stripped.
                let text = line.get(1..).unwrap_or("");
                if let Some((_, _, body)) = body.filter(|_| in_code && op != '\\')
                    && matches!(op, ' ' | '-' | '+')
                {
                    body.push(op);
                    body.push_str(text);
                    body.push('\n');
                }
                match op {
                    '+' => {
                        let ln = h.new_line.max(1);
                        h.deleting = false;
                        if let Some(ranges) = ranges.filter(|_| !deleted) {
                            push_range(ranges, (ln, ln));
                            h.recorded = true;
                        }
                        if let Some(key) = key {
                            keep_line(&mut kept, &mut kept_count, key, "+", (ln, ln), text);
                        }
                        h.new_line += 1;
                        h.new_rem = h.new_rem.saturating_sub(1);
                    }
                    '-' => {
                        h.deleting = true;
                        if let Some(key) = key {
                            let at = (h.old_line, h.new_line.max(1));
                            keep_line(&mut kept, &mut kept_count, key, "-", at, text);
                        }
                        h.old_line += 1;
                        h.old_rem = h.old_rem.saturating_sub(1);
                    }
                    ' ' => {
                        h.close_deletion(ranges.filter(|_| !deleted));
                        h.new_line += 1;
                        h.old_line += 1;
                        h.old_rem = h.old_rem.saturating_sub(1);
                        h.new_rem = h.new_rem.saturating_sub(1);
                    }
                    '\\' => continue,
                    _ => flush_hunk(&mut hunk, &cur_file, &mut files),
                }
                if let Some(ref mut h) = hunk {
                    // Done: a hunk of context lines alone changed nothing.
                    if h.old_rem == 0 && h.new_rem == 0 {
                        let file = cur_file.as_ref().filter(|(_, deleted)| !deleted);
                        h.close_deletion(file.and_then(|(f, _)| Some(&mut files.get_mut(f)?.0)));
                        hunk = None;
                    }
                    continue;
                }
            }
        }

        if let Some(rest) = line.strip_prefix("diff --git ") {
            flush_hunk(&mut hunk, &cur_file, &mut files);
            close_bare(&mut bare, &mut notes);
            git_no_prefix = !git_header_has_prefixes(rest);
            strip = !git_no_prefix;
            pending_old = parse_git_diff_old_path(rest, strip);
            bare = Some((None, None, None));
        } else if let Some((mode, ..)) = bare.as_mut()
            && (line.starts_with("old mode ") || line.starts_with("new mode "))
        {
            mode.clone_from(&pending_old);
        } else if let Some((_, from, to)) = bare.as_mut()
            && let Some((slot, raw)) = line
                .strip_prefix("rename from ")
                .map(|r| (from, r))
                .or_else(|| line.strip_prefix("rename to ").map(|r| (to, r)))
        {
            *slot = normalize_diff_header_path(raw, false);
            cur_file = None;
        } else if let Some(raw_old) = line.strip_prefix("--- ") {
            flush_hunk(&mut hunk, &cur_file, &mut files);
            if let Some((_, Some(from), Some(to))) = bare.take() {
                notes.push(format!("renamed: {from} -> {to}{OLD_PATH_USES}"));
            }
            // Both sides spelled alike (`--no-prefix`, Subversion): a leading `b/` is a directory.
            let same = lines
                .clone()
                .next()
                .and_then(|l| l.strip_prefix("+++ "))
                .is_some_and(|new| header_path_part(new) == header_path_part(raw_old));
            strip = !(git_no_prefix || same);
            pending_old = normalize_diff_header_path(raw_old, strip);
        } else if let Some(raw_new) = line.strip_prefix("+++ ") {
            flush_hunk(&mut hunk, &cur_file, &mut files);
            let new = normalize_diff_header_path(raw_new, strip);
            let deleted = new.is_none();
            cur_file = new.or_else(|| pending_old.clone()).map(|path| {
                in_code = is_code_path(Path::new(&path));
                let (_, fd) = files.entry(path.clone()).or_default();
                fd.old_path = pending_old.clone().filter(|o| *o != path);
                (path, deleted)
            });
            if let Some((old, true)) = &cur_file
                && seen_deleted.insert(old.clone())
            {
                notes.push(format!("deleted file skipped: {old}"));
                deleted_files.push(old.clone());
            }
        } else if line.starts_with("@@ ")
            && let Some((old_s, old_c, new_s, new_c)) = parse_hunk_header(line)
        {
            // An empty side (`+N,0`, as `-U0` writes) names the line *before* the hunk.
            let before = |s: usize, c: usize| if c == 0 { s } else { s.saturating_sub(1) };
            let start = before(new_s, new_c) + 1;
            if let Some((file, _)) = &cur_file
                && let Some((_, fd)) = files.get_mut(file)
                && in_code
            {
                fd.hunks
                    .push((before(old_s, old_c), before(new_s, new_c), String::new()));
            }
            hunk = Some(Hunk {
                new_line: start,
                old_line: before(old_s, old_c) + 1,
                old_rem: old_c,
                new_rem: new_c,
                fallback: (start, start.saturating_add(new_c.saturating_sub(1))),
                recorded: false,
                deleting: false,
            });
        }
    }
    flush_hunk(&mut hunk, &cur_file, &mut files);
    close_bare(&mut bare, &mut notes);
    if kept_count > MAX_KEPT_LINES {
        notes.push(format!(
            "changed lines past the first {MAX_KEPT_LINES} of the diff are not shown"
        ));
    }

    let mut inputs: Vec<ImpactInput> = Vec::new();
    let mut details: BTreeMap<String, FileDiff> = BTreeMap::new();
    for (path, (ranges, fd)) in files {
        if seen_deleted.contains(&path) {
            details.insert(path, fd);
        } else if ranges.is_empty() {
            notes.push(format!("file without line hunks skipped: {path}"));
        } else {
            details.insert(path.clone(), fd);
            inputs.push(ImpactInput::File {
                path,
                ranges: Some(merge_ranges(ranges)),
            });
        }
    }
    if !details.is_empty() {
        inputs.push(ImpactInput::Diff(Box::new(DiffDetail {
            files: details,
            lines: kept,
            deleted: deleted_files,
        })));
    }
    (inputs, notes)
}

fn parse_git_diff_old_path(rest: &str, strip: bool) -> Option<String> {
    let first = rest.split_whitespace().next()?;
    normalize_diff_header_path(first, strip)
}

/// Undoes git's C-style quoting (`core.quotePath`): `\303\251` is the UTF-8 bytes of one letter.
fn unquote_git_path(quoted: &str) -> String {
    let mut out = Vec::with_capacity(quoted.len());
    let mut bytes = quoted.bytes().peekable();
    while let Some(b) = bytes.next() {
        if b != b'\\' {
            out.push(b);
            continue;
        }
        match bytes.next() {
            Some(b't') => out.push(b'\t'),
            Some(b'n') => out.push(b'\n'),
            Some(b'r') => out.push(b'\r'),
            Some(d @ b'0'..=b'7') => {
                let mut value = u32::from(d - b'0');
                for _ in 0..2 {
                    if let Some(n) = bytes.next_if(|n| (b'0'..=b'7').contains(n)) {
                        value = value * 8 + u32::from(n - b'0');
                    }
                }
                out.push(value as u8);
            }
            Some(other) => out.push(other),
            None => out.push(b'\\'),
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// `strip` drops git's one-character side prefix (`a/`, `b/`, or the `mnemonicPrefix` ones).
pub(super) fn normalize_diff_header_path(raw: &str, strip: bool) -> Option<String> {
    const PREFIXES: &[&str] = &["a/", "b/", "i/", "w/", "c/", "o/", "1/", "2/"];
    let mut s = raw.trim();
    if let Some((path, label)) = s.split_once('\t') {
        // Subversion marks a path that is absent on this side `(nonexistent)`.
        if label.trim() == "(nonexistent)" {
            return None;
        }
        s = path.trim();
    }
    let unquoted;
    if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
        unquoted = unquote_git_path(&s[1..s.len() - 1]);
        s = &unquoted;
    }
    if s == "/dev/null" || s.is_empty() {
        return None;
    }
    if strip && let Some(stripped) = PREFIXES.iter().find_map(|p| s.strip_prefix(p)) {
        s = stripped;
    } else if let Some(stripped) = s.strip_prefix("./") {
        s = stripped;
    }
    let norm = if cfg!(windows) {
        s.replace('\\', "/")
    } else {
        s.to_string()
    };
    (!norm.is_empty()).then_some(norm)
}

/// Old start, old count, new start and new count.
fn parse_hunk_header(line: &str) -> Option<(usize, usize, usize, usize)> {
    let rest = line.strip_prefix("@@ ")?;
    let end_idx = rest.find(" @@")?;
    let header = &rest[..end_idx];
    let (mut old_start, mut old_count) = (1usize, 1usize);
    let mut new_spec: Option<&str> = None;
    for part in header.split_whitespace() {
        if let Some(o) = part.strip_prefix('-') {
            let (s, c) = o.split_once(',').unwrap_or((o, "1"));
            old_start = s.parse().unwrap_or(1);
            old_count = c.parse().unwrap_or(1);
        } else if let Some(n) = part.strip_prefix('+') {
            new_spec = Some(n);
        }
    }
    let new_spec = new_spec?;
    let (new_start, new_count) = match new_spec.split_once(',') {
        Some((s, c)) => (s.parse().ok()?, c.parse().ok()?),
        None => (new_spec.parse().ok()?, 1usize),
    };
    Some((old_start, old_count, new_start, new_count))
}

/// Byte offset in `text`, a definition, where its body opens: `{` (`brace`), `=`, `=>` or `;`
/// outside brackets, strings and comments; Python's `:` (`colon`); the line end (`eol`: Ruby,
/// Lua, Elixir, VB). `None`: it is all declaration.
pub(super) fn body_opener(text: &str, colon: bool, eol: bool, brace: bool) -> Option<usize> {
    let b = text.as_bytes();
    let skip_to = |from: usize, pat: &str| text.get(from..)?.find(pat).map(|n| from + n);
    let (mut depth, mut line_start, mut i) = (0usize, 0usize, 0usize);
    while let Some(&c) = b.get(i) {
        let next = b.get(i + 1).copied().unwrap_or(0);
        let prev = i
            .checked_sub(1)
            .and_then(|j| b.get(j))
            .copied()
            .unwrap_or(0);
        match c {
            // A string, or a char literal (`'x'`, `'\n'`; a lone `'` is a Rust lifetime).
            b'"' | b'`' | b'\'' if c != b'\'' || next == b'\\' || b.get(i + 2) == Some(&b'\'') => {
                let mut j = i + 1;
                while let Some(&q) = b.get(j)
                    && q != c
                {
                    j += if q == b'\\' { 2 } else { 1 };
                }
                i = j + 1;
                continue;
            }
            b'/' if next == b'/' => {
                i = skip_to(i, "\n").unwrap_or(b.len());
                continue;
            }
            b'/' if next == b'*' => {
                i = skip_to(i + 2, "*/").map_or(b.len(), |e| e + 2);
                continue;
            }
            // `# note`; `#[attr]` is code.
            b'#' if colon || eol || next == b' ' => {
                i = skip_to(i, "\n").unwrap_or(b.len());
                continue;
            }
            b'(' | b'[' | b'<' => depth += 1,
            b'{' if depth > 0 || !brace => depth += 1,
            b'{' | b';' if depth == 0 => return Some(i),
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b'>' if prev != b'-' && prev != b'=' => depth = depth.saturating_sub(1),
            b':' if colon && depth == 0 => return Some(i),
            b'=' if depth == 0 && next != b'=' && !b"=!<>+-*/%&|^:?".contains(&prev) => {
                if next == b'>' {
                    return Some(i);
                }
                // `f = (a) => ..`, `f = function (a)`: the parameters still follow.
                let rest = text
                    .get(i + 1..)
                    .and_then(|r| r.lines().next())
                    .unwrap_or("");
                let rest = rest.trim_start();
                if !(rest.contains("=>")
                    || rest.starts_with("function")
                    || rest.starts_with("async"))
                {
                    return Some(i);
                }
            }
            b'\n' if eol && depth == 0 => {
                // Attribute and decorator lines (`<Obsolete>`, `@doc`) precede the header; VB's
                // ` _` continues it on the next line.
                let line = text.get(line_start..i).unwrap_or("").trim();
                if !(line.is_empty()
                    || line.starts_with('<')
                    || line.starts_with('@')
                    || line == "_"
                    || line.ends_with(" _")
                    || line.ends_with("\t_"))
                {
                    return Some(i);
                }
            }
            _ => {}
        }
        if c == b'\n' {
            line_start = i + 1;
        }
        i += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The inputs without the `Diff` detail, which tests of their own check.
    fn targets(diff: &str) -> (Vec<ImpactInput>, Vec<String>) {
        let (mut inputs, notes) = parse_unified_diff(diff);
        inputs.retain(|i| !matches!(i, ImpactInput::Diff(_)));
        (inputs, notes)
    }

    fn detail(diff: &str) -> DiffDetail {
        parse_unified_diff(diff)
            .0
            .into_iter()
            .find_map(|i| match i {
                ImpactInput::Diff(d) => Some(*d),
                _ => None,
            })
            .expect("diff detail")
    }

    #[test]
    fn parse_unified_diff_tracks_hunk_lines_without_context_bleed() {
        let diff = "\
diff --git a/src/foo.rs b/src/foo.rs
index 1111111..2222222 100644
--- a/src/foo.rs
+++ b/src/foo.rs
@@ -10,7 +10,8 @@ fn untouched_before() {
     let a = 1;
     let b = 2;
     let c = 3;
+    let added = 4;
-    let removed = 5;
     let d = 6;
     let e = 7;
 }
diff --git a/src/old.rs b/src/old.rs
deleted file mode 100644
--- a/src/old.rs
+++ /dev/null
@@ -1,2 +0,0 @@
-fn gone() {}
";
        let (inputs, notes) = targets(diff);
        assert_eq!(
            inputs,
            vec![ImpactInput::File {
                path: "src/foo.rs".to_string(),
                ranges: Some(vec![(13, 13)]),
            }]
        );
        assert_eq!(notes, vec!["deleted file skipped: src/old.rs"]);
        // The deleted file's definitions come from its old text: its callers break.
        let d = detail(diff);
        assert_eq!(d.deleted, ["src/old.rs"]);
        let file = &d.files["src/old.rs"];
        let old = old_side("src/old.rs", file, None).expect("matches");
        let gone = compare_file("src/old.rs", &old, None);
        let names: Vec<&str> = gone.gone.iter().map(|g| g.entry.qname.as_str()).collect();
        assert_eq!(names, ["gone"]);
    }

    #[test]
    fn parse_unified_diff_handles_dash_lines_inside_hunk() {
        let diff = "\
--- a/a.rs
+++ b/a.rs
@@ -5,3 +5,2 @@
 keep()
--- comment_removed()
 keep2()
";
        let (inputs, notes) = targets(diff);
        assert!(notes.is_empty());
        assert_eq!(
            inputs,
            vec![ImpactInput::File {
                path: "a.rs".to_string(),
                ranges: Some(vec![(6, 5)]),
            }]
        );
    }

    #[test]
    fn diff_paths_are_unquoted_and_side_prefixes_stripped() {
        let paths = |diff: &str| -> Vec<String> {
            parse_unified_diff(diff)
                .0
                .into_iter()
                .filter_map(|i| match i {
                    ImpactInput::File { path, .. } => Some(path),
                    _ => None,
                })
                .collect()
        };
        let one = "@@ -1 +1 @@\n-a\n+b\n";
        for (header, want) in [
            (
                "diff --git \"a/\\303\\251.rs\" \"b/\\303\\251.rs\"\n--- \"a/\\303\\251.rs\"\n+++ \"b/\\303\\251.rs\"\n",
                "\u{e9}.rs",
            ),
            ("diff --git i/x.rs w/x.rs\n--- i/x.rs\n+++ w/x.rs\n", "x.rs"),
            (
                "diff --git b/my f.rs b/my f.rs\n--- b/my f.rs\n+++ b/my f.rs\n",
                "b/my f.rs",
            ),
            (
                "diff --git b/x.rs b/x.rs\n--- /dev/null\n+++ b/x.rs\n",
                "b/x.rs",
            ),
            (
                "diff --git c/x.rs c/y.rs\n--- c/x.rs\n+++ c/y.rs\n",
                "c/y.rs",
            ),
        ] {
            assert_eq!(paths(&format!("{header}{one}")), [want], "{header}");
        }
    }

    #[test]
    fn deletions_are_places_between_lines() {
        let ranges = |diff: &str| targets(diff).0;
        let file = |path: &str, r: (usize, usize)| ImpactInput::File {
            path: path.to_string(),
            ranges: Some(vec![r]),
        };
        assert_eq!(
            ranges("--- a/x.rs\n+++ b/x.rs\n@@ -1,3 +1,2 @@\n a\n-fn gone() {}\n b\n"),
            [file("x.rs", (2, 1))]
        );
        // `-U0`: `+1,0` is the line before the deletion.
        assert_eq!(
            ranges("--- a/x.rs\n+++ b/x.rs\n@@ -2 +1,0 @@\n-    x();\n"),
            [file("x.rs", (2, 1))]
        );
        assert_eq!(
            ranges("--- a/R.md\n+++ b/R.md\n@@ -1 +1 @@\n-The class beta is.\n+x\n"),
            [file("R.md", (1, 1))]
        );
    }

    #[test]
    fn old_text_is_rebuilt_only_from_a_matching_diff() {
        let d = detail(
            "--- a/a.py\n+++ b/a.py\n@@ -1,3 +1,3 @@\n a = 1\n-b = 2\n+b = 3\n c = 4\n@@ -9 +8,0 @@\n-z = 0\n",
        );
        let file = &d.files["a.py"];
        let now = "a = 1\r\nb = 3\r\nc = 4\r\n5\n6\n7\n8\n9\n";
        let rb = file.rebuild(now).expect("matches");
        assert_eq!(rb.text, "a = 1\nb = 2\nc = 4\n5\n6\n7\n8\n9\nz = 0\n");
        assert_eq!(rb.removed, [(2, 2), (9, 9)]);
        assert_eq!(rb.added, [2]);
        assert!(file.rebuild("a = 1\nb = 4\nc = 4\n").is_none());
        assert!(file.rebuild("a = 1\nb = 3\n").is_none());
    }

    #[test]
    fn changed_lines_keep_their_side_line() {
        let d = detail(
            "--- a/A.java\r\n+++ b/A.java\r\n@@ -10,6 +20,5 @@ class A {\r\n     int a() {\r\n-        return 1;\r\n+        return 2;\r\n     }\r\n-    void gone() {\r\n-\r\n-    }\r\n     int b;\r\n",
        );
        let got: Vec<(&str, usize, usize, &str)> = d.lines["A.java"]
            .iter()
            .map(|l| (l.change.op, l.change.line, l.at, l.change.text.as_str()))
            .collect();
        assert_eq!(
            got,
            [
                ("-", 11, 21, "return 1;"),
                ("+", 21, 21, "return 2;"),
                ("-", 13, 23, "void gone() {"),
                // The blank line shows nothing.
                ("-", 15, 23, "}"),
            ]
        );
        // `-U0`: the deletion sits before the line after it; a deleted file's lines are kept.
        let d = detail(
            "--- a/x.rs\n+++ b/x.rs\n@@ -4 +3,0 @@\n-    x();\n--- a/old.rs\n+++ /dev/null\n@@ -1,3 +0,0 @@\n-use a;\n-fn gone() {\n-}\n",
        );
        assert_eq!(d.lines["x.rs"][0].at, 4);
        assert_eq!(d.lines["x.rs"][0].change.line, 4);
        let old: Vec<usize> = d.lines["old.rs"].iter().map(|l| l.change.line).collect();
        assert_eq!(old, [1, 2, 3]);
    }

    /// Each file is one hunk body of ` `, `-`, `+` lines. Returns how every changed definition
    /// of the new files changed, by name in line order (overloads repeat a name), and what the
    /// old files lost.
    fn changes(files: &[(&str, &str)]) -> (Vec<(String, &'static str)>, Vec<String>) {
        let mut diff = String::new();
        for (path, body) in files {
            let old = body.lines().filter(|l| !l.starts_with('+')).count();
            let new = body.lines().filter(|l| !l.starts_with('-')).count();
            let (o, n) = (usize::from(old > 0), usize::from(new > 0));
            diff += &format!("--- a/{path}\n+++ b/{path}\n@@ -{o},{old} +{n},{new} @@\n{body}");
        }
        let detail = detail(&diff);
        let mut all = Vec::new();
        let mut parsed = Vec::new();
        for (path, body) in files {
            let src: String = body
                .lines()
                .filter(|l| !l.starts_with('-'))
                .map(|l| format!("{}\n", l.get(1..).unwrap_or("")))
                .collect();
            let facts = crate::lang::parse_file(Path::new(path), src.as_bytes()).expect("parsed");
            let file = &detail.files[*path];
            let rb = file.rebuild(&src).expect("matches");
            let old = crate::lang::parse_file(Path::new(path), rb.text.as_bytes()).expect("old");
            all.push(compare_file(path, &(rb, old), Some((&src, &facts))));
            parsed.push(facts);
        }
        pair_across(&mut all, &mut Vec::new());
        let mut out = Vec::new();
        let mut gone = Vec::new();
        for (c, facts) in all.iter().zip(&parsed) {
            let mut found: Vec<(usize, String, &'static str)> = (c.labels.iter())
                .map(|(at, l)| {
                    let (line, name) = match *at {
                        At::Sym(i) => {
                            let s = &facts.symbols[i];
                            (s.span.start_line, s.qualified_name())
                        }
                        At::Type(t) => {
                            (facts.types[t].span.start_line, facts.types[t].name.clone())
                        }
                        At::Field(t, f) => {
                            let (t, f) = (&facts.types[t], &facts.types[t].fields[f]);
                            (f.span.start_line, format!("{}.{}", t.name, f.name))
                        }
                    };
                    (line, name, l.kind.as_str())
                })
                .collect();
            found.sort();
            out.extend(found.into_iter().map(|(_, n, k)| (n, k)));
            gone.extend(c.gone.iter().map(|g| g.entry.qname.clone()));
        }
        (out, gone)
    }

    fn kinds_of<'a>(all: &'a [(String, &'static str)], name: &str) -> Vec<&'a str> {
        all.iter()
            .filter(|(n, _)| n == name)
            .map(|(_, k)| *k)
            .collect()
    }

    #[test]
    fn diff_tells_added_signature_and_body_changes_apart() {
        let (py, _) = changes(&[(
            "m.py",
            " import os
+
+def fresh(a):
+    return a
+
-def one(x): return x
+def one(x): return x + 1
-def two(x): return x
+def two(x, y): return x

 def multi(
-    a,
+    a: int,
     b,
 ):
-    pass
+    return 1

 def lost(
     a,
-    c,
 ):
     pass

 def commented(
+    # why
     a,
 ):
-    pass
+    return 0

 class K:
-  def m(self):
-      return 1
+    def m(self):
+        return 1
",
        )]);
        let k = |n: &str| kinds_of(&py, n);
        assert_eq!(k("fresh"), ["added"], "{py:?}");
        // A one-liner whose body alone changed.
        assert_eq!(k("one"), ["body"], "{py:?}");
        assert_eq!(k("two"), ["signature"], "{py:?}");
        // Parameters on lines of their own: changed, or dropped with nothing put back.
        assert_eq!(k("multi"), ["signature"], "{py:?}");
        assert_eq!(k("lost"), ["signature"], "{py:?}");
        // A comment between parameters, a re-indented method: no declaration changed.
        assert_eq!(k("commented"), ["body"], "{py:?}");
        assert_eq!(k("K.m"), ["body"], "{py:?}");
        assert!(k("K").is_empty(), "{py:?}");

        let (java, gone) = changes(&[(
            "Svc.java",
            " public class Svc {
-    private int timeout = 30;
+    private int timeout = 60;
-    private int retries;
+    private long retries;
     void run(int a) {
-        a++;
+        a--;
     }
-    void run(String s) {
+    void run(String s, int n) {
     }
-    @GetMapping(\"/a\")
+    @GetMapping(\"/b\")
     void get() {
     }
+    void added(int x) {
+        x++;
+    }
-    int one() { return 1; }
+    int one() { return 2; }
     void multi(int a,
+               // why
                int b) {
     }
-    void gone() {
-    }
     void after() {
     }
-    @Deprecated
     void undeprecated() {
     }
-    @SuppressWarnings(\"unchecked\")
     void unsuppressed() {
     }
+    @SuppressWarnings({\"a\", \"b\"})
     void suppressed() {
     }
 }
",
        )]);
        let k = |n: &str| kinds_of(&java, n);
        // Overloads are paired by their parameters.
        assert_eq!(k("Svc.run"), ["body", "signature"], "{java:?}");
        assert_eq!(k("Svc.get"), ["signature"], "{java:?}");
        assert_eq!(k("Svc.added"), ["added"], "{java:?}");
        assert_eq!(k("Svc.one"), ["body"], "{java:?}");
        assert_eq!(k("Svc.multi"), ["body"], "{java:?}");
        assert_eq!(k("Svc.timeout"), ["body"], "{java:?}");
        assert_eq!(k("Svc.retries"), ["signature"], "{java:?}");
        // A method deleted above another is no change of it; a deleted annotation is.
        assert!(k("Svc.after").is_empty(), "{java:?}");
        assert_eq!(gone, ["Svc.gone"]);
        assert_eq!(k("Svc.undeprecated"), ["signature"], "{java:?}");
        // A lint suppression is no contract change.
        assert_eq!(k("Svc.unsuppressed"), ["body"], "{java:?}");
        assert_eq!(k("Svc.suppressed"), ["body"], "{java:?}");
        // Its members changed, the class itself did not.
        assert!(k("Svc").is_empty(), "{java:?}");
        for line in [
            "#[allow(dead_code)]",
            "#[expect(clippy::too_many_arguments, reason = \"x (y)\")]",
            "@Suppress(\"UNUSED\")",
            "@file:Suppress(\"UNUSED\")",
            "[SuppressMessage(\"Style\", \"IDE1006\")]",
            "[System.Diagnostics.CodeAnalysis.SuppressMessage(\"a\", \"b\")]",
            "#pragma warning disable CS0618",
        ] {
            assert!(is_suppression(line), "{line}");
        }
        for line in [
            "#[derive(Debug)]",
            "#[allow(dead_code)] pub x: u8,",
            "@Deprecated",
            "@SuppressWarnings(\"x\") @Inject()",
            "[Obsolete(\"x\")]",
        ] {
            assert!(!is_suppression(line), "{line}");
        }

        // Moved to another module unchanged: the old one is removed, the copy moved.
        let (moved, gone) = changes(&[
            ("old.py", "-def moved(a):\n-    return a\n keep = 1\n"),
            (
                "new.py",
                "+def moved(a):\n+    return a\n+\n+def brand_new(a):\n+    return a\n",
            ),
        ]);
        assert_eq!(kinds_of(&moved, "moved"), ["moved"], "{moved:?}");
        assert_eq!(kinds_of(&moved, "brand_new"), ["added"], "{moved:?}");
        assert_eq!(gone, ["moved"]);
        // Within a module (a C# partial class), with an edit: no removal.
        let (moved, gone) = changes(&[
            (
                "A.cs",
                " partial class Cart {\n-    int Total(int q) { return q; }\n }\n",
            ),
            (
                "B.cs",
                " partial class Cart {\n+    int Total(int q) { return q + 1; }\n }\n",
            ),
        ]);
        assert_eq!(kinds_of(&moved, "Cart.Total"), ["body"], "{moved:?}");
        assert!(gone.is_empty(), "{gone:?}");

        let (ts, _) = changes(&[(
            "a.ts",
            "-export const f = (a: number) => a;
+export const f = (a: number, b = 1) => a;
-export const g = (a: number) => a;
+export const g = (a: number) => a + 1;
 export interface Opts {
-  level: number;
+  level: string;
-  verbose: boolean;
+  verbose: boolean; // shown
 }
",
        )]);
        let k = |n: &str| kinds_of(&ts, n);
        assert_eq!(k("f"), ["signature"], "{ts:?}");
        assert_eq!(k("g"), ["body"], "{ts:?}");
        assert_eq!(k("Opts.level"), ["signature"], "{ts:?}");
    }

    #[test]
    fn body_opener_finds_where_the_declaration_ends() {
        fn head(t: &str, colon: bool, brace: bool) -> &str {
            &t[..body_opener(t, colon, false, brace).unwrap_or(t.len())]
        }
        assert_eq!(
            head("fn f<'a>(x: &'a str) -> &'a str { x }", false, true),
            "fn f<'a>(x: &'a str) -> &'a str "
        );
        assert_eq!(
            head("def f(a={}, b=':') -> int: return 1", true, true),
            "def f(a={}, b=':') -> int"
        );
        assert_eq!(
            head("@Get(\"/{id}\") // {x}\nint get(int a) {", false, true),
            "@Get(\"/{id}\") // {x}\nint get(int a) "
        );
        assert_eq!(
            head("class X<T = string> extends Y {", false, true),
            "class X<T = string> extends Y "
        );
        assert_eq!(
            head("public int X { get; set; } = 5;", false, false),
            "public int X { get; set; } "
        );
        assert_eq!(
            head("const f = async (a) => {", false, true),
            "const f = async (a) "
        );
        assert_eq!(
            head("fun calc(a: Int): Int = a + 1", false, true),
            "fun calc(a: Int): Int "
        );
        assert_eq!(head("x: int = 5", false, false), "x: int ");
        assert_eq!(
            body_opener("Timeout time.Duration `json:\"t\"`", false, false, false),
            None
        );
        assert_eq!(
            body_opener("def run(a)\n  a + 1\nend", false, true, true),
            Some(10)
        );
    }
}
