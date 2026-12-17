//! Unified diff parsing and how a diff changed each definition: added, signature or body.

use super::*;
use crate::ir::fold_case;
use overloads::{Contract, DeclChange, compare_decls};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DiffDetail {
    /// By the path of the `File` input.
    pub(super) files: BTreeMap<String, FileDiff>,
    /// Every removed code line, whitespace collapsed: a `+` line equal to one was moved or
    /// re-indented, not changed.
    removed_lines: BTreeSet<String>,
    /// Names defined on removed lines anywhere in the diff: one added again was moved.
    removed_defs: BTreeSet<String>,
    /// The same, case folded (`fold_case`), for VB, Pascal and SQL names.
    removed_defs_folded: HashSet<String>,
    /// Changed lines in diff order by the path of the `File` input (a deleted file's by its old
    /// path): what each target shows of its change.
    pub(super) lines: BTreeMap<String, Vec<DiffLine>>,
    /// Qualified names of the definitions on removed lines, which `DiffLine::def` indexes.
    pub(super) defs: Vec<String>,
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
    /// For a removed line: the definition an earlier line of its run of `-` lines declared.
    pub(super) def: Option<usize>,
}

const OLD_PATH_USES: &str = " (uses by its old path, such as imports, are not traced)";

/// Changed lines kept for the targets: past this a huge diff costs no more memory.
const MAX_KEPT_LINES: usize = 100_000;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct FileDiff {
    /// New-file lines `+` lines hold, sorted and merged once parsed.
    added: Vec<(usize, usize)>,
    /// New-file lines where more code was removed than put back (a dropped parameter or
    /// annotation leaves no `+` line to look at); true when only plain lines were deleted there.
    /// Sorted once parsed.
    lost: Vec<(usize, bool)>,
    /// Words on this file's removed lines: a name among them existed before. In a file whose
    /// language ignores case, also case folded.
    removed_words: BTreeSet<String>,
    /// This file's removed code lines, `\0` before each run of them: the old declarations.
    removed_text: String,
    /// Each run of `removed_text`: the new-file line it sat before and where its text starts.
    runs: Vec<(usize, usize)>,
}

impl FileDiff {
    pub(super) fn removed_text(&self) -> &str {
        &self.removed_text
    }

    /// Each run of removed code lines and the new-file line it sat before.
    pub(super) fn removed_runs(&self) -> impl Iterator<Item = (usize, &str)> {
        self.runs.iter().map(|&(at, start)| {
            let rest = self.removed_text.get(start..).unwrap_or("");
            (at, rest.split('\0').next().unwrap_or(""))
        })
    }

    fn is_added(&self, l: usize) -> bool {
        let i = self.added.partition_point(|&(a, _)| a <= l);
        i > 0 && self.added[i - 1].1 >= l
    }

    /// The new-file lines `first..=last` of `head` as they read before: added lines dropped,
    /// removed runs put back where they sat. A run right above `first` belonged to it when it
    /// replaced that line or held an annotation.
    fn old_head(&self, head: &str, first: usize, last: usize) -> String {
        let run = |k: usize| {
            let start = self.runs.get(k).map_or(0, |r| r.1);
            let end = self.removed_text[start..]
                .find('\0')
                .map_or(self.removed_text.len(), |e| start + e);
            &self.removed_text[start..end]
        };
        let from = self.runs.partition_point(|&(at, _)| at < first);
        let mut out = String::with_capacity(head.len());
        let mut k = from;
        for (l, line) in (first..=last).zip(head.split('\n')) {
            while let Some(&(at, _)) = self.runs.get(k)
                && at <= l
            {
                let text = run(k);
                let own = l > first
                    || self.is_added(first)
                    || text
                        .lines()
                        .any(|t| t.trim_start().starts_with(['@', '[', '<', '#']));
                if own {
                    out.push_str(text);
                }
                k += 1;
            }
            if !self.is_added(l) {
                out.push_str(line);
                out.push('\n');
            }
        }
        out
    }

    /// The `lost` entries on lines `first..=last`.
    fn lost_in(&self, first: usize, last: usize) -> &[(usize, bool)] {
        let lo = self.lost.partition_point(|&(l, _)| l < first);
        let hi = self.lost.partition_point(|&(l, _)| l <= last);
        self.lost.get(lo..hi).unwrap_or(&[])
    }
}

struct HunkState {
    cur_line: usize,
    old_line: usize,
    /// The definition the open run of `-` lines declared last (`DiffDetail::defs`).
    def: Option<usize>,
    old_rem: usize,
    new_rem: usize,
    header_fallback: (usize, usize),
    recorded_any: bool,
    /// An open run of `-` lines; true once one of them defines something.
    deletion: Option<bool>,
    /// Code lines the open run of `-`/`+` lines removed and added, its first `+` line, and
    /// whether a removed code line was no annotation (`@x`, `#[x]`, `[X]`).
    block: (usize, usize, Option<usize>, bool),
    /// Types declared on the hunk header and its context or removed lines, with their indent:
    /// the owner of a C-style method one level deeper.
    owners: Vec<(String, String)>,
}

type FileAcc = (Vec<(usize, usize)>, FileDiff);

impl HunkState {
    /// The type a method indented `indent` belongs to: the last type declared one indentation
    /// level shallower. A deeper gap means a nested type the diff does not show.
    fn owner_of(&self, indent: &str) -> Option<&str> {
        let (outer, name) = self
            .owners
            .iter()
            .rev()
            .find(|(i, _)| i.len() < indent.len())?;
        let step = indent.strip_prefix(outer.as_str())?;
        matches!(step, "\t" | "  " | "    ").then_some(name.as_str())
    }

    /// A run of `-` lines that no `+` line replaced leaves only a place in the new file. A deleted
    /// definition must not mark its neighbour, so it becomes the inverted range `(cur, cur - 1)`,
    /// which only a span holding both surrounding lines overlaps.
    fn close_deletion(&mut self, file: Option<&mut FileAcc>) {
        let deletion = self.deletion.take();
        let (removed, added, first_added, plain) = std::mem::take(&mut self.block);
        let Some((ranges, diff)) = file else {
            return;
        };
        let ln = self.cur_line.max(1);
        if let Some(has_def) = deletion {
            push_range(ranges, (ln, if has_def { ln - 1 } else { ln }));
            self.recorded_any = true;
        }
        // A deleted definition is a `removed` target of its own, not a change of its neighbour.
        if removed > added && deletion != Some(true) {
            // Plain lines deleted right above a definition were its neighbour, not part of it.
            diff.lost
                .push((first_added.unwrap_or(ln), first_added.is_none() && plain));
        }
    }
}

/// False for blank, comment-only and lint-suppression lines of a file in `lang`: changing those
/// changes no declaration.
fn is_code_line(line: &str, lang: Option<LangId>) -> bool {
    let t = line.trim();
    !t.is_empty() && !is_comment(t, lang) && !is_suppression(t)
}

/// A trimmed line that starts a comment in `lang`: `--i;` is C code and `#include` a directive,
/// while `-- x` is SQL's comment and `#x` Python's.
fn is_comment(t: &str, lang: Option<LangId>) -> bool {
    use LangId::*;
    let starts = |ps: &[&str]| ps.iter().any(|p| t.starts_with(p));
    // A block comment's ` * text`, `*/`; `*x = 5;` dereferences.
    let block = || starts(&["//", "/*", "* ", "*\t", "*/"]) || t == "*";
    match lang {
        Some(VisualBasic) => {
            t.starts_with('\'')
                || t.get(..4).is_some_and(|w| w.eq_ignore_ascii_case("rem "))
                || t.eq_ignore_ascii_case("rem")
        }
        // `{$IFDEF X}` and `(*$R+*)` are compiler directives.
        Some(Pascal) => starts(&["//", "{", "(*"]) && !starts(&["{$", "(*$"]),
        Some(Sql) => starts(&["--"]) || block(),
        Some(Lua) => t.starts_with("--"),
        Some(Python | Ruby | Bash | Elixir | Yaml | Toml) => t.starts_with('#'),
        Some(Properties) => starts(&["#", "!"]),
        Some(Html | Xml | Markdown) => t.starts_with("<!--"),
        // PHP 8 attributes are `#[..]`.
        Some(Php) => block() || (t.starts_with('#') && !t.starts_with("#[")),
        // C-like: `#` starts a directive or an attribute.
        Some(_) => block(),
        None => {
            starts(&["//", "/*", "*", "--"])
                // `# note` is a comment; `#[attr]`, `#!`, `#define` are code.
                || t.strip_prefix('#').is_some_and(|r| {
                    !r.starts_with(|c: char| c == '[' || c == '!' || c.is_ascii_alphabetic())
                })
        }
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

/// Words of `line` that are no member access (`x.name`, `p->name`): using a name through some
/// receiver does not declare it.
fn own_words(line: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut start: Option<usize> = None;
    for (i, c) in line
        .char_indices()
        .chain(std::iter::once((line.len(), ' ')))
    {
        if c.is_alphanumeric() || c == '_' {
            start.get_or_insert(i);
        } else if let Some(s) = start.take() {
            let before = line[..s].trim_end();
            if !(before.ends_with('.') || before.ends_with("->")) {
                words.push(line[s..i].to_string());
            }
        }
    }
    words
}

/// `ranges` without added blank or comment lines and deletions of nothing else: those sit
/// between a type's members but change no type.
pub(super) fn code_ranges(
    ranges: &[(usize, usize)],
    src: &str,
    file: &FileDiff,
    lang: LangId,
) -> Vec<(usize, usize)> {
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    for &(a, b) in ranges {
        if b < a {
            out.push((a, b));
            continue;
        }
        for l in a..=b {
            let keep = if file.is_added(l) {
                l.checked_sub(1)
                    .and_then(|i| lines.get(i))
                    .is_some_and(|t| is_code_line(t, Some(lang)))
            } else {
                !file.lost_in(l, l).is_empty()
            };
            if keep {
                push_range(&mut out, (l, l));
            }
        }
    }
    out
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

pub fn parse_unified_diff(diff: &str) -> (Vec<ImpactInput>, Vec<String>) {
    let mut file_ranges: BTreeMap<String, FileAcc> = BTreeMap::new();
    let mut removed_lines: BTreeSet<String> = BTreeSet::new();
    let mut notes: Vec<String> = Vec::new();
    let mut seen_deleted: HashSet<String> = HashSet::new();
    let mut deleted_files: Vec<String> = Vec::new();
    let mut removed_defs: BTreeSet<String> = BTreeSet::new();
    let mut added_defs: BTreeSet<String> = BTreeSet::new();
    // Each removed name as a target: `Cart.total` when the diff shows the owner.
    let mut removed_quals: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    // Removed from production code: a test file's deleted helpers and cases break nothing.
    let mut prod_quals: BTreeSet<String> = BTreeSet::new();
    // The current file (its old path when deleted) is production code.
    let mut prod_file = true;

    let mut pending_old: Option<String> = None;
    let mut cur_file: Option<String> = None;
    let mut hunk: Option<HunkState> = None;
    // Definitions are read from code only: prose such as "the class x is" is not one.
    let mut in_code = true;
    // The current file's language: Java, C#, C, C++, Dart and TypeScript/JavaScript methods
    // have no keyword (`public int total(int q) {`, `total(q: number) {`), comments differ.
    let mut lang: Option<LangId> = None;
    // VB, Pascal, SQL: names and keywords in any case; a name re-added in another case stays.
    let mut ci = false;
    let mut ci_removed: BTreeSet<String> = BTreeSet::new();
    let mut git_no_prefix = false;
    let mut strip = true;
    // The changed lines and the definitions their runs of `-` lines declare.
    let mut kept: BTreeMap<String, Vec<DiffLine>> = BTreeMap::new();
    let mut kept_count = 0usize;
    let mut defs: Vec<String> = Vec::new();
    // A deleted file's old path: its removed definitions show their lines.
    let mut deleted: Option<String> = None;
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

    let flush_hunk =
        |h_opt: &mut Option<HunkState>, cur: Option<&str>, map: &mut BTreeMap<String, FileAcc>| {
            if let Some(mut h) = h_opt.take()
                && let Some(file) = cur
            {
                h.close_deletion(map.get_mut(file));
                if !h.recorded_any {
                    push_range(
                        &mut map.entry(file.to_string()).or_default().0,
                        h.header_fallback,
                    );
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
                flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
            } else {
                let mut file = cur_file.as_ref().and_then(|f| file_ranges.get_mut(f));
                // An empty line is blank context whose trailing space was stripped.
                match line.chars().next().unwrap_or(' ') {
                    '+' => {
                        let ln = h.cur_line.max(1);
                        if in_code {
                            added_defs.extend(
                                defined_name(&line[1..], ci)
                                    .or_else(|| keyless_method(&line[1..], lang).map(|(_, n)| n)),
                            );
                            h.block.1 += usize::from(is_code_line(&line[1..], lang));
                        }
                        h.block.2.get_or_insert(ln);
                        // The added line stands for whatever it replaced.
                        h.deletion = None;
                        h.def = None;
                        if let Some(key) = &cur_file {
                            keep_line(&mut kept, &mut kept_count, key, "+", ln, ln, None, line);
                        }
                        if let Some((ranges, diff)) = file {
                            push_range(ranges, (ln, ln));
                            push_range(&mut diff.added, (ln, ln));
                            h.recorded_any = true;
                        }
                        h.cur_line = h.cur_line.saturating_add(1);
                        h.new_rem = h.new_rem.saturating_sub(1);
                    }
                    '-' => {
                        let text = &line[1..];
                        if in_code && let Some((_, diff)) = file.as_mut() {
                            if h.deletion.is_none() {
                                diff.removed_text.push('\0');
                                diff.runs.push((h.cur_line.max(1), diff.removed_text.len()));
                            }
                            diff.removed_text.push_str(text);
                            diff.removed_text.push('\n');
                        }
                        // Pascal's `TCart = class` has its name first.
                        let keyword = in_code
                            .then(|| defined_name(text, ci).or_else(|| declared_type(text, ci)))
                            .flatten();
                        let method = (in_code && keyword.is_none())
                            .then(|| keyless_method(text, lang))
                            .flatten();
                        *h.deletion.get_or_insert(false) |= keyword.is_some() || method.is_some();
                        let ty = in_code.then(|| declared_type(text, ci)).flatten();
                        if let Some(n) = keyword.as_ref().filter(|_| ci) {
                            ci_removed.insert(n.clone());
                        }
                        // VB and Pascal: `TCart.Total`, else the type the method sits one level in.
                        let owner = keyword
                            .as_ref()
                            .filter(|_| ci && ty.is_none())
                            .and_then(|n| {
                                dotted_owner(text, n)
                                    .or_else(|| h.owner_of(indent_of(text)).map(str::to_string))
                            });
                        if let Some(ty) = ty {
                            h.owners.push((indent_of(text).to_string(), ty));
                        }
                        if let Some(n) = &keyword {
                            let q = owner.map_or_else(|| n.clone(), |o| format!("{o}.{n}"));
                            removed_quals
                                .entry(n.clone())
                                .or_default()
                                .insert(q.clone());
                            if prod_file {
                                prod_quals.insert(q.clone());
                            }
                            h.def = Some(defs.len());
                            defs.push(q);
                        }
                        if let Some((owner, n)) = &method {
                            // `void Cart::total()`, else the type the method sits one level in.
                            let owner = owner.as_deref().or_else(|| h.owner_of(indent_of(text)));
                            let q = owner.map_or_else(|| n.clone(), |o| format!("{o}.{n}"));
                            if prod_file {
                                prod_quals.insert(q.clone());
                            }
                            removed_quals
                                .entry(n.clone())
                                .or_default()
                                .insert(q.clone());
                            h.def = Some(defs.len());
                            defs.push(q);
                        }
                        // A deleted file's lines show only under its removed definitions.
                        if let Some(key) = cur_file
                            .as_ref()
                            .or(deleted.as_ref().filter(|_| h.def.is_some()))
                        {
                            let at = h.cur_line.max(1);
                            keep_line(
                                &mut kept,
                                &mut kept_count,
                                key,
                                "-",
                                h.old_line,
                                at,
                                h.def,
                                line,
                            );
                        }
                        h.old_line = h.old_line.saturating_add(1);
                        removed_defs.extend(keyword.or(method.map(|(_, n)| n)));
                        if in_code && is_code_line(&line[1..], lang) {
                            h.block.0 += 1;
                            h.block.3 |= !line[1..].trim_start().starts_with(['@', '#', '[']);
                            removed_lines.insert(collapse_ws(&line[1..]));
                            if ci {
                                removed_lines.insert(collapse_ws(&line[1..]).to_lowercase());
                            }
                            if let Some((_, diff)) = file {
                                let words = own_words(&line[1..]);
                                if ci {
                                    diff.removed_words
                                        .extend(words.iter().map(|w| fold_case(w)));
                                }
                                diff.removed_words.extend(words);
                            }
                        }
                        h.old_rem = h.old_rem.saturating_sub(1);
                    }
                    ' ' => {
                        if in_code && let Some(ty) = declared_type(&line[1..], ci) {
                            h.owners.push((indent_of(&line[1..]).to_string(), ty));
                        }
                        h.close_deletion(file);
                        h.def = None;
                        h.cur_line = h.cur_line.saturating_add(1);
                        h.old_line = h.old_line.saturating_add(1);
                        h.old_rem = h.old_rem.saturating_sub(1);
                        h.new_rem = h.new_rem.saturating_sub(1);
                    }
                    '\\' => continue,
                    _ => {
                        flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
                    }
                }
                if let Some(ref mut h) = hunk {
                    if h.old_rem == 0 && h.new_rem == 0 {
                        h.close_deletion(cur_file.as_ref().and_then(|f| file_ranges.get_mut(f)));
                        hunk = None;
                    }
                    continue;
                }
            }
        }

        if let Some(rest) = line.strip_prefix("diff --git ") {
            flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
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
            deleted = None;
        } else if let Some(raw_old) = line.strip_prefix("--- ") {
            flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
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
            in_code = pending_old
                .as_deref()
                .is_none_or(|p| is_code_path(Path::new(p)));
            lang = pending_old.as_deref().and_then(path_lang);
            ci = lang.is_some_and(LangId::is_case_insensitive);
            prod_file = pending_old
                .as_deref()
                .is_none_or(|p| !is_non_prod_path(Path::new(p)));
        } else if let Some(raw_new) = line.strip_prefix("+++ ") {
            flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
            if let Some(path) = normalize_diff_header_path(raw_new, strip) {
                in_code = is_code_path(Path::new(&path));
                lang = path_lang(&path);
                ci = lang.is_some_and(LangId::is_case_insensitive);
                deleted = None;
                prod_file = !is_non_prod_path(Path::new(&path));
                file_ranges.entry(path.clone()).or_default();
                cur_file = Some(path);
            } else {
                deleted = pending_old.take();
                if let Some(old) = &deleted
                    && seen_deleted.insert(old.clone())
                {
                    notes.push(format!("deleted file skipped: {old}"));
                    deleted_files.push(old.clone());
                }
                cur_file = None;
            }
        } else if line.starts_with("@@ ")
            && let Some((old_s, old_c, new_s, new_c)) = parse_hunk_header(line)
        {
            // An empty new side (`+N,0`, as `-U0` writes) names the line *before* the deletion.
            let start = if new_c == 0 {
                new_s.saturating_add(1)
            } else {
                new_s.max(1)
            };
            let end = start.saturating_add(new_c.saturating_sub(1));
            hunk = Some(HunkState {
                cur_line: start,
                old_line: old_s.max(1),
                def: None,
                old_rem: old_c,
                new_rem: new_c,
                header_fallback: (start, end),
                recorded_any: false,
                deletion: None,
                block: (0, 0, None, false),
                // git's hunk header names the last unindented line above: often the class.
                owners: line
                    .splitn(3, "@@")
                    .nth(2)
                    .and_then(|l| declared_type(l, ci))
                    .map(|ty| (String::new(), ty))
                    .into_iter()
                    .collect(),
            });
        }
    }
    flush_hunk(&mut hunk, cur_file.as_deref(), &mut file_ranges);
    close_bare(&mut bare, &mut notes);
    if kept_count > MAX_KEPT_LINES {
        notes.push(format!(
            "changed lines past the first {MAX_KEPT_LINES} of the diff are not shown"
        ));
    }

    let mut files: BTreeMap<String, FileDiff> = BTreeMap::new();
    let mut inputs: Vec<ImpactInput> = file_ranges
        .into_iter()
        .filter_map(|(path, (ranges, diff))| {
            if ranges.is_empty() {
                notes.push(format!("file without line hunks skipped: {path}"));
                None
            } else {
                let mut diff = diff;
                diff.added = merge_ranges(std::mem::take(&mut diff.added));
                diff.lost.sort_unstable();
                files.insert(path.clone(), diff);
                Some(ImpactInput::File {
                    path,
                    ranges: Some(merge_ranges(ranges)),
                })
            }
        })
        .collect();
    // A name defined again (moved, signature changed) is no removal.
    let added_folded: HashSet<String> = match ci_removed.is_empty() {
        true => HashSet::new(),
        false => added_defs.iter().map(|a| fold_case(a)).collect(),
    };
    inputs.extend(
        removed_defs
            .difference(&added_defs)
            .filter(|n| !(ci_removed.contains(*n) && added_folded.contains(&fold_case(n))))
            .flat_map(|n| removed_quals.get(n).into_iter().flatten())
            .filter(|q| prod_quals.contains(*q))
            .map(|n| ImpactInput::Removed(n.clone())),
    );
    if !files.is_empty() || !deleted_files.is_empty() {
        inputs.push(ImpactInput::Diff(Box::new(DiffDetail {
            files,
            removed_lines,
            removed_defs_folded: removed_defs.iter().map(|d| fold_case(d)).collect(),
            removed_defs,
            lines: kept,
            defs,
            deleted: deleted_files,
        })));
    }
    (inputs, notes)
}

/// `TCart` of `procedure TCart.Total(`, `dbo` of `CREATE PROCEDURE dbo.Total`.
fn dotted_owner(line: &str, name: &str) -> Option<String> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    line.match_indices(name).find_map(|(at, _)| {
        let head = line[..at].trim_end_matches(['[', '"']).strip_suffix('.')?;
        let head = head.trim_end_matches([']', '"']);
        let start = head
            .char_indices()
            .rev()
            .find(|&(_, c)| !word(c))
            .map_or(0, |(i, c)| i + c.len_utf8());
        Some(head[start..].to_string()).filter(|o| !o.is_empty())
    })
}

/// Keeps a changed line (`raw`, its diff line) for the target it falls in; blank ones show
/// nothing.
#[expect(
    clippy::too_many_arguments,
    reason = "the parser's state, one call per side"
)]
fn keep_line(
    kept: &mut BTreeMap<String, Vec<DiffLine>>,
    count: &mut usize,
    key: &str,
    op: &'static str,
    line: usize,
    at: usize,
    def: Option<usize>,
    raw: &str,
) {
    let text = raw.get(1..).unwrap_or("");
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
        def,
    };
    match kept.get_mut(key) {
        Some(v) => v.push(dl),
        None => {
            kept.insert(key.to_string(), vec![dl]);
        }
    }
}

/// A method header with no keyword: C-style (`c_method`), or a TypeScript/JavaScript class
/// member (`js_method`).
fn keyless_method(line: &str, lang: Option<LangId>) -> Option<(Option<String>, String)> {
    match lang? {
        LangId::Java | LangId::CSharp | LangId::C | LangId::Cpp => c_method(line),
        LangId::Dart => c_method(line).or_else(|| dart_getter(line).map(|n| (None, n))),
        LangId::TypeScript | LangId::JavaScript => js_method(line).map(|n| (None, n)),
        _ => None,
    }
}

/// The field a removed member line declares: `private int count = 0;`, `count?: number;`,
/// `val count: Int = 0`, `pub count: i32,`, `Count int` (Go), `count = 0` (Python). `None` for
/// methods, statements, annotations, types and enum members.
pub(super) fn removed_field(line: &str, lang: LangId) -> Option<String> {
    let mut t = line.trim();
    // Rust's `pub(crate)` is no call.
    if let Some(rest) = t.strip_prefix("pub(") {
        t = rest.split_once(')')?.1;
    }
    if t.starts_with(['@', '#', '[', '/', '*', '}', '{', ')', '<']) {
        return None;
    }
    let cut = t.find(['=', ';', '{', '`']).unwrap_or(t.len());
    let (head, tail) = t.split_at(cut);
    let head = head.trim_end().trim_end_matches(',');
    if head.contains(['(', ')']) || head.starts_with("::") {
        return None;
    }
    let (names, typed) = match head.split_once(':') {
        Some((names, _)) => (names, true),
        None => (head, false),
    };
    let words: Vec<&str> = names
        .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
        .filter(|w| !w.is_empty())
        .collect();
    const NOT_FIELDS: &[&str] = &[
        "return",
        "else",
        "case",
        "default",
        "break",
        "continue",
        "throw",
        "import",
        "package",
        "use",
        "using",
        "namespace",
        "class",
        "interface",
        "struct",
        "enum",
        "record",
        "trait",
        "impl",
        "fn",
        "def",
        "fun",
        "func",
        "function",
        "type",
        "module",
        "object",
        "extends",
        "implements",
        "where",
        "get",
        "set",
        "init",
        "mod",
        "async",
        "await",
        "yield",
        "goto",
        "new",
        "delete",
        "pass",
        "raise",
        "if",
        "for",
        "while",
        "switch",
        "try",
        "catch",
        "let",
    ];
    if words.iter().any(|w| NOT_FIELDS.contains(w)) {
        return None;
    }
    let assigned = tail.starts_with('=') && !tail.starts_with("==");
    let name = match (lang, typed, words.as_slice()) {
        (_, _, []) => return None,
        (LangId::Go, false, [name, _, ..]) => *name,
        (LangId::Go, ..) => return None,
        (_, true, [.., name]) => *name,
        // An untyped one-word member is a field only when assigned: `count = 0`.
        (LangId::Python | LangId::JavaScript | LangId::TypeScript, false, [name]) if assigned => {
            *name
        }
        (_, false, [_, .., name]) => *name,
        _ => return None,
    };
    let name = name.trim_start_matches('$');
    let first = name.chars().next()?;
    (first.is_alphabetic() || first == '_').then(|| name.to_string())
}

/// Name of a Dart getter: `int get total {`, `@override String get name => _name;`.
fn dart_getter(line: &str) -> Option<String> {
    let (head, body) = line.split_at(line.find(['{', '='])?);
    if !(body.starts_with('{') || body.starts_with("=>")) {
        return None;
    }
    match head.split_whitespace().collect::<Vec<_>>().as_slice() {
        [.., "get", name]
            if name
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '$') =>
        {
            Some(name.to_string())
        }
        _ => None,
    }
}

fn indent_of(line: &str) -> &str {
    &line[..line.len() - line.trim_start().len()]
}

/// The type a line declares (`public class Cart {`, VB `Public Class Cart`, Pascal
/// `TCart = class(TObject)`), owner of the methods below it.
fn declared_type(line: &str, ci: bool) -> Option<String> {
    let is_type = |w: &str| {
        let w = if ci {
            w.to_ascii_lowercase()
        } else {
            w.to_string()
        };
        matches!(
            w.as_str(),
            "class" | "struct" | "interface" | "record" | "enum"
        ) || (ci && matches!(w.as_str(), "structure" | "module" | "object"))
    };
    if ci
        && let Some((name, kind)) = line.split_once('=')
        && let [name] = own_words(name).as_slice()
        && own_words(kind).first().is_some_and(|k| is_type(k))
    {
        return Some(name.clone());
    }
    let name = defined_name(line, ci)?;
    let words = own_words(line);
    let at = words.iter().position(|w| *w == name)?;
    words[..at].iter().any(|w| is_type(w)).then_some(name)
}

/// Owner (`Cart::` in C++) and name of the method a C-style header declares:
/// `public decimal Total(int q) {`, `static int *f(void)`, `void Cart::total() const`. A type
/// and a name precede `(` and every parameter has a type and a name, which tells a declaration
/// from a call, `return f(x);`, `new Foo(..)`, `else if (..)`, a cast, a field initialiser or a
/// local constructed in place (`Foo f(a, 2);`).
fn c_method(line: &str) -> Option<(Option<String>, String)> {
    const NOT_DECL: &[&str] = &[
        "return",
        "new",
        "else",
        "if",
        "for",
        "foreach",
        "while",
        "switch",
        "case",
        "throw",
        "catch",
        "using",
        "lock",
        "yield",
        "await",
        "do",
        "try",
        "goto",
        "sizeof",
        "typeof",
        "delete",
        "when",
        "is",
        "as",
        "in",
        "out",
        "ref",
        "params",
        "fixed",
        "checked",
        "unchecked",
        "nameof",
        "synchronized",
        "assert",
        "throws",
        "operator",
        "co_return",
    ];
    let mut rest = line.trim();
    // Annotations and attributes: `@Override`, `@Test(timeout = 1)`, `[HttpGet("x")]`.
    loop {
        if let Some(a) = rest.strip_prefix('@') {
            rest = a.trim_start_matches(|c: char| c.is_alphanumeric() || c == '_' || c == '.');
            if rest.starts_with('(') {
                rest = skip_group(rest, '(', ')')?;
            }
        } else if rest.starts_with('[') {
            rest = skip_group(rest, '[', ']')?;
        } else {
            break;
        }
        rest = rest.trim_start();
    }
    let (head, params) = rest.split_once('(')?;
    // Type arguments go first: `Map<K, List<V>> load(`, `public static <T> T of(`.
    let mut plain = String::new();
    let mut depth = 0usize;
    for c in head.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth = depth.checked_sub(1)?,
            _ if depth == 0 => plain.push(if matches!(c, '*' | '&' | '[' | ']' | '?') {
                ' '
            } else {
                c
            }),
            _ => {}
        }
    }
    let words: Vec<&str> = plain.split_whitespace().collect();
    let ident = |w: &str| {
        !w.is_empty()
            && !w.starts_with(|c: char| c.is_ascii_digit())
            && w.split("::")
                .flat_map(|p| p.split('.'))
                .all(|p| !p.is_empty() && p.chars().all(|c| c.is_alphanumeric() || c == '_'))
    };
    let (last, before) = words.split_last()?;
    if !words.iter().all(|w| ident(w)) || words.iter().any(|w| NOT_DECL.contains(w)) {
        return None;
    }
    let (owner, name) = match last.rsplit_once("::") {
        Some((o, n)) => (Some(o.rsplit("::").next().unwrap_or(o).to_string()), n),
        None if last.contains('.') => return None,
        None => (None, *last),
    };
    // `Cart::Cart(int q) {` declares with no type; `ns::init();` calls.
    let bodied = !rest.trim_end().ends_with(';');
    if before.is_empty() && !(owner.is_some() && bodied) {
        return None;
    }
    // Top-level parameters up to the closing `)`, or the line end when they continue below.
    let mut parts: Vec<&str> = Vec::new();
    let (mut start, mut depth) = (0usize, 0i32);
    let mut end = params.len();
    for (i, c) in params.char_indices() {
        match c {
            '<' | '(' | '[' | '{' => depth += 1,
            ')' if depth == 0 => {
                end = i;
                break;
            }
            '>' | ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(&params[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&params[start..end]);
    let declared = |p: &str| {
        // A default value (`int b = 2`) and annotations (`@Nullable`, `final`) aside, a
        // parameter is a type and a name: `String... args`, `const char *s`, `List<int> xs`.
        let p = p.split('=').next().unwrap_or(p);
        let mut plain = String::new();
        let mut depth = 0i32;
        for c in p.chars() {
            match c {
                '<' | '(' | '[' => depth += 1,
                '>' | ')' | ']' => depth -= 1,
                _ if depth == 0 => plain.push(if matches!(c, '*' | '&' | '?' | '.') {
                    ' '
                } else {
                    c
                }),
                _ => {}
            }
        }
        let words: Vec<&str> = plain
            .split_whitespace()
            .filter(|w| !w.starts_with('@'))
            .collect();
        words.is_empty()
            || words == ["void"]
            || (words.len() >= 2 && words.iter().all(|w| ident(w)))
    };
    let parts: Vec<&str> = parts.into_iter().map(str::trim).collect();
    if !(parts.len() == 1 && parts[0].is_empty()) && !parts.iter().all(|p| declared(p)) {
        return None;
    }
    Some((owner, name.to_string()))
}

/// Name of the TypeScript/JavaScript class member a line declares without `function`:
/// `save(x: number): void {`, `async load() {`, `get total() {`, `static of(a) {`, `#priv() {`,
/// TypeScript's body-less `save(x: number): void;`. A body (or a return type) follows its `)`,
/// unlike a call's; a callback (`it('x', () => {`) leaves its `(` open; `if (..) {` is a keyword.
fn js_method(line: &str) -> Option<String> {
    const MODIFIERS: &[&str] = &[
        "public",
        "private",
        "protected",
        "static",
        "async",
        "get",
        "set",
        "override",
        "readonly",
        "abstract",
        "declare",
        "accessor",
    ];
    const NOT_NAMES: &[&str] = &[
        "if",
        "for",
        "while",
        "switch",
        "catch",
        "with",
        "function",
        "return",
        "constructor",
        "super",
        "typeof",
        "await",
        "yield",
        "new",
        "do",
        "else",
        "try",
        "void",
        "delete",
    ];
    let mut rest = line.trim();
    // Decorators: `@Input()`, `@HostListener('click', ['$event'])`.
    while let Some(a) = rest.strip_prefix('@') {
        rest = a.trim_start_matches(|c: char| c.is_alphanumeric() || c == '_' || c == '.');
        if rest.starts_with('(') {
            rest = skip_group(rest, '(', ')')?;
        }
        rest = rest.trim_start();
    }
    let name = loop {
        // A generator's `*`, a private member's `#`.
        let body = rest.trim_start_matches(['*', '#']).trim_start();
        let end = body
            .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
            .unwrap_or(body.len());
        let (word, tail) = body.split_at(end);
        rest = tail.trim_start();
        if word.is_empty() || word.starts_with(|c: char| c.is_ascii_digit()) {
            return None;
        }
        // `get total()` is a getter, `get(key)` a method named `get`.
        if !MODIFIERS.contains(&word) || rest.starts_with(['(', '<', '?', '!']) {
            break word;
        }
    };
    if NOT_NAMES.contains(&name) {
        return None;
    }
    rest = rest.strip_prefix(['?', '!']).unwrap_or(rest).trim_start();
    if rest.starts_with('<') {
        rest = skip_group(rest, '<', '>')?.trim_start();
    }
    if !rest.starts_with('(') {
        return None;
    }
    let after = skip_group(rest, '(', ')')?.trim();
    let typed = after.starts_with(':') && (after.contains('{') || after.ends_with(';'));
    (after.starts_with('{') || typed).then(|| name.to_string())
}

/// Name a source line defines (`pub fn x`, `def x`, `class X`), whatever the language. A
/// C-style method header has no keyword: see `c_method`.
fn defined_name(line: &str, ci: bool) -> Option<String> {
    const KEYWORDS: &[&str] = &[
        "fn",
        "def",
        "function",
        "func",
        "fun",
        "class",
        "struct",
        "enum",
        "trait",
        "interface",
        "record",
        "sub",
        "proc",
        "type",
    ];
    // Only these may stand before the keyword; any other word means prose or an expression.
    const MODIFIERS: &[&str] = &[
        "pub",
        "async",
        "unsafe",
        "const",
        "static",
        "extern",
        "export",
        "default",
        "public",
        "private",
        "protected",
        "internal",
        "fileprivate",
        "abstract",
        "final",
        "sealed",
        "virtual",
        "override",
        "partial",
        "open",
        "data",
        "inline",
        "suspend",
        "declare",
        "local",
        "case",
        "implicit",
        "lazy",
        "operator",
        "tailrec",
        "infix",
        "actual",
        "expect",
        "external",
        "companion",
        "value",
        "inner",
        "annotation",
        "readonly",
        "ref",
        "new",
        "typedef",
        "template",
        "mutating",
        "nonisolated",
        "indirect",
        "Public",
        "Private",
        "Protected",
        "Friend",
        "Shared",
        "Partial",
    ];
    // VB, Pascal and SQL, compared in lower case: `Public Overloads Function`, `class procedure`,
    // `CREATE OR ALTER PROCEDURE`.
    const CI_KEYWORDS: &[&str] = &[
        "property",
        "structure",
        "module",
        "procedure",
        "constructor",
        "destructor",
        "view",
        "table",
    ];
    const CI_MODIFIERS: &[&str] = &[
        "friend",
        "shared",
        "overloads",
        "overrides",
        "overridable",
        "notoverridable",
        "mustoverride",
        "mustinherit",
        "notinheritable",
        "shadows",
        "iterator",
        "widening",
        "narrowing",
        "writeonly",
        "delegate",
        "create",
        "alter",
        "or",
    ];
    // `[dbo].[Uložit]`, VB's `[Step]`: brackets quote a name.
    let unquoted = if ci {
        line.replace(['[', ']'], "")
    } else {
        String::new()
    };
    let mut rest = if ci {
        unquoted.trim_start()
    } else {
        line.trim_start()
    };
    if ["//", "#", "*", "/*", "--", ";"]
        .iter()
        .any(|c| rest.starts_with(c))
        || (ci && rest.starts_with('\''))
    {
        return None;
    }
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let mut keyword = "";
    loop {
        rest = rest.trim_start();
        if keyword.is_empty() {
            // Annotations (`@objc`, `@Test(..)`); Java's `@interface` is itself the keyword.
            if let Some(annotation) = rest.strip_prefix('@')
                && !annotation.starts_with("interface ")
            {
                rest = annotation.trim_start_matches(|c| is_word(c) || c == '.');
                if rest.starts_with('(') {
                    rest = skip_group(rest, '(', ')')?;
                }
                continue;
            }
            rest = rest.strip_prefix('@').unwrap_or(rest);
            // VB attributes: `<Obsolete()> Public Sub X()`.
            if ci && rest.starts_with('<') {
                rest = skip_group(rest, '<', '>')?;
                continue;
            }
        } else {
            rest = rest.trim_start_matches(['*', '&']).trim_start();
            // Go receiver `func (r *T) Name`, Kotlin `fun <T> name`.
            if keyword == "func" && rest.starts_with('(') {
                rest = skip_group(rest, '(', ')')?;
                continue;
            }
            if rest.starts_with('<') {
                rest = skip_group(rest, '<', '>')?;
                continue;
            }
        }
        let end = rest.find(|c| !is_word(c)).unwrap_or(rest.len());
        let (word, tail) = rest.split_at(end);
        rest = tail;
        if word.is_empty() {
            return None;
        }
        let lower = word.to_ascii_lowercase();
        let key = if ci { lower.as_str() } else { word };
        let is_keyword = KEYWORDS.contains(&key) || (ci && CI_KEYWORDS.contains(&key));
        if is_keyword {
            keyword = word;
        } else if keyword.is_empty() {
            if !(MODIFIERS.contains(&key) || (ci && CI_MODIFIERS.contains(&key))) {
                return None;
            }
            // `pub(crate)`, `private[pkg]`, `template <..>`, `extern "system"`.
            if rest.starts_with('(') {
                rest = skip_group(rest, '(', ')')?;
            } else if rest.starts_with('[') {
                rest = skip_group(rest, '[', ']')?;
            } else if word == "template" && rest.trim_start().starts_with('<') {
                rest = skip_group(rest.trim_start(), '<', '>')?;
            } else if word == "extern"
                && let Some(abi) = rest.trim_start().strip_prefix('"')
            {
                rest = abi.split_once('"')?.1;
            }
        } else if let Some(member) = rest.strip_prefix('.') {
            // `def self.name`, `fun Type.name`: the last segment is the name.
            rest = member;
        } else {
            return (!word.starts_with(|c: char| c.is_ascii_digit())).then(|| word.to_string());
        }
    }
}

/// What follows the bracketed group `s` starts with; `None` if it does not close on this line.
fn skip_group(s: &str, open: char, close: char) -> Option<&str> {
    let mut depth = 0usize;
    for (i, c) in s.char_indices() {
        if c == open {
            depth += 1;
        } else if c == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return s.get(i + c.len_utf8()..);
            }
        }
    }
    None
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

/// How a diff changed the definition `name` at `span` of `src`: declared on added lines that no
/// removed line names ("added"), changed up to where its body opens ("signature"), or only after
/// ("body"). In doubt it says "signature": a missed contract change costs a reviewer more than a
/// false alarm. `member`: a field or variable, whose `{` belongs to its type or accessor list;
/// `whole`: the whole span is declaration (type aliases, enums).
#[expect(
    clippy::too_many_arguments,
    reason = "one call site, a closure over the file"
)]
pub(super) fn change_kind(
    name: &str,
    span: &Span,
    src: &str,
    lang: LangId,
    member: bool,
    whole: bool,
    file: &FileDiff,
    diff: &DiffDetail,
) -> (&'static str, Option<Box<Contract>>) {
    let text = src.get(span.start_byte..span.end_byte).unwrap_or("");
    let colon = lang == LangId::Python && !member;
    let eol = !member
        && matches!(
            lang,
            LangId::Ruby | LangId::Lua | LangId::Elixir | LangId::VisualBasic
        );
    let opener = if whole {
        None
    } else {
        body_opener(text, colon, eol, !member)
    };
    let head_len = opener.unwrap_or(text.len());
    let (first, last) = (
        span.start_line,
        span.start_line + text.get(..head_len).unwrap_or("").matches('\n').count(),
    );
    let added = |l: usize| file.is_added(l);
    // VB, Pascal, SQL: a name or line that only changed case is the same.
    let ci = lang.is_case_insensitive();
    let folded = fold_case(name);
    let had_def =
        diff.removed_defs.contains(name) || (ci && diff.removed_defs_folded.contains(&folded));
    let had_word =
        file.removed_words.contains(name) || (ci && file.removed_words.contains(&folded));
    let flat = |l: &str| {
        let l = collapse_ws(l);
        if ci { l.to_lowercase() } else { l }
    };
    if (first..=last).all(added) && !had_def && !had_word {
        return ("added", None);
    }
    let line_start = src
        .get(..span.start_byte)
        .and_then(|s| s.rfind('\n'))
        .map_or(0, |i| i + 1);
    let head = src
        .get(line_start..span.start_byte + head_len)
        .unwrap_or("");
    // A changed declaration against its old text: callers its change cannot break are told
    // apart per call; one only re-laid out is a body change.
    let signature = || {
        let old = file.old_head(head, first, last);
        let old = match whole {
            true => old.as_str(),
            false => {
                let cut = body_opener(&old, colon, eol, !member).unwrap_or(old.len());
                old.get(..cut).unwrap_or(&old)
            }
        };
        match compare_decls(old, head, name, lang) {
            DeclChange::Same => ("body", None),
            DeclChange::Calls(c) => ("signature", Some(c)),
            DeclChange::Breaks => ("signature", None),
        }
    };
    if file
        .lost_in(first, last)
        .iter()
        .any(|&(l, plain)| !(plain && l == first))
    {
        return signature();
    }
    let opens = opener
        .and_then(|o| text.get(o..))
        .and_then(|t| t.chars().next());
    let lines = src.get(line_start..).unwrap_or("").lines();
    for ((full, part), l) in lines.zip(head.split('\n')).zip(first..) {
        // Equal to a removed line: moved or re-indented.
        if !added(l) || !is_code_line(full, Some(lang)) || diff.removed_lines.contains(&flat(full))
        {
            continue;
        }
        // A one-line definition: only what precedes its body is declaration.
        if l == last
            && let Some(open) = opens
        {
            let part = flat(part);
            if part.is_empty()
                || diff
                    .removed_lines
                    .range(part.clone()..)
                    .take_while(|r| r.starts_with(&part))
                    .any(|r| r[part.len()..].trim_start().starts_with(open))
            {
                continue;
            }
        }
        return signature();
    }
    ("body", None)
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
            vec![
                ImpactInput::File {
                    path: "src/foo.rs".to_string(),
                    ranges: Some(vec![(13, 14)]),
                },
                // The deleted file's definitions are traced by name: its callers break.
                ImpactInput::Removed("gone".to_string()),
            ]
        );
        assert_eq!(notes, vec!["deleted file skipped: src/old.rs"]);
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
                ranges: Some(vec![(6, 6)]),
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
    fn deleted_definitions_do_not_mark_neighbours_and_prose_defines_nothing() {
        let ranges = |diff: &str| targets(diff).0;
        let file = |path: &str, r: (usize, usize)| ImpactInput::File {
            path: path.to_string(),
            ranges: Some(vec![r]),
        };
        assert_eq!(
            ranges("--- a/x.rs\n+++ b/x.rs\n@@ -1,3 +1,2 @@\n a\n-fn gone() {}\n b\n"),
            [
                file("x.rs", (2, 1)),
                ImpactInput::Removed("gone".to_string())
            ]
        );
        // `-U0`: `+1,0` is the line before the deletion.
        assert_eq!(
            ranges("--- a/x.rs\n+++ b/x.rs\n@@ -2 +1,0 @@\n-    x();\n"),
            [file("x.rs", (2, 2))]
        );
        assert_eq!(
            ranges("--- a/R.md\n+++ b/R.md\n@@ -1 +1 @@\n-The class beta is.\n+x\n"),
            [file("R.md", (1, 1))]
        );
        for (line, name) in [
            ("pub(crate) async fn a() {", Some("a")),
            ("func (r *T) Run() error {", Some("Run")),
            ("enum class Color {", Some("Color")),
            ("def self.build", Some("build")),
            ("app.get('/', function(req, res) {", None),
            ("self.fun = make()", None),
            ("The class beta is the entry point.", None),
            ("@objc func tapped() {", Some("tapped")),
            ("@Test(timeout = 1) fun slow() {", Some("slow")),
            ("public @interface Ann {", Some("Ann")),
            ("mutating func push() {", Some("push")),
            ("pub extern \"C-unwind\" fn cb() {", Some("cb")),
            (
                "template <typename T = vector<int>> class Vec {",
                Some("Vec"),
            ),
            ("private[pkg] def run() = {", Some("run")),
            ("function &ref() {", Some("ref")),
            ("@property", None),
        ] {
            assert_eq!(defined_name(line, false).as_deref(), name, "{line}");
        }
    }

    /// Each file is one hunk body of ` `, `-`, `+` lines. Returns how every definition of the
    /// new files changed, by name in line order (overloads repeat a name).
    fn changes(files: &[(&str, &str)]) -> Vec<(String, &'static str)> {
        let mut diff = String::new();
        for (path, body) in files {
            let old = body.lines().filter(|l| !l.starts_with('+')).count();
            let new = body.lines().filter(|l| !l.starts_with('-')).count();
            diff += &format!("--- a/{path}\n+++ b/{path}\n@@ -1,{old} +1,{new} @@\n{body}");
        }
        let (inputs, _) = parse_unified_diff(&diff);
        let detail = inputs
            .iter()
            .find_map(|i| match i {
                ImpactInput::Diff(d) => Some(d),
                _ => None,
            })
            .expect("diff detail");
        let mut out = Vec::new();
        for (path, body) in files {
            let src: String = body
                .lines()
                .filter(|l| !l.starts_with('-'))
                .map(|l| format!("{}\n", l.get(1..).unwrap_or("")))
                .collect();
            let facts = crate::lang::parse_file(Path::new(path), src.as_bytes()).expect("parsed");
            let file = &detail.files[*path];
            let kind = |name: &str, span: &Span, member: bool, whole: bool| {
                change_kind(name, span, &src, facts.lang, member, whole, file, detail).0
            };
            let mut found: Vec<(usize, String, &'static str)> = Vec::new();
            for s in facts.symbols.iter().filter(|s| !is_synthetic(s)) {
                let member = s.kind == SymbolKind::Variable;
                let k = kind(&s.name, &s.span, member, false);
                found.push((s.span.start_line, symbol_qualified_name(s), k));
            }
            for t in &facts.types {
                let whole = matches!(t.kind, TypeKind::TypeAlias | TypeKind::Enum);
                found.push((
                    t.span.start_line,
                    t.name.clone(),
                    kind(&t.name, &t.span, false, whole),
                ));
                for f in &t.fields {
                    let k = kind(&f.name, &f.span, true, false);
                    found.push((f.span.start_line, format!("{}.{}", t.name, f.name), k));
                }
            }
            found.sort();
            out.extend(found.into_iter().map(|(_, n, k)| (n, k)));
        }
        out
    }

    fn kinds_of<'a>(all: &'a [(String, &'static str)], name: &str) -> Vec<&'a str> {
        all.iter()
            .filter(|(n, _)| n == name)
            .map(|(_, k)| *k)
            .collect()
    }

    #[test]
    fn c_method_tells_headers_from_statements() {
        for line in [
            "    public void pay(int amount) {",
            "    @Override public String toString() {",
            "    [HttpGet] public async Task<IActionResult> Get(int id)",
            "    static int Count(this IEnumerable<int> xs, int n = 2)",
            "    void clear();",
            "void Cart::clear() {",
        ] {
            assert!(c_method(line).is_some(), "{line}");
        }
        assert_eq!(
            c_method("int Cart::total(int a) const {"),
            Some((Some("Cart".to_string()), "total".to_string()))
        );
        for line in [
            "        foo(x);",
            "        return foo(x);",
            "        new Widget(a, 4);",
            "        throw new Error(msg);",
            "        } else if (other(a)) {",
            "        if (check(a)) {",
            "        while (next(it)) {",
            "        Foo f(a, 2);",
            "        int total = compute(a, 3);",
            "    private int total = compute(a, b);",
            "        return (int) cast(a);",
            "        await Save(x);",
            "        x = a.b(c);",
            "        Foo.bar(x);",
        ] {
            assert!(c_method(line).is_none(), "{line}");
        }
    }

    #[test]
    fn comment_lines_depend_on_the_language() {
        use LangId::*;
        for (line, lang) in [
            ("' note", VisualBasic),
            ("REM note", VisualBasic),
            ("{ note }", Pascal),
            ("(* note *)", Pascal),
            ("// note", Pascal),
            ("-- note", Sql),
            ("-- note", Lua),
            ("#note", Python),
            ("* continues a block comment", Java),
            ("*/", CSharp),
            ("# note", Php),
        ] {
            assert!(!is_code_line(line, Some(lang)), "{lang:?} {line}");
        }
        for (line, lang) in [
            ("*x = 5;", Rust),
            ("*p++;", C),
            ("--i;", C),
            ("--count;", Java),
            ("#include <stdio.h>", C),
            ("#if DEBUG", CSharp),
            ("#[derive(Debug)]", Rust),
            ("#[Route('/x')]", Php),
            ("{$IFDEF DEBUG}", Pascal),
            ("Remove(x)", VisualBasic),
            ("SELECT 1 -- note", Sql),
            ("#count = 0;", TypeScript),
        ] {
            assert!(is_code_line(line, Some(lang)), "{lang:?} {line}");
        }
        // A comment between parameters changes no signature.
        for (path, body) in [
            (
                "m.py",
                " def run(a,\n+        #note\n         b):\n     return 1\n",
            ),
            (
                "Svc.vb",
                " Public Class Svc\n     Public Sub Run(\n+        ' note\n         a As Integer)\n         Work()\n     End Sub\n End Class\n",
            ),
        ] {
            let all = changes(&[(path, body)]);
            assert!(all.iter().any(|(_, k)| *k == "body"), "{path}: {all:?}");
            assert!(
                !all.iter().any(|(_, k)| *k == "signature"),
                "{path}: {all:?}"
            );
        }
    }

    #[test]
    fn keyless_methods_of_typescript_and_dart_are_definitions() {
        let ts = Some(LangId::TypeScript);
        for (line, name) in [
            ("  save(x: number): void {", "save"),
            ("  async load() {", "load"),
            ("  get total() {", "total"),
            ("  get(key: string) {", "get"),
            ("  static of(a, b) {", "of"),
            ("  #priv() {", "priv"),
            ("  *items() {", "items"),
            (
                "  @HostListener('click', ['$event']) onClick(e) {",
                "onClick",
            ),
            (
                "  private async fetch<T>(url: string): Promise<T> {",
                "fetch",
            ),
            ("  save(x: number): void;", "save"),
            ("  find?(id: number): Item;", "find"),
        ] {
            assert_eq!(
                keyless_method(line, ts).map(|(_, n)| n).as_deref(),
                Some(name),
                "{line}"
            );
        }
        for line in [
            "    save(x);",
            "    this.save(x);",
            "    if (ready(x)) {",
            "    } else if (x) {",
            "    for (const x of xs) {",
            "    switch (kind) {",
            "    } catch (e) {",
            "    while (next()) {",
            "describe('cart', () => {",
            "  it('adds', async () => {",
            "  beforeEach(() => {",
            "  it('adds', () => {});",
            "    onClick: () => {",
            "    handler: function (e) {",
            "    items.forEach((x) => {",
            "    async (x) => {",
            "  constructor(private a: A) {",
            "  static {",
            "  private readonly count = 0;",
            "    return (x) {",
        ] {
            assert_eq!(keyless_method(line, ts), None, "{line}");
        }
        let dart = Some(LangId::Dart);
        for line in ["  int get total {", "  @override String get name => _name;"] {
            assert!(keyless_method(line, dart).is_some(), "{line}");
        }
        assert_eq!(keyless_method("  final x = map.get(key);", dart), None);
        // Removed with its owner, so its callers are traced; a signature change is no removal.
        let (inputs, _) = targets(
            "--- a/cart.ts\n+++ b/cart.ts\n@@ -1,8 +1,5 @@\n export class Cart {\n-  save(x: number): void {\n-    this.items.push(x);\n-  }\n-  load(a) {\n+  load(a, b) {\n     return a;\n   }\n }\n",
        );
        assert!(
            inputs.contains(&ImpactInput::Removed("Cart.save".to_string())),
            "{inputs:?}"
        );
        assert!(
            !inputs
                .iter()
                .any(|i| matches!(i, ImpactInput::Removed(n) if n.ends_with("load")))
        );
    }

    #[test]
    fn changed_lines_keep_their_side_line_and_definition() {
        let detail = |diff: &str| {
            parse_unified_diff(diff)
                .0
                .into_iter()
                .find_map(|i| match i {
                    ImpactInput::Diff(d) => Some(*d),
                    _ => None,
                })
                .expect("diff detail")
        };
        let d = detail(
            "--- a/A.java\r\n+++ b/A.java\r\n@@ -10,6 +20,5 @@ class A {\r\n     int a() {\r\n-        return 1;\r\n+        return 2;\r\n     }\r\n-    void gone() {\r\n-\r\n-    }\r\n     int b;\r\n",
        );
        let got: Vec<(&str, usize, usize, Option<&str>, &str)> = d.lines["A.java"]
            .iter()
            .map(|l| {
                let def = l.def.map(|k| d.defs[k].as_str());
                (
                    l.change.op,
                    l.change.line,
                    l.at,
                    def,
                    l.change.text.as_str(),
                )
            })
            .collect();
        assert_eq!(
            got,
            [
                ("-", 11, 21, None, "return 1;"),
                ("+", 21, 21, None, "return 2;"),
                ("-", 13, 23, Some("A.gone"), "void gone() {"),
                // The blank line shows nothing; the run still belongs to `gone`.
                ("-", 15, 23, Some("A.gone"), "}"),
            ]
        );
        // `-U0`: the deletion sits before the line after it; a deleted file's lines are kept
        // only under its definitions.
        let d = detail(
            "--- a/x.rs\n+++ b/x.rs\n@@ -4 +3,0 @@\n-    x();\n--- a/old.rs\n+++ /dev/null\n@@ -1,3 +0,0 @@\n-use a;\n-fn gone() {\n-}\n",
        );
        assert_eq!(d.lines["x.rs"][0].at, 4);
        assert_eq!(d.lines["x.rs"][0].change.line, 4);
        let old: Vec<usize> = d.lines["old.rs"].iter().map(|l| l.change.line).collect();
        assert_eq!(old, [2, 3]);
    }

    #[test]
    fn diff_tells_added_signature_and_body_changes_apart() {
        let py = changes(&[(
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

        let java = changes(&[(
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
        // Overloads are told apart by where each is declared.
        assert_eq!(k("Svc.run"), ["body", "signature"], "{java:?}");
        assert_eq!(k("Svc.get"), ["signature"], "{java:?}");
        assert_eq!(k("Svc.added"), ["added"], "{java:?}");
        assert_eq!(k("Svc.one"), ["body"], "{java:?}");
        assert_eq!(k("Svc.multi"), ["body"], "{java:?}");
        assert_eq!(k("Svc.timeout"), ["body"], "{java:?}");
        assert_eq!(k("Svc.retries"), ["signature"], "{java:?}");
        // A method deleted above another is no change of it (Java defs are not traced by name);
        // a deleted annotation is.
        assert_eq!(k("Svc.after"), ["body"], "{java:?}");
        assert_eq!(k("Svc.undeprecated"), ["signature"], "{java:?}");
        // A lint suppression is no contract change.
        assert_eq!(k("Svc.unsuppressed"), ["body"], "{java:?}");
        assert_eq!(k("Svc.suppressed"), ["body"], "{java:?}");
        for line in [
            "#[allow(dead_code)]",
            "#[expect(clippy::too_many_arguments, reason = \"x (y)\")]",
            "@Suppress(\"UNUSED\")",
            "@file:Suppress(\"UNUSED\")",
            "[SuppressMessage(\"Style\", \"IDE1006\")]",
            "[System.Diagnostics.CodeAnalysis.SuppressMessage(\"a\", \"b\")]",
            "#pragma warning disable CS0618",
        ] {
            assert!(!is_code_line(line, None), "{line}");
        }
        for line in [
            "#[derive(Debug)]",
            "#[allow(dead_code)] pub x: u8,",
            "@Deprecated",
            "@SuppressWarnings(\"x\") @Inject()",
            "[Obsolete(\"x\")]",
            "@allow(\"admin\")",
        ] {
            assert!(is_code_line(line, None), "{line}");
        }

        // Moved to another file unchanged: neither added nor a new signature.
        let moved = changes(&[
            ("old.py", "-def moved(a):\n-    return a\n keep = 1\n"),
            (
                "new.py",
                "+def moved(a):\n+    return a\n+\n+def brand_new(a):\n+    return a\n",
            ),
        ]);
        assert_eq!(kinds_of(&moved, "moved"), ["body"], "{moved:?}");
        assert_eq!(kinds_of(&moved, "brand_new"), ["added"], "{moved:?}");

        let ts = changes(&[(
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
