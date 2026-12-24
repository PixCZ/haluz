//! The text answer of `impact`: risk first, each fact once, and every cut says how much it left
//! out. Entries are grouped by file: the path once, then `line name` entries.

use std::collections::HashSet;
use std::fmt::Write as _;

use crate::resolve::{short_name, write_located};

use super::{
    CallerRef, Change, FOCUS_LINES, FOCUS_TOTAL, ImpactResult, MAX_CHANGED_TESTS_SHOWN,
    MAX_IMPACT_TARGETS, TARGET_CAP_NOTE, TargetImpact, TestRef,
};

/// Past this many targets, each lists fewer transitive callers and tests.
const FEW_TARGETS: usize = 3;
/// Transitive callers (and tests) listed per target when many targets share the answer.
const MANY_TARGETS_LISTED: usize = 6;
/// The same for a body change among many targets.
const BODY_LISTED: usize = 4;
const SNIPPET_CHARS: usize = 120;
const MAX_OMITTED_NAMES: usize = 100;
const MAX_OTHER_FILES: usize = 10;

/// How much of a target is listed.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Detail {
    /// A removed or re-declared definition, or a target asked for by name: one caller per line.
    Full,
    /// A body change among others: callers were written against the same declaration, one line
    /// per file.
    Body,
    /// A new definition: its own line, direct callers and the calls it makes.
    Added,
}

/// Items grouped by file, files in order of first appearance.
fn by_file<'a, T>(
    items: impl IntoIterator<Item = &'a T>,
    path: impl Fn(&'a T) -> &'a str,
) -> Vec<(&'a str, Vec<&'a T>)> {
    let mut groups: Vec<(&str, Vec<&T>)> = Vec::new();
    for it in items {
        let p = path(it);
        match groups.iter_mut().find(|(g, _)| *g == p) {
            Some((_, v)) => v.push(it),
            None => groups.push((p, vec![it])),
        }
    }
    groups
}

/// A run of a file's entries: the tag they share (`[hierarchy] `), their shared suffix (`via`),
/// and each entry's line and text.
type Run = (String, String, Vec<(usize, String)>);

/// Entries on their way to a line, each with its place, text and tag, under what they share.
type Tagged<T> = Vec<(String, Vec<(T, String, String)>)>;

/// The tag every one of several entries carries, to be said once before them, and the entries
/// without it; else no tag and each entry with its own.
fn shared_tag<T>(entries: Vec<(T, String, String)>) -> (String, Vec<(T, String)>) {
    let first = entries.first().map_or("", |e| e.2.as_str());
    let shared = entries.len() > 1 && !first.is_empty() && entries.iter().all(|e| e.2 == first);
    let tag = match shared {
        true => format!("{} ", first.trim_start()),
        false => String::new(),
    };
    let join = |(at, name, tag): (T, String, String)| match shared {
        true => (at, name),
        false => (at, name + &tag),
    };
    (tag, entries.into_iter().map(join).collect())
}

/// One line for a file: `- path:line text` for a lone entry, else `- path: l1 t1, l2, l3 t2`;
/// each run of entries starts with its shared tag and ends with its shared suffix, runs split
/// by `;`.
fn file_line(out: &mut String, path: &str, runs: Vec<Run>, end: &str) {
    let lone = matches!(runs.as_slice(), [(_, _, e)] if e.len() == 1);
    let parts: Vec<String> = runs
        .into_iter()
        .map(|(tag, suffix, entries)| {
            // Consecutive entries with the same text share it: `55, 56 `run``.
            let mut merged: Vec<(Vec<String>, String)> = Vec::new();
            for (line, text) in entries {
                match merged.last_mut() {
                    Some((lines, t)) if *t == text => lines.push(line.to_string()),
                    _ => merged.push((vec![line.to_string()], text)),
                }
            }
            let items: Vec<String> = merged
                .into_iter()
                .map(|(lines, t)| format!("{} {t}", lines.join(", ")))
                .collect();
            format!("{tag}{}{suffix}", items.join(", "))
        })
        .collect();
    let sep = if lone { ":" } else { ": " };
    let _ = writeln!(out, "- {path}{sep}{}{end}", parts.join("; "));
}

/// ` [probable: reason]` unless exact.
fn caller_tags(c: &CallerRef, reason: bool) -> String {
    match (c.confidence, reason && !c.reason.is_empty()) {
        ("exact", _) => String::new(),
        (conf, true) => format!(" [{conf}: {}]", c.reason),
        (conf, false) => format!(" [{conf}]"),
    }
}

pub(super) fn trim_snippet(s: &str) -> String {
    let s = s.trim();
    match s.char_indices().nth(SNIPPET_CHARS) {
        Some((at, _)) => format!("{}...", &s[..at]),
        None => s.to_string(),
    }
}

fn more(out: &mut String, n: usize, what: &str) {
    if n > 0 {
        let _ = writeln!(out, "- ... {n} more {what}");
    }
}

impl ImpactResult {
    pub fn format_text(&self) -> String {
        self.format_text_with_options(true)
    }

    pub fn format_text_with_options(&self, include_source: bool) -> String {
        let mut out = String::new();
        let target_label = if self.targets.len() == 1 {
            self.targets[0].target.clone()
        } else if !self.changed_files.is_empty() {
            format!("{} file(s)", self.changed_files.len())
        } else {
            format!("{} target(s)", self.total_targets)
        };
        let depth_desc = match self.requested_depth {
            Some(req) => format!("depth={}, clamped from {req}", self.depth),
            None => format!("depth={}", self.depth),
        };
        let _ = writeln!(
            out,
            "# Impact: {target_label} ({}, {depth_desc}) — blast radius: {}",
            self.mode, self.blast_radius
        );
        let mut kinds: Vec<(&str, usize)> = Vec::new();
        for c in self.targets.iter().filter_map(|t| t.change) {
            match kinds.iter_mut().find(|(k, _)| *k == c) {
                Some((_, n)) => *n += 1,
                None => kinds.push((c, 1)),
            }
        }
        kinds.sort_by_key(|(k, _)| super::change_rank(Change::parse(k)));
        let kinds = match kinds.is_empty() {
            true => String::new(),
            false => format!(
                " ({})",
                kinds
                    .iter()
                    .map(|(k, n)| format!("{n} {k}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        };
        let _ = writeln!(
            out,
            "- Targets: {}{kinds} | Direct callers: {} | Transitive callers: {} | Tests: {} | Outside diff: {} | No nearby tests: {}",
            self.total_targets,
            self.total_direct_callers,
            self.total_transitive_callers,
            self.total_tests,
            self.outside_diff_callers,
            self.targets_without_nearby_tests.len()
        );
        if !self.omitted.is_empty() {
            let risky = self.omitted.iter().filter(|o| o.risky).count();
            let _ = writeln!(
                out,
                "- {} more target(s) past the cap of {MAX_IMPACT_TARGETS} are named at the end; {}",
                self.omitted.len(),
                match risky {
                    0 => "every removed or re-declared one is analyzed here".to_string(),
                    n => format!("{n} removed or re-declared one(s) among them, named first"),
                }
            );
        }
        if self.unused_targets > 0 {
            let _ = writeln!(
                out,
                "- {} removed or moved definition(s) without any use left are named in the notes ({} analyzed + {} past the cap + {} noted = {} target(s))",
                self.unused_targets,
                self.total_targets,
                self.omitted.len(),
                self.unused_targets,
                self.total_targets + self.omitted.len() + self.unused_targets
            );
        }

        let few = self.targets.len() <= FEW_TARGETS;
        let snippets = include_source && self.targets.len() == 1;
        // Callers in the changed files: few, so marking them costs less than marking the rest.
        let in_change = match (self.changed_files.is_empty(), self.mode) {
            (true, _) => None,
            (false, "diff") => Some(" (in diff)"),
            (false, _) => Some(" (in target file)"),
        };
        let mut shown_files: HashSet<&str> = HashSet::new();
        for t in &self.targets {
            let detail = match t.change.and_then(Change::parse) {
                Some(Change::Added) => Detail::Added,
                Some(Change::Body | Change::Moved) if self.targets.len() > 1 => Detail::Body,
                _ => Detail::Full,
            };
            self.write_target(
                &mut out,
                t,
                detail,
                few,
                snippets,
                include_source,
                in_change,
                &mut shown_files,
            );
        }

        if !self.changed_tests.is_empty() {
            let _ = writeln!(out, "\n## Changed Tests");
            // A diff touching many test files would otherwise dominate the whole report.
            let shown =
                &self.changed_tests[..self.changed_tests.len().min(MAX_CHANGED_TESTS_SHOWN)];
            for (path, tests) in by_file(shown, |ct| ct.path.as_str()) {
                let entries = tests
                    .iter()
                    .map(|ct| (ct.start_line, format!("`{}`", short_name(&ct.name, path))))
                    .collect();
                file_line(
                    &mut out,
                    path,
                    vec![(String::new(), String::new(), entries)],
                    "",
                );
            }
            more(
                &mut out,
                self.changed_tests.len() - shown.len(),
                "changed test(s)",
            );
        }

        // Files with callers that no list above shows: past a cap, or outside the target.
        let others: Vec<_> = self
            .affected_files
            .iter()
            .filter(|f| self.changed_files.is_empty() || f.outside_diff)
            .filter(|f| !shown_files.contains(f.path.as_str()))
            .collect();
        if !others.is_empty() {
            let _ = writeln!(out, "\n## Other Affected Files");
            for f in others.iter().take(MAX_OTHER_FILES) {
                let _ = writeln!(out, "- {} ({} caller(s))", f.path, f.callers);
            }
            more(
                &mut out,
                others.len().saturating_sub(MAX_OTHER_FILES),
                "file(s)",
            );
        }

        if !self.omitted.is_empty() {
            // An inline diff cannot be repeated with names after it: only a saved one can.
            let ask = match (&self.focus, self.mode) {
                (Some(q), _) => format!("ask `{}`", self.ask(q, "<name> ...")),
                (None, "diff") => {
                    "save the diff to a file and ask `impact diff:FILE <name> ...`".to_string()
                }
                (None, _) => match self.cli {
                    Some(_) => format!("ask `{}`", self.ask("haluz impact", "<name> ...")),
                    None => "ask `impact <name> ...`".to_string(),
                },
            };
            let _ = writeln!(
                out,
                "\n## Omitted Targets ({ask}, up to {MAX_IMPACT_TARGETS} per query)"
            );
            let named = &self.omitted[..self.omitted.len().min(MAX_OMITTED_NAMES)];
            // The removed and re-declared ones first: the riskiest changes.
            let (risky, rest): (Vec<_>, Vec<_>) = named.iter().partition(|o| o.risky);
            for (group, ts) in [(" (removed or re-declared)", risky), ("", rest)] {
                for (path, ts) in by_file(ts, |o| o.path.as_deref().unwrap_or("(no file)")) {
                    let names: Vec<&str> = ts.iter().map(|o| o.name.as_str()).collect();
                    let _ = writeln!(out, "- {path}{group}: {}", names.join(" "));
                }
            }
            more(
                &mut out,
                self.omitted.len() - named.len(),
                "omitted target(s)",
            );
        }

        let notes: Vec<&String> = self
            .notes
            .iter()
            // The section above names every omitted target.
            .filter(|n| self.omitted.is_empty() || !n.starts_with(TARGET_CAP_NOTE))
            .collect();
        if !notes.is_empty() {
            let _ = writeln!(out, "\n## Notes");
            for n in notes {
                let _ = writeln!(out, "- {n}");
            }
        }
        out
    }

    /// `base` asking for `names` the way this answer was asked: a command line keeps its
    /// `--path` and `--depth`.
    fn ask(&self, base: &str, names: &str) -> String {
        format!("{base} {names}{}", self.cli.as_deref().unwrap_or(""))
    }

    #[allow(clippy::too_many_arguments)]
    fn write_target<'a>(
        &self,
        out: &mut String,
        t: &'a TargetImpact,
        detail: Detail,
        few: bool,
        snippets: bool,
        include_source: bool,
        in_change: Option<&str>,
        shown_files: &mut HashSet<&'a str>,
    ) {
        let loc = match (&t.path, t.start_line, t.end_line) {
            (Some(p), Some(s), Some(e)) => format!(" ({p}:{s}-{e})"),
            (Some(p), _, _) => format!(" ({p})"),
            _ => String::new(),
        };
        let change = match t.change.and_then(Change::parse) {
            Some(Change::Added) => ", added",
            Some(Change::Signature) => ", signature changed",
            Some(Change::Body) => ", body changed",
            Some(Change::Moved) => ", moved",
            _ => "",
        };
        let tests = if self.targets_without_nearby_tests.contains(&t.target) {
            format!("no nearby tests (depth <= {})", self.depth)
        } else {
            format!("{} test(s)", t.total_tests)
        };
        let unresolved = match t.unresolved_calls {
            0 => String::new(),
            n if t.kind == "variable" => {
                format!("; {n} more use(s) of that name that no import ties to it not counted")
            }
            n => {
                format!("; {n} more call(s) of that name on a receiver of unknown type not counted")
            }
        };
        let unclassified = (t.unclassified.as_ref())
            .and_then(|u| u.note("that name"))
            .map_or(String::new(), |note| format!("; {note}"));
        let _ = writeln!(
            out,
            "\n## Target: `{}` [{}{change}]{loc} — {} direct, {} transitive, {tests}{unresolved}{unclassified}",
            t.target, t.kind, t.total_direct, t.total_transitive
        );
        let mark = |c: &CallerRef| match in_change {
            Some(m) if !c.outside_diff => m,
            _ => "",
        };

        // An added definition's lines are its source, which its location above leads to.
        let lines = &t.change_lines;
        if include_source
            && (detail != Detail::Added || self.focused)
            && (!lines.is_empty() || t.change_lines_omitted > 0)
        {
            let _ = writeln!(out, "### Change");
            for l in lines {
                let _ = match l.op {
                    "-" => writeln!(out, "- {}", l.text),
                    _ => writeln!(out, "+{} {}", l.line, l.text),
                };
            }
            let n = t.change_lines_omitted;
            if n > 0 {
                let how = match (&self.focus, self.focused) {
                    (_, true) => {
                        format!(" past the cap ({FOCUS_LINES} per target, {FOCUS_TOTAL} in all)")
                    }
                    (Some(q), false) => format!("; `{}` shows them", self.ask(q, &t.target)),
                    (None, false) => " (see the diff)".to_string(),
                };
                let _ = writeln!(out, "... {n} more changed line(s){how}");
            }
        }

        if !t.direct_callers.is_empty() {
            let _ = writeln!(out, "### Direct callers");
            // `None`: no tag line above speaks for the next row.
            let mut tag_in_force = Some(String::new());
            for (path, cs) in by_file(&t.direct_callers, |c| c.path.as_str()) {
                shown_files.insert(path);
                // `outside_diff` is per file: the mark of one caller is the file's.
                let end = mark(cs[0]);
                if detail != Detail::Full {
                    let entries = cs
                        .iter()
                        .map(|c| {
                            let name = ticked(&c.enclosing, path);
                            (c.line, format!("{name}{}", caller_tags(c, true)))
                        })
                        .collect();
                    file_line(
                        out,
                        path,
                        vec![(String::new(), String::new(), entries)],
                        end,
                    );
                    continue;
                }
                let lone = cs.len() == 1;
                // One tag line per run of rows that share it (`[exact]` only after another):
                // before the file when all its callers agree, else among its rows.
                let uniform = (cs.iter()).all(|c| caller_tags(c, true) == caller_tags(cs[0], true));
                let mut tag_line = |out: &mut String, c: &CallerRef, indent: &str| {
                    let tag = caller_tags(c, true);
                    if tag_in_force.as_ref() != Some(&tag) {
                        let label = match tag.trim_start() {
                            "" => "[exact]",
                            t => t,
                        };
                        let _ = writeln!(out, "{indent}{label}");
                        tag_in_force = Some(tag);
                    }
                };
                if uniform {
                    tag_line(out, cs[0], "");
                }
                if !lone {
                    let _ = writeln!(out, "- {path}{end}");
                }
                for c in cs {
                    if !uniform {
                        tag_line(out, c, "  ");
                    }
                    let who = ticked(&c.enclosing, path);
                    let who = who.trim_start();
                    let indent = if lone {
                        let _ = writeln!(out, "- {path}:{} {who}{end}", c.line);
                        "  "
                    } else {
                        let _ = writeln!(out, "  - {} {who}", c.line);
                        "    "
                    };
                    if snippets && !c.snippet.trim().is_empty() {
                        let _ = writeln!(out, "{indent}{}", trim_snippet(&c.snippet));
                    }
                }
                // A tag printed among a file's rows ends with the file.
                if !uniform {
                    tag_in_force = None;
                }
            }
            more(
                out,
                t.total_direct.saturating_sub(t.direct_callers.len()),
                "direct caller(s) past max_results",
            );
        }

        if detail == Detail::Added {
            let unlisted = t.total_transitive + t.total_tests;
            if unlisted > 0 {
                let base = match self.cli {
                    Some(_) => "haluz impact",
                    None => "impact",
                };
                let _ = writeln!(
                    out,
                    "- {} transitive caller(s), {} test(s) of a new definition not listed; ask `{}`",
                    t.total_transitive,
                    t.total_tests,
                    self.ask(base, &t.target)
                );
            }
        } else {
            let cap = match (detail, few) {
                (Detail::Full, true) => usize::MAX,
                (Detail::Body, false) => BODY_LISTED,
                _ => MANY_TARGETS_LISTED,
            };
            if !t.transitive_callers.is_empty() {
                let _ = writeln!(out, "### Transitive callers");
                let shown = &t.transitive_callers[..t.transitive_callers.len().min(cap)];
                for (path, cs) in by_file(shown, |c| c.path.as_str()) {
                    shown_files.insert(path);
                    // Runs of callers reached the same way share their `via`, and their tag
                    // when it is one.
                    let mut runs: Tagged<usize> = Vec::new();
                    for c in &cs {
                        let via = via_suffix(c.via.as_deref(), c.depth);
                        let entry = (c.line, ticked(&c.enclosing, path), caller_tags(c, false));
                        match runs.last_mut() {
                            Some((v, e)) if *v == via => e.push(entry),
                            _ => runs.push((via, vec![entry])),
                        }
                    }
                    let runs = (runs.into_iter())
                        .map(|(via, entries)| {
                            let (tag, entries) = shared_tag(entries);
                            (tag, via, entries)
                        })
                        .collect();
                    file_line(out, path, runs, mark(cs[0]));
                }
                more(
                    out,
                    t.total_transitive - shown.len(),
                    "transitive caller(s)",
                );
            }
            if !t.tests.is_empty() {
                let _ = writeln!(out, "### Tests");
                let shown = &t.tests[..t.tests.len().min(cap)];
                for (path, ts) in by_file(shown, |c| c.path.as_str()) {
                    shown_files.insert(path);
                    write_tests(out, path, &ts);
                }
                more(out, t.total_tests - shown.len(), "test call(s)");
            }
        }

        if !t.implementors.is_empty() {
            let _ = writeln!(out, "### Implementors and overriders");
            for i in &t.implementors {
                shown_files.insert(&i.path);
                let what = match (i.constructor, i.built) {
                    (true, _) => "constructor of the implementor ",
                    (_, true) => "builds the implementor ",
                    _ => "",
                };
                let _ = writeln!(out, "- {}:{} {what}`{}`", i.path, i.line, i.name);
            }
        }

        if !t.callees.is_empty() {
            // A target named without a diff: its lines are what was asked about.
            let lines = if t.change.is_some() {
                "changed"
            } else {
                "these"
            };
            let _ = writeln!(out, "### Calls from {lines} lines");
            let callees: Vec<_> = t.callees.iter().collect();
            // The diff shows what it changed; a contract kept elsewhere it does not.
            write_located(out, &callees, t.path.as_deref(), |c| {
                include_source && c.outside_diff != Some(false)
            });
        }
    }
}

/// ` via `f`` for an entry reached through `f`, with its depth past 2.
fn via_suffix(via: Option<&str>, depth: usize) -> String {
    match (via, depth) {
        (None, 1) => String::new(),
        (Some(v), 2) => format!(" via `{v}`"),
        (Some(v), d) => format!(" via `{v}` (depth {d})"),
        (None, d) => format!(" (depth {d})"),
    }
}

/// `- path: `a`, `b` via `f``: test names once each, by how they were reached, weaker matches
/// tagged; a lone test as `- path:line `a``.
/// The enclosing function as shown, in backticks; nothing for a line read as text alone.
fn ticked(enclosing: &str, path: &str) -> String {
    match short_name(enclosing, path) {
        "" => String::new(),
        name => format!("`{name}`"),
    }
}

fn write_tests(out: &mut String, path: &str, ts: &[&TestRef]) {
    let mut runs: Tagged<()> = Vec::new();
    for tc in ts {
        let suffix = via_suffix(tc.via.as_deref(), tc.depth);
        let tag = match tc.confidence {
            "exact" => String::new(),
            weaker => format!(" [{weaker}]"),
        };
        let name = ((), ticked(&tc.enclosing, path), tag);
        match runs.iter_mut().find(|(s, _)| *s == suffix) {
            Some((_, names)) if names.contains(&name) => {}
            Some((_, names)) => names.push(name),
            None => runs.push((suffix, vec![name])),
        }
    }
    let parts: Vec<String> = runs
        .into_iter()
        .map(|(suffix, names)| {
            let (tag, names) = shared_tag(names);
            let names: Vec<String> = names.into_iter().map(|(_, n)| n).collect();
            format!("{tag}{}{suffix}", names.join(", "))
        })
        .collect();
    match ts {
        [tc] => {
            let _ = writeln!(out, "- {path}:{} {}", tc.line, parts.join("; "));
        }
        _ => {
            let _ = writeln!(out, "- {path}: {}", parts.join("; "));
        }
    }
}
