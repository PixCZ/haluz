//! What the targets add up to: totals, implementors, notes, change lines and callees.

use super::*;

/// What the targets add up to: each total counts distinct call sites (a file and line), so a
/// call that reaches several targets (an interface method and its implementation, a header's
/// declaration and its definition) counts once.
pub(super) struct Totals {
    pub(super) targets: Vec<TargetImpact>,
    pub(super) affected_files: Vec<AffectedFile>,
    pub(super) direct: usize,
    pub(super) transitive: usize,
    pub(super) tests: usize,
    pub(super) outside_diff_callers: usize,
    /// Calls outside tests on a receiver of unknown type, and their files not affected already.
    pub(super) uncounted: usize,
    pub(super) uncounted_files: usize,
}

pub(super) fn summarize_targets(
    states: Vec<TargetBfsState>,
    type_changes: &[((String, Option<String>), Change)],
    set: &SeedSet,
    changed_file_set: &HashSet<String>,
    root: &Path,
    max_results: usize,
) -> Totals {
    type Site = (String, usize);
    let mut target_impacts: Vec<TargetImpact> = Vec::with_capacity(states.len());
    // A type's direct subtypes, looked up once for all its changed methods.
    let mut subtypes: HashMap<(String, String), Vec<(String, String)>> = HashMap::new();
    let mut affected_map: HashMap<String, (HashSet<usize>, bool)> = HashMap::new();
    let [mut direct, mut transitive, mut tests, mut outside]: [HashSet<Site>; 4] =
        Default::default();
    let mut uncounted: HashSet<Site> = HashSet::new();
    for mut state in states {
        for (key, c) in type_changes {
            if (&state.seed.query_name, &state.seed.rel_path) == (&key.0, &key.1)
                && !state.seed.compared
                && change_rank(Some(*c)) < change_rank(state.seed.change)
            {
                state.seed.change = Some(*c);
            }
        }
        let change = state.seed.change;
        let is_type = matches!(
            state.seed.kind,
            "class" | "interface" | "struct" | "trait" | "enum" | "type_alias"
        );
        let name = state.seed.query_name.clone();
        // A removed definition's file as it is now.
        let home_key = (state.seed.old.as_ref())
            .filter(|_| change == Some(Change::Removed))
            .map(|o| o.key.clone());
        let rel = state.seed.rel_path.clone();
        let overrode = state.seed.overrode;
        for c in state.prod_map.values() {
            let site = (c.path.clone(), c.line);
            let entry = affected_map
                .entry(c.path.clone())
                .or_insert((HashSet::new(), c.outside_diff));
            entry.0.insert(c.line);
            entry.1 = entry.1 || c.outside_diff;
            if c.outside_diff {
                outside.insert(site.clone());
            }
            match c.depth {
                1 => direct.insert(site),
                _ => transitive.insert(site),
            };
        }
        tests.extend(state.test_map.values().map(|t| (t.path.clone(), t.line)));
        uncounted.extend(std::mem::take(&mut state.unresolved_at));
        if let Some(left) = &mut state.unclassified {
            let prod = state.prod_map.values().map(|c| (&c.path, c.line));
            for (path, line) in prod.chain(state.test_map.values().map(|t| (&t.path, t.line))) {
                left.account(&path_under(root, path), line);
            }
        }
        let abstract_owner = state.seed.rel_path.as_ref().and_then(|rel| {
            let key = (state.seed.query_name.clone(), rel.clone());
            Some((rel.clone(), set.abstract_added.get(&key)?.clone()))
        });
        let mut impact = finalize_target_bfs(state, max_results);
        if matches!(
            change,
            Some(Change::Added | Change::Body | Change::Signature)
        ) && let Some((rel, owner)) = abstract_owner
            && !cancelled()
        {
            let sites = add_implementors(
                &mut impact,
                &rel,
                &owner,
                change,
                root,
                changed_file_set,
                max_results,
            );
            for (test, site) in sites {
                match test {
                    true => tests.insert(site),
                    false => direct.insert(site),
                };
            }
        }
        // A method removed or re-declared: what overrode it.
        if (change == Some(Change::Removed) && !overrode || change == Some(Change::Signature))
            && let Some((owner, method)) = name.rsplit_once('.')
            && let Some(at) = rel.as_deref().or(home_key.as_deref())
            && !is_type
            && !cancelled()
        {
            let subs = (subtypes.entry((at.to_string(), owner.to_string())))
                .or_insert_with(|| direct_subtypes(root, at, owner));
            let found = overriders(root, at, owner, method, subs);
            // One row per implementing type: its override, the line to edit, over its class
            // (Go's rows are values converting to the interface, C++'s its constructors).
            let class_row =
                |o: &ImplementorRef| !o.constructor && path_lang(at) != Some(LangId::Go);
            (impact.implementors).retain(|o| {
                !class_row(o) || !(found.iter()).any(|i| (&i.path, &i.name) == (&o.path, &o.name))
            });
            for i in found {
                if !(impact.implementors.iter()).any(|o| (&o.path, o.line) == (&i.path, i.line)) {
                    impact.implementors.push(i);
                }
            }
        }
        if let Some(left) = &mut impact.unclassified {
            for o in &impact.implementors {
                left.account(&path_under(root, &o.path), o.line);
            }
            (impact.unclassified_lines, impact.unclassified_files) = left.count();
        }
        target_impacts.push(impact);
    }
    uncounted.retain(|site| !(direct.contains(site) || transitive.contains(site)));
    let files: HashSet<&String> = uncounted.iter().map(|(path, _)| path).collect();
    let uncounted_files = files
        .iter()
        .filter(|f| !affected_map.contains_key(**f))
        .count();
    Totals {
        targets: target_impacts,
        affected_files: sorted_affected(affected_map),
        direct: direct.len(),
        transitive: transitive.len(),
        tests: tests.len(),
        outside_diff_callers: outside.len(),
        uncounted: uncounted.len(),
        uncounted_files,
    }
}

/// Lists an added or changed abstract method's implementors, and the values that may reach the
/// interface; the sites it adds to the totals, each with whether it is a test's.
fn add_implementors(
    impact: &mut TargetImpact,
    rel: &str,
    owner: &str,
    change: Option<Change>,
    root: &Path,
    changed_file_set: &HashSet<String>,
    max_results: usize,
) -> Vec<(bool, (String, usize))> {
    let mut sites = Vec::new();
    let method = impact.target.rsplit('.').next().unwrap_or("");
    let (found, maybe) = implementors(root, rel, owner, method, change);
    impact.implementors = found;
    // Values that may reach the interface: listed, the reader decides.
    for c in maybe {
        let at = |p: &String, l: usize| (p, l) == (&c.path, c.line);
        if (impact.direct_callers.iter()).any(|r| at(&r.path, r.line))
            || (impact.tests.iter()).any(|r| at(&r.path, r.line))
            || (impact.implementors.iter()).any(|r| at(&r.path, r.line))
        {
            continue;
        }
        if c.is_test {
            impact.total_tests += 1;
            if impact.tests.len() >= max_results {
                continue;
            }
            sites.push((true, (c.path.clone(), c.line)));
            impact.tests.push(TestRef {
                path: c.path,
                line: c.line,
                enclosing: c.enclosing,
                depth: 1,
                via: None,
                confidence: "possible",
                snippet: c.snippet,
            });
        } else {
            impact.total_direct += 1;
            if impact.direct_callers.len() >= max_results {
                continue;
            }
            sites.push((false, (c.path.clone(), c.line)));
            let outside_diff = !changed_file_set.is_empty() && !changed_file_set.contains(&c.path);
            impact.direct_callers.push(CallerRef {
                path: c.path,
                line: c.line,
                enclosing: c.enclosing,
                depth: 1,
                via: None,
                confidence: "possible",
                reason: MAY_CONVERT.to_string(),
                snippet: c.snippet,
                outside_diff,
            });
        }
    }
    // C++: an implementor is listed by its constructors and where it is built.
    if matches!(path_lang(rel), Some(LangId::Cpp | LangId::C)) {
        let mut ctors: HashMap<String, HashSet<usize>> = HashMap::new();
        for c in std::mem::take(&mut impact.implementors) {
            for b in cpp_builds(root, &c.name) {
                let own = (ctors.entry(b.path.clone()))
                    .or_insert_with(|| ctor_lines(root, &b.path))
                    .contains(&b.line);
                impact.implementors.push(ImplementorRef {
                    path: b.path,
                    line: b.line,
                    name: c.name.clone(),
                    constructor: own,
                    built: !own,
                });
            }
        }
    }
    sites
}

/// The files with callers, those outside the diff first, then by how many callers.
fn sorted_affected(affected_map: HashMap<String, (HashSet<usize>, bool)>) -> Vec<AffectedFile> {
    let mut affected_files: Vec<AffectedFile> = affected_map
        .into_iter()
        .map(|(path, (lines, outside_diff))| AffectedFile {
            path,
            callers: lines.len(),
            outside_diff,
        })
        .collect();
    affected_files.sort_by(|a, b| {
        b.outside_diff
            .cmp(&a.outside_diff)
            .then(b.callers.cmp(&a.callers))
            .then(a.path.cmp(&b.path))
    });
    affected_files
}

/// Gives each target the diff's lines that fall in it, capped by its risk and then by the answer's
/// total, riskiest targets first. A line is the innermost target's that holds it, overloads
/// included: a `-` line's in the old file, else at its place, the line after it. An omitted
/// target's lines show nowhere.
pub(super) fn attach_change_lines(
    targets: &mut [TargetImpact],
    omitted: &[OmittedTarget],
    details: &[&DiffDetail],
    files: &[ResolvedFileInput],
    parsed: &HashMap<PathBuf, (String, crate::ir::FileFacts)>,
    focused: bool,
) {
    let caps: Vec<usize> = targets
        .iter()
        .map(|t| match (focused, t.change.and_then(Change::parse)) {
            (true, Some(_)) => FOCUS_LINES,
            (false, Some(Change::Removed | Change::Signature)) => CHANGE_LINES_RISKY,
            (false, Some(Change::Body)) => CHANGE_LINES_BODY,
            _ => 0,
        })
        .collect();
    let mut found: Vec<Vec<&ChangeLine>> = vec![Vec::new(); targets.len()];
    let by_key: HashMap<&str, &ResolvedFileInput> =
        files.iter().map(|f| (f.key.as_str(), f)).collect();
    let mut omitted_in: HashMap<&str, Vec<(usize, usize)>> = HashMap::new();
    for o in omitted {
        if let (Some(p), Some(lines)) = (&o.path, o.lines) {
            omitted_in.entry(p).or_default().push(lines);
        }
    }
    // Old spans by the diff's path: a target's (or an omitted one's) removed lines are its own.
    let mut old_in: HashMap<&str, Vec<LineSpan>> = HashMap::new();
    let olds = (targets.iter().enumerate()).flat_map(|(i, t)| {
        let also = t.also.iter().filter_map(|a| a.2.as_ref());
        t.old.iter().chain(also).map(move |o| (o, Some(i)))
    });
    for (o, i) in olds.chain(omitted.iter().filter_map(|o| Some((o.old.as_ref()?, None)))) {
        old_in.entry(&o.key).or_default().push((o.start, o.end, i));
    }
    for d in details {
        for (key, lines) in &d.lines {
            let rel = by_key.get(key.as_str()).map(|f| (&f.rel, &f.safe));
            // This file's spans: a shown target's (each of its overloads) or an omitted one's.
            let mut spans: Vec<LineSpan> = Vec::new();
            if let Some((rel, safe)) = rel {
                let symbols = parsed.get(safe).map_or(&[][..], |(_, f)| &f.symbols);
                // An overload that is a target of its own owns its lines.
                let starts: HashSet<usize> = (targets.iter())
                    .filter(|t| t.path.as_ref() == Some(rel))
                    .flat_map(|t| t.start_line.into_iter().chain(t.also.iter().map(|a| a.0)))
                    .collect();
                // A target the diff did not change (a plain one named with it) owns no line.
                for (i, t) in targets.iter().enumerate() {
                    if t.path.as_ref() != Some(rel) || t.change.is_none() {
                        continue;
                    }
                    let also = t.also.iter().map(|a| (a.0, a.1));
                    let own = t.start_line.zip(t.end_line).into_iter().chain(also);
                    spans.extend(own.map(|(a, b)| (a, b, Some(i))));
                    spans.extend(
                        symbols
                            .iter()
                            .filter(|s| {
                                !starts.contains(&s.span.start_line)
                                    && s.qualified_name() == t.target
                            })
                            .map(|s| (s.span.start_line, s.span.end_line, Some(i))),
                    );
                }
                let here = omitted_in.get(rel.as_str()).map_or(&[][..], Vec::as_slice);
                spans.extend(here.iter().map(|&(a, b)| (a, b, None)));
            }
            // A changed line's place, and for a removed one the line before (a deletion at the
            // end of a file sits after its last line); a removed line's old place first.
            let new_at = innermost(
                &spans,
                lines.iter().flat_map(|dl| [dl.at, dl.at.saturating_sub(1)]),
            );
            let old_spans = old_in.get(key.as_str()).map_or(&[][..], Vec::as_slice);
            let removed = lines.iter().filter(|dl| dl.change.op == "-");
            let old_at = innermost(old_spans, removed.map(|dl| dl.change.line));
            for dl in lines {
                let owner = match dl.change.op {
                    "-" => (old_at(dl.change.line))
                        .or_else(|| new_at(dl.at))
                        .or_else(|| new_at(dl.at.saturating_sub(1))),
                    _ => new_at(dl.at),
                };
                if let Some(Some(i)) = owner {
                    found[i].push(&dl.change);
                }
            }
        }
    }
    let mut left = if focused {
        FOCUS_TOTAL
    } else {
        CHANGE_LINES_TOTAL
    };
    for ((t, all), cap) in targets.iter_mut().zip(found).zip(caps) {
        let shown = share_sides(&all, cap.min(left));
        left -= shown.len();
        t.change_lines_omitted = all.len() - shown.len();
        t.change_lines = shown;
    }
}

/// The innermost of `spans` (the first of equal ones) holding each line `asked`, found span by
/// span: a file of thousands of targets and changed lines costs the lines times their nesting
/// depth, not their product. `Some(None)`: an omitted target's.
/// A target's first and last line, and its index among the shown targets (`None`: omitted).
pub(super) type LineSpan = (usize, usize, Option<usize>);

pub(super) fn innermost(
    spans: &[LineSpan],
    asked: impl Iterator<Item = usize>,
) -> impl Fn(usize) -> Option<Option<usize>> {
    let mut asked: Vec<usize> = asked.collect();
    asked.sort_unstable();
    asked.dedup();
    let mut best: Vec<Option<(usize, Option<usize>)>> = vec![None; asked.len()];
    for &(a, b, i) in spans {
        let from = asked.partition_point(|&q| q < a);
        for (q, slot) in asked[from..].iter().zip(&mut best[from..]) {
            if *q > b {
                break;
            }
            if slot.is_none_or(|(len, _)| b - a < len) {
                *slot = Some((b - a, i));
            }
        }
    }
    move |at| Some(best[asked.binary_search(&at).ok()?]?.1)
}

/// At most `cap` of `lines`, in order. A diff lists a block's `-` run before its `+` run, so a
/// cut shares the room between the sides: the first removed lines with the first added ones
/// that replaced them, not removed lines alone.
pub(super) fn share_sides(lines: &[&ChangeLine], cap: usize) -> Vec<ChangeLine> {
    let removed = lines.iter().filter(|l| l.op == "-").count();
    let added = lines.len() - removed;
    let mut take_removed = removed.min(cap / 2).max(cap.saturating_sub(added));
    let mut take_added = cap - take_removed.min(cap);
    lines
        .iter()
        .filter(|l| {
            let left = if l.op == "-" {
                &mut take_removed
            } else {
                &mut take_added
            };
            let keep = *left > 0;
            *left = left.saturating_sub(1);
            keep
        })
        .map(|l| (*l).clone())
        .collect()
}

/// Lists under each target the definitions its changed lines call.
pub(super) fn attach_callees(
    root: &Path,
    files: &[ResolvedFileInput],
    parsed: &mut HashMap<PathBuf, (String, crate::ir::FileFacts)>,
    target_impacts: &mut [TargetImpact],
    changed_file_set: &HashSet<String>,
    notes: &mut Vec<String>,
) {
    // Changed lines only: a symbol or a whole file has `code_explore` for its callees.
    let callee_files: Vec<crate::resolve::ChangedFile> = files
        .iter()
        .filter(|f| {
            target_impacts
                .iter()
                .any(|t| t.path.as_ref() == Some(&f.rel))
        })
        .filter_map(|f| {
            let (src, facts) = parsed.remove(&f.safe)?;
            Some((src, facts, f.ranges.clone()?))
        })
        .collect();
    if !callee_files.is_empty() && !cancelled() {
        let (found, capped) = resolve_callees(root, callee_files);
        if capped {
            notes.push(format!(
                "calls from changed lines: only the first {} distinct callees were looked up",
                crate::resolve::MAX_CALLEE_LOOKUPS
            ));
        }
        for (caller, mut def) in found {
            let Some(rel) = files.iter().find(|f| f.safe == caller).map(|f| &f.rel) else {
                continue;
            };
            // The innermost target holding the call line.
            let Some(t) = target_impacts
                .iter_mut()
                .filter(|t| {
                    t.path.as_ref() == Some(rel)
                        && t.start_line
                            .zip(t.end_line)
                            .is_some_and(|(a, b)| a <= def.line && def.line <= b)
                })
                .min_by_key(|t| t.end_line.zip(t.start_line).map(|(b, a)| b - a))
            else {
                continue;
            };
            if t.callees
                .iter()
                .any(|c| c.path == def.path && c.start_line == def.start_line)
            {
                continue;
            }
            def.outside_diff = Some(!changed_file_set.contains(&def.path));
            t.callees.push(def);
        }
    }
}
