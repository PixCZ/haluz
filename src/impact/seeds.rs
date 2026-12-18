//! Impact targets from the inputs: resolved files, the definitions a diff changed or removed,
//! and the cap on how many are followed.

use super::*;

/// The request's inputs checked against the root, with notes on the paths skipped.
pub(super) struct ResolvedInputs {
    pub(super) symbols: Vec<String>,
    pub(super) files: Vec<ResolvedFileInput>,
    pub(super) changed_files: Vec<String>,
    pub(super) changed_file_set: HashSet<String>,
    pub(super) mode: &'static str,
}

pub(super) fn resolve_inputs(
    req: &ImpactRequest,
    root: &Path,
    ceiling: Option<&Path>,
    notes: &mut Vec<String>,
) -> ResolvedInputs {
    let mut symbol_inputs: Vec<String> = Vec::new();
    let mut file_inputs: Vec<ResolvedFileInput> = Vec::new();
    let mut changed_files: Vec<String> = Vec::new();
    let mut changed_file_set: HashSet<String> = HashSet::new();

    let mut missing_paths: Vec<&str> = Vec::new();
    for inp in &req.inputs {
        match inp {
            ImpactInput::Symbol(s) => symbol_inputs.push(s.clone()),
            // A deleted file is part of the diff: callers elsewhere are outside it.
            ImpactInput::Diff(d) => changed_file_set.extend(d.deleted.iter().cloned()),
            ImpactInput::Focus { .. } => {}
            ImpactInput::File { path, ranges } => {
                let input = match resolve_file(path, ranges, root, ceiling) {
                    Ok(input) => input,
                    Err(None) => {
                        if !missing_paths.contains(&path.as_str()) {
                            missing_paths.push(path);
                        }
                        continue;
                    }
                    Err(Some(note)) => {
                        notes.push(note);
                        continue;
                    }
                };
                if changed_file_set.insert(input.rel.clone()) {
                    changed_files.push(input.rel.clone());
                }
                file_inputs.push(input);
            }
        }
    }

    if !missing_paths.is_empty() {
        const SHOWN: usize = 5;
        let more = missing_paths.len().saturating_sub(SHOWN);
        notes.push(format!(
            "{} file(s) not found under {}: {}{}{}",
            missing_paths.len(),
            plain_path(root),
            missing_paths
                .iter()
                .take(SHOWN)
                .copied()
                .collect::<Vec<_>>()
                .join(", "),
            if more > 0 {
                format!(" +{more} more")
            } else {
                String::new()
            },
            if req.from_diff {
                " (deleted, or diff made in another directory: set `path` there)"
            } else {
                ""
            }
        ));
    }

    if let Some(repo) = find_repo_root(root, ceiling)
        && repo != root
    {
        notes.push(format!(
            "searched `{}` only; callers elsewhere in the repository `{}` are not included (pass it as `path`)",
            plain_path(root),
            plain_path(&repo)
        ));
    }

    let has_file_inputs = !file_inputs.is_empty();
    let has_symbol_inputs = !symbol_inputs.is_empty();
    let mode = match (has_file_inputs, has_symbol_inputs) {
        (true, false) => {
            if req.from_diff {
                "diff"
            } else {
                "file"
            }
        }
        (false, true) => "symbol",
        (true, true) => "mixed",
        (false, false) => "diff",
    };

    // In mixed diffs (e.g., XML/Markdown docs alongside source code), skip config/doc files so
    // XML tags and shell variables do not starve actual code targets. Config-only diffs still run.
    if req.from_diff {
        let has_code_files = file_inputs.iter().any(|f| is_code_path(&f.safe));
        if has_code_files {
            let before = file_inputs.len();
            file_inputs.retain(|f| is_code_path(&f.safe));
            let skipped_non_code = before.saturating_sub(file_inputs.len());
            if skipped_non_code > 0 {
                notes.push(format!(
                    "skipped {skipped_non_code} config/doc file(s) in diff; pass a file path directly to analyze config keys"
                ));
            }
        }
    }

    ResolvedInputs {
        symbols: symbol_inputs,
        files: file_inputs,
        changed_files,
        changed_file_set,
        mode,
    }
}

/// A file input checked against the root and the ceiling: `Err(None)` when it does not exist
/// there, else `Err` with the note on why it is skipped.
pub(super) fn resolve_file(
    path: &str,
    ranges: &Option<Vec<(usize, usize)>>,
    root: &Path,
    ceiling: Option<&Path>,
) -> Result<ResolvedFileInput, Option<String>> {
    let safe = match validate_path_within_root(&root.join(path), root) {
        Ok(p) => p,
        Err(_) if missing_within_root(Path::new(path), root) => return Err(None),
        Err(e) => return Err(Some(format!("skipped `{path}`: {e}"))),
    };
    if let Some(ceil) = ceiling
        && let Err(e) = validate_path_within_root(&safe, ceil)
    {
        return Err(Some(format!("skipped `{path}`: {e}")));
    }
    if !vfs::is_file(&safe) {
        return Err(Some(format!("skipped `{path}`: not a regular file")));
    }
    Ok(ResolvedFileInput {
        rel: rel_path_slash(root, &safe),
        safe,
        key: path.to_string(),
        ranges: ranges.clone(),
    })
}

/// The targets the changed files and named symbols seed, before the cap.
#[derive(Default)]
pub(super) struct SeedSet {
    pub(super) seeds: Vec<TargetSeed>,
    pub(super) seen_seeds: HashSet<(String, Option<String>)>,
    pub(super) changed_tests: Vec<ChangedTestRef>,
    pub(super) seen_changed_tests: HashSet<(String, String, usize)>,
    // Added or changed methods without a body in an interface, trait or abstract class, by
    // target and file: the owner whose implementors must define them anew.
    pub(super) abstract_added: HashMap<(String, String), String>,
    /// The seed of each changed symbol by name, file and whether it was added.
    pub(super) symbol_seeds: HashMap<(String, String, bool), Vec<usize>>,
    /// Changed files kept parsed for the callees of their changed lines.
    pub(super) parsed: HashMap<PathBuf, (String, crate::ir::FileFacts)>,
    /// What each changed file lost, by its path: put back while targets are looked up
    /// (`with_removed_defs`), so a removed definition's uses resolve as they did.
    pub(super) removed_defs: HashMap<PathBuf, crate::ir::FileFacts>,
}

pub(super) fn build_seeds(
    files: &[ResolvedFileInput],
    details: &[&DiffDetail],
    symbols: Vec<String>,
    notes: &mut Vec<String>,
) -> SeedSet {
    const SEED_PARSE_BATCH: usize = 64;
    let mut set = SeedSet::default();
    // Each changed code file's old side, deleted ones included, rebuilt and parsed while the
    // new files parse.
    let diff_of = |key: &str| details.iter().find_map(|d| d.files.get(key));
    let mut jobs: Vec<(&str, &FileDiff, Option<&Path>)> = (files.iter())
        .filter(|f| is_code_path(&f.safe))
        .filter_map(|f| Some((f.key.as_str(), diff_of(&f.key)?, Some(f.safe.as_path()))))
        .collect();
    for d in details {
        jobs.extend(
            (d.deleted.iter())
                .filter(|p| is_code_path(Path::new(p)))
                .filter_map(|p| Some((p.as_str(), d.files.get(p)?, None))),
        );
    }
    let olds = std::thread::scope(|s| {
        let olds = s.spawn(|| par_map(&jobs, |&(key, file, path)| old_side(key, file, path)));
        for batch in files.chunks(SEED_PARSE_BATCH) {
            if cancelled() {
                break;
            }
            let parse_paths: Vec<PathBuf> = {
                let mut seen = HashSet::new();
                (batch.iter())
                    .filter(|f| for_path(&f.safe).is_some() && !set.parsed.contains_key(&f.safe))
                    .filter_map(|f| seen.insert(f.safe.clone()).then_some(f.safe.clone()))
                    .collect()
            };
            set.parsed.extend(
                parse_files_parallel(&parse_paths, None)
                    .into_iter()
                    .map(|(p, src, facts)| (p, (src, facts))),
            );
        }
        olds.join().unwrap_or_default()
    });

    // A diff that does not match its file tells only the definitions its hunks remove whole.
    let mut stale: Vec<&str> = Vec::new();
    let mut fragments: Vec<Compared> = Vec::new();
    let mut pairs = Vec::new();
    let mut now_at: HashMap<&str, &Path> = HashMap::new();
    for (i, &(key, file, path)) in jobs.iter().enumerate() {
        let old = olds
            .get(i)
            .and_then(Option::as_ref)
            .and_then(Option::as_ref);
        let new = path.map(|p| set.parsed.get(p).map(|(s, f)| (s.as_str(), f)));
        match (old, new) {
            (Some(old), None) => pairs.push((key, old, None)),
            (Some(old), Some(Some(new))) => pairs.push((key, old, Some(new))),
            _ => {
                stale.push(key);
                now_at.extend(path.map(|p| (key, p)));
                fragments.extend(removed_in_hunks(key, file));
            }
        }
    }
    if !stale.is_empty() {
        notes.push(format!(
            "the diff does not match {} as it is now; change kinds not determined",
            stale.join(", ")
        ));
    }
    let mut compared: Vec<Compared> =
        par_map(&pairs, |&(key, old, new)| compare_file(key, old, new))
            .into_iter()
            .flatten()
            .collect();
    pair_across(&mut compared, notes);
    for c in &compared {
        let Some(i) = jobs.iter().position(|j| j.0 == c.key) else {
            continue;
        };
        if let (Some(path), Some(Some(Some((_, old))))) = (jobs[i].2, olds.get(i)) {
            let lost = (set.removed_defs.entry(path.to_path_buf()))
                .or_insert_with(|| crate::ir::FileFacts::empty(path, old.lang));
            removed_defs(old, c.gone.iter().map(|g| g.entry.at), lost);
        }
    }
    let by_key: HashMap<&str, &Compared> = compared.iter().map(|c| (c.key.as_str(), c)).collect();

    let mut parsed = std::mem::take(&mut set.parsed);
    for input in files {
        if cancelled() {
            break;
        }
        let ResolvedFileInput { safe, rel, key, .. } = input;
        if for_path(safe).is_none() {
            notes.push(format!("unsupported language (no AST symbols): {rel}"));
            continue;
        }
        let Some((src, facts)) = parsed.get(safe) else {
            notes.push(format!("could not parse file: {rel}"));
            continue;
        };
        let in_diff = diff_of(key).is_some();
        let cmp = by_key.get(key.as_str()).copied();
        seed_file(&mut set, input, src, facts, cmp, in_diff, notes);
    }
    // Changed files stay parsed for the callees of their changed lines.
    parsed.retain(|p, _| files.iter().any(|f| &f.safe == p && f.ranges.is_some()));
    set.parsed = parsed;

    // What the old files defined and the new ones lack: whatever still calls it breaks. A
    // test's deleted helpers and cases break nothing.
    let mut removed: HashMap<String, usize> = HashMap::new();
    let tagged = (compared.iter().map(|c| (c, false))).chain(fragments.iter().map(|c| (c, true)));
    for (c, is_stale) in tagged {
        let vb = path_lang(&c.key) == Some(LangId::VisualBasic);
        // The file as it is now, for a diff that does not match it.
        let now = (now_at.get(c.key.as_str()))
            .filter(|_| is_stale)
            .and_then(|p| set.parsed.get(*p))
            .map(|(_, f)| f);
        for g in &c.gone {
            let e = &g.entry;
            if e.test || is_non_prod_path(Path::new(&g.old.key)) {
                continue;
            }
            // Still defined there: the diff is older or newer than the file, not a removal.
            if now.is_some_and(|f| f.symbols.iter().any(|s| s.name == e.name)) {
                continue;
            }
            // A hunk alone does not show the type it is in; the file's type around it does.
            let owner = (now.into_iter().flat_map(|f| &f.types))
                .filter(|t| t.span.start_line <= g.old.at && g.old.at <= t.span.end_line)
                .max_by_key(|t| t.span.start_line)
                .filter(|_| is_stale && !e.qname.contains('.'));
            let qname = match owner {
                Some(t) => format!("{}.{}", t.name, e.qname),
                None => e.qname.clone(),
            };
            let arity = declared_arities(e.head(), &e.name, vb).and_then(|a| a.first().copied());
            let overrode = e.head().contains("@Override") || has_word(e.head(), "override");
            if let Some(&i) = removed.get(&qname) {
                set.seeds[i].overrode &= overrode;
                let o = &mut set.seeds[i].overloads;
                *o = o.take().zip(arity).map(|(mut o, a)| {
                    o.touched.push(a);
                    o
                });
            } else if set.seen_seeds.insert((qname.clone(), None)) {
                removed.insert(qname.clone(), set.seeds.len());
                set.seeds.push(TargetSeed {
                    kind: "removed",
                    change: Some(Change::Removed),
                    overloads: arity.map(|a| Overloads {
                        touched: vec![a],
                        untouched: Vec::new(),
                        rank: change_rank(Some(Change::Removed)),
                    }),
                    old: Some(g.old.clone()),
                    blind: is_stale && !qname.contains('.'),
                    overrode,
                    was_type: matches!(e.at, At::Type(_)),
                    ..TargetSeed::symbol(qname)
                });
            }
        }
    }
    // C++: the header's declaration holds the default arguments an out-of-line definition may
    // not repeat; its calls are judged by the declaration.
    let header = |p: &str| p.ends_with(".h") || p.ends_with(".hh") || p.ends_with(".hpp");
    // Overloads are told apart by their parameter count.
    let key = |s: &TargetSeed| Some((s.query_name.clone(), s.contract.as_ref()?.arity()));
    let declared: HashMap<(String, Option<usize>), Box<Contract>> = (set.seeds.iter())
        .filter(|s| s.rel_path.as_deref().is_some_and(header))
        .filter_map(|s| Some((key(s)?, s.contract.clone()?)))
        .collect();
    for s in &mut set.seeds {
        let cpp = s
            .rel_path
            .as_deref()
            .is_some_and(|p| path_lang(p) == Some(LangId::Cpp));
        if cpp
            && let Some(k) = key(s)
            && let Some(c) = declared.get(&k)
        {
            s.contract = Some(c.clone());
        }
    }
    for sym in symbols {
        if set.seen_seeds.insert((sym.clone(), None)) {
            set.seeds.push(TargetSeed::symbol(sym));
        }
    }
    set
}

/// Adds the definitions of `old` at `gone` to `lost`, placed where no use can sit in them (line
/// 0, past any byte): put back in the new file, they must not hold its calls.
pub(super) fn removed_defs(
    old: &crate::ir::FileFacts,
    gone: impl Iterator<Item = At>,
    lost: &mut crate::ir::FileFacts,
) {
    let nowhere = |mut s: Span| {
        (s.start_line, s.end_line) = (0, 0);
        (s.start_byte, s.end_byte) = (usize::MAX / 2, usize::MAX / 2);
        s
    };
    let mut gone: Vec<At> = gone.collect();
    // A removed type first, so its removed fields join it.
    gone.sort_by_key(|a| !matches!(a, At::Type(_)));
    for at in gone {
        match at {
            At::Sym(i) => lost.symbols.extend(old.symbols.get(i).map(|d| SymbolDef {
                span: nowhere(d.span),
                locals: Vec::new(),
                ..d.clone()
            })),
            At::Type(i) => lost.types.extend(old.types.get(i).map(|t| {
                crate::ir::TypeDef {
                    span: nowhere(t.span),
                    fields: (t.fields.iter())
                        .map(|f| FieldDef {
                            span: nowhere(f.span),
                            ..f.clone()
                        })
                        .collect(),
                    ..t.clone()
                }
            })),
            At::Field(t, f) => {
                let Some((td, fd)) = old
                    .types
                    .get(t)
                    .and_then(|td| Some((td, td.fields.get(f)?)))
                else {
                    continue;
                };
                let fd = FieldDef {
                    span: nowhere(fd.span),
                    ..fd.clone()
                };
                match lost.types.iter_mut().find(|g| g.name == td.name) {
                    Some(g) if g.fields.iter().any(|f| f.name == fd.name) => {}
                    Some(g) => g.fields.push(fd),
                    None => lost.types.push(crate::ir::TypeDef {
                        span: nowhere(td.span),
                        fields: vec![fd],
                        ..td.clone()
                    }),
                }
            }
        }
    }
}

/// `f` of each item on the worker threads; `None` where a worker panicked.
pub(super) fn par_map<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<Option<R>> {
    let chunk = items
        .len()
        .div_ceil(crate::search::worker_threads().max(1))
        .max(1);
    std::thread::scope(|s| {
        let handles: Vec<_> = (items.chunks(chunk))
            .map(|c| {
                (
                    s.spawn(|| c.iter().map(&f).map(Some).collect::<Vec<_>>()),
                    c.len(),
                )
            })
            .collect();
        (handles.into_iter())
            .flat_map(|(h, n)| h.join().unwrap_or_else(|_| (0..n).map(|_| None).collect()))
            .collect()
    })
}

/// A target given with a diff: a name or path, and the lines of a `file:a-b`.
pub(super) type FocusRef<'a> = (&'a str, Option<&'a [(usize, usize)]>);

/// Keeps the seeds and changed tests that the targets given with a diff single out: `Type.method`,
/// `method`, `Type` with its members, every one in a named file, or those overlapping `file:a-b`.
/// A target the diff does not change is a plain target, as without a diff, and its file stays out
/// of the changed files.
pub(super) fn focus_seeds(
    set: &mut SeedSet,
    focus: &[FocusRef],
    details: &[&DiffDetail],
    root: &Path,
    ceiling: Option<&Path>,
    notes: &mut Vec<String>,
) {
    let ci = |p: &str| path_lang(p).is_some_and(LangId::is_case_insensitive);
    // `Type.method`, `method` or `Type` (with its members), in any case where the language
    // ignores it.
    let named = |f: &str, name: &str, ci: bool| {
        let eq = |a: &str, b: &str| a == b || (ci && eq_ignore_case(a, b));
        let cut = |at: usize| name.get(..at).zip(name.get(at..));
        eq(name, f)
            || name
                .len()
                .checked_sub(f.len())
                .and_then(cut)
                .is_some_and(|(owner, m)| owner.ends_with('.') && eq(m, f))
            || cut(f.len()).is_some_and(|(t, m)| m.starts_with('.') && eq(t, f))
    };
    struct Item<'a> {
        label: String,
        f: String,
        ranges: Option<&'a [(usize, usize)]>,
        file: Option<ResolvedFileInput>,
        path_like: bool,
    }
    let items: Vec<Item> = focus
        .iter()
        .map(|&(name, ranges)| {
            let f = name.trim_start_matches("./").replace('\\', "/");
            // `Main.go` is a file only if there is one: else Java's `Main.go()`.
            let in_diff = details
                .iter()
                .any(|d| d.files.contains_key(&f) || d.lines.contains_key(&f));
            let path_like = ranges.is_some()
                || f.contains('/')
                || for_path(Path::new(&f)).is_some() && (in_diff || vfs::exists(&root.join(&f)));
            let label = match ranges {
                Some(r) => {
                    let r: Vec<String> = r
                        .iter()
                        .map(|&(a, b)| match a == b {
                            true => a.to_string(),
                            false => format!("{a}-{b}"),
                        })
                        .collect();
                    format!("{name}:{}", r.join(","))
                }
                None => name.to_string(),
            };
            let file = path_like
                .then(|| resolve_file(name, &ranges.map(<[_]>::to_vec), root, ceiling).ok())
                .flatten();
            Item {
                label,
                f,
                ranges,
                file,
                path_like,
            }
        })
        .collect();
    let overlaps = |it: &Item, a: usize, b: usize| span_matches_ranges(a, b, it.ranges);
    let in_file = |it: &Item, p: &str| p == it.f || it.file.as_ref().is_some_and(|i| i.rel == p);
    let seed_hit = |it: &Item, s: &TargetSeed| match s.rel_path.as_deref() {
        Some(p) => {
            (in_file(it, p)
                && s.start_line
                    .zip(s.end_line)
                    .is_some_and(|(a, b)| overlaps(it, a, b)))
                || (it.ranges.is_none() && named(&it.f, &s.query_name, ci(p)))
        }
        // A removed definition is in the file its old lines are in, at the new file's line
        // after them.
        None => match &s.old {
            Some(o) => {
                (in_file(it, &o.key) && overlaps(it, o.at, o.at))
                    || (it.ranges.is_none() && named(&it.f, &s.query_name, ci(&o.key)))
            }
            None => it.ranges.is_none() && named(&it.f, &s.query_name, false),
        },
    };
    let test_hit = |it: &Item, t: &ChangedTestRef| {
        (in_file(it, &t.path) && overlaps(it, t.start_line, t.end_line))
            || (it.ranges.is_none() && named(&it.f, &t.name, ci(&t.path)))
    };
    set.seeds.retain(|s| items.iter().any(|it| seed_hit(it, s)));
    set.changed_tests
        .retain(|t| items.iter().any(|it| test_hit(it, t)));
    let in_diff = |it: &Item| {
        details.iter().any(|d| {
            let has = |k: &str| d.files.contains_key(k) || d.lines.contains_key(k);
            has(&it.f) || it.file.as_ref().is_some_and(|i| has(&i.rel))
        })
    };
    for it in &items {
        if set.seeds.iter().any(|s| seed_hit(it, s))
            || set.changed_tests.iter().any(|t| test_hit(it, t))
        {
            continue;
        }
        let label = &it.label;
        match &it.file {
            // A range, or a file the diff leaves alone, is analyzed as without a diff.
            Some(input) if it.ranges.is_some() || !in_diff(it) => {
                notes.push(format!(
                    "`{label}`: the diff does not change it; analyzed as a plain target"
                ));
                let parsed = parse_files_parallel(std::slice::from_ref(&input.safe), None);
                match parsed.first() {
                    Some((_, src, facts)) => seed_file(set, input, src, facts, None, false, notes),
                    None => notes.push(format!("could not parse file: {}", input.rel)),
                }
            }
            _ if it.path_like => {
                notes.push(format!("`{label}`: no target of the diff there"));
            }
            _ => {
                if set.seen_seeds.insert((it.f.clone(), None)) {
                    notes.push(format!(
                        "`{label}`: the diff does not change it; analyzed as a plain target"
                    ));
                    set.seeds.push(TargetSeed::symbol(it.f.clone()));
                }
            }
        }
    }
}

/// `span` widened over the decorator lines right above it (`@property`), which a parser may
/// leave out (Python's): they change how the symbol is called.
pub(super) fn decorated(mut span: Span, src: &str) -> Span {
    let mut at = src
        .get(..span.start_byte)
        .map_or(0, |b| b.rfind('\n').map_or(0, |i| i + 1));
    while at > 0 && span.start_line > 1 {
        let prev = src[..at - 1].rfind('\n').map_or(0, |i| i + 1);
        let line = src[prev..at - 1].trim_start();
        if !line.starts_with('@') || line.trim_end().ends_with(';') {
            break;
        }
        span.start_line -= 1;
        span.start_byte = prev;
        at = prev;
    }
    span
}

/// Seeds the targets of a changed file and records its changed tests: with `cmp`, those the diff
/// changed or added; without (no diff, or one that does not match the file), those on its changed
/// lines, their change unknown. `in_diff`: its lines are a diff's.
pub(super) fn seed_file(
    set: &mut SeedSet,
    input: &ResolvedFileInput,
    src: &str,
    facts: &crate::ir::FileFacts,
    cmp: Option<&Compared>,
    in_diff: bool,
    notes: &mut Vec<String>,
) {
    let ResolvedFileInput { rel, ranges, .. } = input;
    let SeedSet {
        seeds,
        seen_seeds,
        changed_tests,
        seen_changed_tests,
        abstract_added,
        symbol_seeds,
        ..
    } = set;
    let is_test_file = is_non_prod_path(Path::new(rel));
    let mut matched_any = cmp.is_some_and(|c| !c.gone.is_empty());
    let label = |at: At| cmp.and_then(|c| c.labels.get(&at));
    // What a target of a comparison carries over.
    let carry = |l: &Label| (Some(l.kind), l.contract.clone(), l.old.clone());
    // Symbol spans by start, with the furthest end reached so far: what holds a span is a
    // search, in files of thousands of members.
    let mut by_start: Vec<(usize, usize)> = (facts.symbols.iter())
        .filter(|s| !is_synthetic(s))
        .map(|s| decorated(s.span, src))
        .map(|s| (s.start_line, s.end_line))
        .collect();
    by_start.sort_unstable();
    let reach: Vec<usize> = (by_start.iter())
        .scan(0, |m, &(_, b)| {
            *m = b.max(*m);
            Some(*m)
        })
        .collect();
    let held = |start: usize, end: usize| {
        let i = by_start.partition_point(|&(a, _)| a <= start);
        i > 0 && reach[i - 1] >= end
    };
    // The symbol spans inside `start..=end`, one of that very span too when `same`.
    let inner = |start: usize, end: usize, same: bool| {
        let lo = by_start.partition_point(|&(a, _)| a < start);
        (by_start[lo..].iter())
            .take_while(|&&(a, _)| a <= end)
            .filter(|&&(a, b)| b <= end && (same || (a, b) != (start, end)))
            .copied()
            .collect::<Vec<_>>()
    };
    // Changed methods and functions: their index, definition and seed.
    let mut touched: Vec<(usize, &SymbolDef, usize)> = Vec::new();

    for (i, sym) in facts.symbols.iter().enumerate() {
        // Lombok's generated accessors sit on their field, whose target finds their calls. Rust
        // `mod foo;` / `mod foo { ... }` declarations are noise: edits inside hit the inner
        // functions directly.
        if is_synthetic(sym) || is_module_decl(sym) {
            continue;
        }
        let (kind, contract, old) = match cmp {
            Some(_) => match label(At::Sym(i)) {
                Some(l) => carry(l),
                None => continue,
            },
            None => {
                let span = decorated(sym.span, src);
                if !span_matches_ranges(span.start_line, span.end_line, ranges.as_deref()) {
                    continue;
                }
                // A container indexed as a variable is no target when the edit only touches
                // the symbols it holds.
                let (a, b) = (sym.span.start_line, sym.span.end_line);
                let inner = inner(a, b, false);
                if sym.kind == SymbolKind::Variable
                    && !inner.is_empty()
                    && !span_has_uncovered_lines(a, b, &inner, ranges.as_deref())
                {
                    continue;
                }
                (None, None, None)
            }
        };
        matched_any = true;
        let qname = sym.qualified_name();
        if sym.kind == SymbolKind::Test || is_test_file {
            if seen_changed_tests.insert((rel.clone(), qname.clone(), sym.span.start_line)) {
                changed_tests.push(ChangedTestRef {
                    path: rel.clone(),
                    name: qname,
                    start_line: sym.span.start_line,
                    end_line: sym.span.end_line,
                });
            }
            continue;
        }
        let callable = matches!(
            sym.kind,
            SymbolKind::Method | SymbolKind::Function | SymbolKind::Constructor
        );
        // An added abstract method its implementors lack, or a changed one they still define
        // in its old form.
        // A body taken away (a default method made required) is one they must now define.
        if (matches!(kind, Some(Change::Added | Change::Body))
            || kind == Some(Change::Signature) && contract.is_some())
            && let Some(owner) = abstract_owner(sym, facts, src)
        {
            abstract_added.insert((qname.clone(), rel.clone()), owner);
        }
        // Callers are found by name: a name's definitions changed alike share one target
        // (Pascal's declaration and its implementation, overloads with one change), the
        // riskiest change speaking for them where overloads are not told apart. In a language
        // that tells them apart by their arguments, each differently changed overload is a
        // target of its own, and the calls are split among them below. An added one is
        // always apart.
        let slot = (qname.clone(), rel.clone(), kind == Some(Change::Added));
        let apart = facts.lang.overloaded();
        let same = (symbol_seeds.get(&slot).into_iter().flatten())
            .copied()
            .find(|&k| !apart || (seeds[k].change == kind && seeds[k].contract == contract));
        match same {
            Some(k) => {
                let s = &mut seeds[k];
                let was = s.change;
                if change_rank(kind) < change_rank(s.change) {
                    s.change = kind;
                }
                // A body change beside a changed signature (a `cfg` twin) keeps its contract;
                // two different contracts keep none.
                let sig = |k: Option<Change>| k == Some(Change::Signature);
                if kind != Some(Change::Added) && s.contract != contract {
                    s.contract = match (sig(was), sig(kind)) {
                        (true, false) => s.contract.take(),
                        (false, true) => contract,
                        _ => None,
                    };
                }
                if !sig(s.change) {
                    s.contract = None;
                }
                if callable {
                    touched.push((i, sym, k));
                }
            }
            None => {
                seen_seeds.insert((qname.clone(), Some(rel.clone())));
                if callable {
                    touched.push((i, sym, seeds.len()));
                }
                symbol_seeds.entry(slot).or_default().push(seeds.len());
                seeds.push(TargetSeed {
                    query_name: qname,
                    kind: symbol_kind(
                        sym.kind,
                        sym.owner_type.is_some() && !facts.lang.is_config(),
                    ),
                    rel_path: Some(rel.clone()),
                    start_line: Some(sym.span.start_line),
                    end_line: Some(sym.span.end_line),
                    change: kind,
                    contract,
                    old,
                    ..TargetSeed::symbol(String::new())
                });
            }
        }
    }

    if cmp.is_some() && !facts.lang.overloaded() && !touched.is_empty() {
        twin_variants(seeds, &touched, facts, src);
    }
    if facts.lang.overloaded() {
        split_overloads(seeds, &touched, facts, src, cmp);
    }

    if !is_test_file {
        for (t, td) in facts.types.iter().enumerate() {
            let type_label = match cmp {
                Some(_) => label(At::Type(t)).map(carry),
                None => Some((None, None, None)),
            };
            let (change, contract, old) = type_label.clone().unwrap_or_default();
            let type_seed = TargetSeed {
                query_name: td.name.clone(),
                kind: td.kind.as_str(),
                rel_path: Some(rel.clone()),
                start_line: Some(td.span.start_line),
                end_line: Some(td.span.end_line),
                change,
                fallback: None,
                overloads: None,
                contract,
                old,
                blind: false,
                shape: cmp
                    .and_then(|c| c.shapes.get(&At::Type(t)))
                    .cloned()
                    .map(Box::new),
                variants: Vec::new(),
                overrode: false,
                retyped: None,
                was_type: false,
            };
            // A changed field, property or enum member is a target of its own: its
            // accesses resolve, while its type reports every mention of the type. A
            // member sharing the header line (record components, one-line enums) or
            // one in a language whose accesses do not resolve stays with its type.
            let fields: Vec<(usize, &FieldDef)> = (td.fields.iter().enumerate())
                .filter(|(_, f)| {
                    ranges.is_some()
                        && field_targets(facts.lang, td.kind)
                        && f.span.start_line > td.span.start_line
                        && f.span.end_line <= td.span.end_line
                })
                .collect();
            for &(fi, f) in &fields {
                let (start, end) = (f.span.start_line, f.span.end_line);
                let mut retyped = None;
                let (change, contract, old) = match cmp {
                    Some(_) => match label(At::Field(t, fi)) {
                        Some(l) => {
                            retyped = (l.kind == Change::Signature)
                                .then(|| verdict::declared_type(&l.old_head, &f.name))
                                .flatten()
                                .zip(f.type_ref.as_ref().map(|r| r.raw.clone()));
                            carry(l)
                        }
                        None => continue,
                    },
                    // A property with accessors, a Python `self.x` in `__init__`, a
                    // TypeScript constructor parameter: the enclosing symbol is the target.
                    None if !span_matches_ranges(start, end, ranges.as_deref())
                        || held(start, end) =>
                    {
                        continue;
                    }
                    None => (None, None, None),
                };
                matched_any = true;
                let qname = format!("{}.{}", td.name, f.name);
                if !seen_seeds.insert((qname.clone(), Some(rel.clone()))) {
                    continue;
                }
                seeds.push(TargetSeed {
                    query_name: qname,
                    kind: "field",
                    rel_path: Some(rel.clone()),
                    start_line: Some(start),
                    end_line: Some(end),
                    change,
                    // Nothing calls an added field yet: zero callers is the answer.
                    fallback: (change != Some(Change::Added)).then(|| Box::new(type_seed.clone())),
                    overloads: None,
                    contract,
                    old,
                    blind: false,
                    shape: None,
                    variants: Vec::new(),
                    overrode: false,
                    retyped,
                    was_type: false,
                });
            }
            match cmp {
                Some(_) if type_label.is_none() => continue,
                Some(_) => {}
                None => {
                    let (a, b) = (td.span.start_line, td.span.end_line);
                    let mut covered = inner(a, b, true);
                    covered.extend(
                        fields
                            .iter()
                            .map(|(_, f)| (f.span.start_line, f.span.end_line)),
                    );
                    if !span_has_uncovered_lines(a, b, &covered, ranges.as_deref()) {
                        continue;
                    }
                }
            }
            matched_any = true;
            if seen_seeds.insert((td.name.clone(), Some(rel.clone()))) {
                seeds.push(type_seed);
            }
        }
    }

    // A bare deletion point (`end < start`) need not sit inside any symbol.
    if !matched_any
        && ranges
            .as_ref()
            .is_none_or(|r| r.iter().any(|&(start, end)| start <= end))
    {
        let lines = if in_diff { "changed" } else { "the given" };
        notes.push(format!("no parsed symbols in {lines} lines of {rel}"));
    }
}

/// Elsewhere one name defined twice in a file is a `cfg` or `#ifdef` twin: a call the
/// unchanged one takes may mean it.
fn twin_variants(
    seeds: &mut [TargetSeed],
    touched: &[(usize, &SymbolDef, usize)],
    facts: &crate::ir::FileFacts,
    src: &str,
) {
    let lang = facts.lang;
    let mut names: HashMap<String, Vec<usize>> = HashMap::new();
    let mine: HashSet<(usize, usize)> = (touched.iter())
        .map(|&(_, t, k)| {
            names.entry(t.qualified_name()).or_default().push(k);
            (t.span.start_byte, t.span.end_byte)
        })
        .collect();
    let callable = |s: &&SymbolDef| {
        matches!(s.kind, SymbolKind::Method | SymbolKind::Function)
            && !mine.contains(&(s.span.start_byte, s.span.end_byte))
    };
    for sym in facts.symbols.iter().filter(callable) {
        let Some(ks) = names.get(&sym.qualified_name()) else {
            continue;
        };
        if let Some(c) = unchanged_contract(src, sym, lang) {
            for &k in ks {
                seeds[k].variants.push(c.clone());
            }
        }
    }
}

/// A call is one overload's: the one whose arguments it fits, else the riskiest change. Each
/// name's definitions (the old ones the diff removed included) are grouped once, so thousands
/// of methods in a file cost no square.
fn split_overloads(
    seeds: &mut [TargetSeed],
    touched: &[(usize, &SymbolDef, usize)],
    facts: &crate::ir::FileFacts,
    src: &str,
    cmp: Option<&Compared>,
) {
    let vb = facts.lang == LangId::VisualBasic;
    // A definition: the seed it belongs to (`None`: unchanged or removed), its change's
    // rank, and its arities, old ones included (`None`: not read).
    type Def = (Option<usize>, u8, Option<Vec<Arity>>);
    let mut by_name: HashMap<String, Vec<Def>> = HashMap::new();
    let mut seed_of: HashMap<(usize, usize), usize> = HashMap::new();
    for &(i, t, k) in touched {
        seed_of.insert((t.span.start_byte, t.span.end_byte), k);
        let mut ar: Option<Vec<Arity>> = arity_of(src, t, vb).map(|a| vec![a]);
        if let Some(l) = cmp
            .and_then(|c| c.labels.get(&At::Sym(i)))
            .filter(|l| l.kind == Change::Signature)
        {
            let before = declared_arities(&l.old_head, &t.name, vb).filter(|b| !b.is_empty());
            ar = ar.zip(before).map(|(mut a, b)| {
                a.extend(b);
                a
            });
        }
        let rank = change_rank(seeds[k].change);
        by_name
            .entry(t.qualified_name())
            .or_default()
            .push((Some(k), rank, ar));
    }
    let names: HashSet<String> = by_name.keys().cloned().collect();
    for s in facts.symbols.iter().filter(|s| {
        !seed_of.contains_key(&(s.span.start_byte, s.span.end_byte))
            && names.contains(&s.qualified_name())
    }) {
        let ar = arity_of(src, s, vb).map(|a| vec![a]);
        let defs = by_name.entry(s.qualified_name()).or_default();
        // An untouched sibling takes the calls that fit it and not the old declaration; only
        // a changed contract judges calls by it.
        let judging: Vec<usize> = (defs.iter().filter_map(|d| d.0))
            .filter(|&k| seeds[k].contract.is_some())
            .collect();
        if let Some(c) = (!judging.is_empty())
            .then(|| unchanged_contract(src, s, facts.lang))
            .flatten()
        {
            for k in judging {
                seeds[k].variants.push(c.clone());
            }
        }
        defs.push((None, 4, ar));
    }
    for g in cmp.map_or(&[][..], |c| c.gone.as_slice()) {
        if let Some(defs) = by_name.get_mut(&g.entry.qname) {
            defs.push((None, 0, declared_arities(g.entry.head(), &g.entry.name, vb)));
        }
    }
    for defs in by_name.values() {
        let mut ks: Vec<usize> = defs.iter().filter_map(|d| d.0).collect();
        ks.sort_unstable();
        ks.dedup();
        for k in ks {
            let (mine, others): (Vec<&Def>, Vec<&Def>) = defs.iter().partition(|d| d.0 == Some(k));
            let flat = |ds: &[&Def]| -> Option<Vec<(Arity, u8)>> {
                let mut out = Vec::new();
                for d in ds {
                    out.extend(d.2.as_ref()?.iter().map(|&a| (a, d.1)));
                }
                Some(out)
            };
            if others.is_empty() || seeds[k].overloads.is_some() {
                continue;
            }
            if let (Some(touched), Some(untouched)) = (flat(&mine), flat(&others)) {
                seeds[k].overloads = Some(Overloads {
                    touched: touched.into_iter().map(|(a, _)| a).collect(),
                    untouched,
                    rank: change_rank(seeds[k].change),
                });
            }
        }
    }
}

/// Removed definitions that no file mentions any more: nothing can break, so they take no target
/// slot. One pass over the files decides for all of them; a name it cannot judge is kept.
pub(super) fn unreferenced_removed(seeds: &mut Vec<TargetSeed>, root: &Path) -> Vec<String> {
    // A name only its own word pattern finds: the lookup searches for nothing else.
    let key = |s: &TargetSeed| {
        let k = s.query_name.rsplit('.').next().unwrap_or(&s.query_name);
        (s.kind == "removed"
            && !k.is_empty()
            && k.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            && ident_boundary_pattern(k) == word_pattern(k))
        .then(|| k.to_ascii_lowercase())
    };
    let keys: HashSet<String> = seeds.iter().filter_map(key).collect();
    if keys.is_empty() {
        return Vec::new();
    }
    let Some(found) = mentioned_words(root, &all_extensions(), &keys) else {
        return Vec::new();
    };
    let mut gone = Vec::new();
    seeds.retain(|s| match key(s) {
        Some(k) if !found.contains(k.as_str()) => {
            gone.push(s.query_name.clone());
            false
        }
        _ => true,
    });
    gone
}

/// Keeps the riskiest `MAX_IMPACT_TARGETS` seeds and returns the rest, in the order they fill a
/// slot a kept one leaves.
pub(super) fn cap_targets(seeds: &mut Vec<TargetSeed>) -> Vec<TargetSeed> {
    // The cap drops the least risky: removed and re-declared definitions first, added last, and
    // within each, variables and fields after code so shell or env variables do not crowd out
    // functions.
    seeds.sort_by_key(|s| {
        (
            change_rank(s.change),
            matches!(s.kind, "variable" | "field"),
        )
    });
    if seeds.len() <= MAX_IMPACT_TARGETS {
        return Vec::new();
    }
    // Removed definitions (sorted first) get at most half the slots others want: a mass
    // deletion must not crowd out every signature and body change.
    let removed = seeds
        .iter()
        .take_while(|s| s.change == Some(Change::Removed))
        .count();
    let others = seeds.len() - removed;
    let keep_removed = removed.min(
        MAX_IMPACT_TARGETS
            .saturating_sub(others)
            .max(MAX_IMPACT_TARGETS / 2),
    );
    let keep_others = MAX_IMPACT_TARGETS - keep_removed;
    let mut rest = seeds.split_off(keep_removed);
    let mut dropped: Vec<TargetSeed> = rest.drain(..removed - keep_removed).collect();
    seeds.extend(rest.drain(..keep_others.min(rest.len())));
    dropped.extend(rest);
    dropped
}

/// The targets past the cap, and the note naming the first of them.
pub(super) fn omitted_targets(
    rest: Vec<TargetSeed>,
    notes: &mut Vec<String>,
) -> Vec<OmittedTarget> {
    let omitted: Vec<OmittedTarget> = (rest.into_iter())
        .map(|s| OmittedTarget {
            risky: matches!(s.change, Some(Change::Removed | Change::Signature)),
            name: s.query_name,
            path: s.rel_path,
            lines: s.start_line.zip(s.end_line),
            old: s.old,
        })
        .collect();
    if !omitted.is_empty() {
        const SHOWN: usize = 5;
        let names: Vec<String> = omitted
            .iter()
            .take(SHOWN)
            .map(|o| format!("`{}`", o.name))
            .collect();
        notes.push(format!(
            "{TARGET_CAP_NOTE} {MAX_IMPACT_TARGETS} ({} additional target(s) omitted: {}{}); ask for them by name",
            omitted.len(),
            names.join(", "),
            if omitted.len() > SHOWN { ", ..." } else { "" }
        ));
    }
    omitted
}
