//! The callers of each target, hop by hop: its lookups, the mentions they miss, and the hops
//! past them.

use super::*;

/// The targets' traversal state and what went wrong looking them up.
#[derive(Default)]
pub(super) struct BfsRun {
    pub(super) states: Vec<TargetBfsState>,
    // Changes a field passed on to a type target it fell back to.
    pub(super) type_changes: Vec<((String, Option<String>), Change)>,
    pub(super) missing_symbols: Vec<String>,
    pub(super) ambiguous_errors: Vec<String>,
    pub(super) failed_lookups: Vec<String>,
    pub(super) unsearched_files: usize,
    // A lookup returns at most PER_LOOKUP_MAX_RESULTS calls; past the first hop that is silent.
    pub(super) hop_trimmed: bool,
    pub(super) expansion_capped: bool,
    // Callers beyond MAX_EXPAND_PER_HOP are not followed; the report must say so.
    pub(super) frontier_trimmed: bool,
    /// Removed and moved definitions without any use left: noted, not analyzed.
    pub(super) unused: usize,
}

/// Looks each seed up (its first hop), falling back from an unresolved field to its type. A
/// removed or moved definition with no use left takes no slot: the next of `rest` (the seeds
/// past the cap, in order) that is neither is looked up in its place.
pub(super) fn init_targets(
    seeds: Vec<TargetSeed>,
    rest: &mut Vec<TargetSeed>,
    unreferenced: Vec<String>,
    root: &Path,
    changed_file_set: &HashSet<String>,
    notes: &mut Vec<String>,
) -> Result<BfsRun, String> {
    let mut run = BfsRun::default();
    // Removed and moved names still written somewhere (a comment, a string, a use not parsed),
    // or only defined elsewhere.
    let mut unfound: Vec<String> = Vec::new();
    let mut unused_moved: Vec<String> = Vec::new();
    let key = |s: &TargetSeed| (s.query_name.clone(), s.rel_path.clone());
    let mut seed_keys: HashSet<(String, Option<String>)> = HashSet::new();
    let exts = all_extensions();
    // The changed files whose removed members `add_mentions` reads accesses of, read once.
    let mut homes: HashMap<PathBuf, Option<Rc<str>>> = HashMap::new();
    let mut batch = seeds;
    while !batch.is_empty() && !cancelled() {
        seed_keys.extend(batch.iter().map(key));
        let hop1_pats: Vec<String> = batch
            .iter()
            .flat_map(|s| patterns_for_target(&s.query_name))
            .collect();
        if !hop1_pats.is_empty() {
            prescan_patterns(root, &hop1_pats, &exts)?;
        }
        let mut freed = 0usize;
        for seed in std::mem::take(&mut batch) {
            if cancelled() {
                break;
            }
            let target_name = seed.query_name.clone();
            let removed = seed.kind == "removed";
            let change = seed.change;
            let fallback = seed.fallback.clone();
            let mut keys = member_literals(&seed, root, changed_file_set);
            keys.extend(use_lines(&seed, root, changed_file_set));
            let mut outcome = init_target_bfs(seed, root, changed_file_set);
            if let Ok(TargetInitOutcome::Active(state)) = &mut outcome {
                // Rust: the lookup of the field lists its literal keys itself.
                let listed: HashSet<(String, usize)> = (state.prod_map.keys())
                    .chain(state.test_map.keys())
                    .map(|(path, line, _)| (path.clone(), *line))
                    .collect();
                keys.retain(|c| !listed.contains(&(c.path.clone(), c.line)));
                for c in keys {
                    let key = (c.path.clone(), c.line, String::new());
                    if is_non_prod_path(Path::new(&c.path)) {
                        state.test_map.entry(key).or_insert_with(|| TestRef {
                            path: c.path,
                            line: c.line,
                            enclosing: c.enclosing,
                            depth: 1,
                            via: None,
                            confidence: c.confidence,
                            snippet: c.snippet,
                        });
                    } else {
                        state.prod_map.entry(key).or_insert(c);
                    }
                }
            }
            if let Ok(TargetInitOutcome::Active(state)) = &mut outcome
                && removed
            {
                // Nothing resolved, or a Go type, whose lookup lists one use per function and
                // none in a signature it shapes (`type Rule func(money.Cents)`), while its
                // package names it: every mention; else a member's accesses in its own file,
                // which lookups leave out (`u.Age` in a method of `User`).
                let go =
                    (state.seed.old.as_ref()).and_then(|o| path_lang(&o.key)) == Some(LangId::Go);
                let none = state.seed.was_type && go
                    || state.prod_map.is_empty()
                        && state.test_map.is_empty()
                        && state.unresolved_calls == 0;
                if none || state.seed.query_name.contains('.') {
                    let homes = (!none).then_some(&mut homes);
                    add_mentions(state, root, changed_file_set, homes);
                }
            }
            // No access of the field resolved (an untyped receiver, `Mode::Fast`): its type
            // stands for it rather than a false zero. A Rust literal that sets the field is none,
            // and the type's own uses hold it.
            // Keywords alone (Python `C(field=1)`) are kept beside the type's, whose other
            // constructions pass the field by position.
            let literal = |c: &CallerRef| {
                !removed && c.reason.ends_with(" (new)") && path_lang(&c.path) == Some(LangId::Rust)
            };
            if let Ok(TargetInitOutcome::Active(state)) = &mut outcome
                && (state.keywords_only
                    || state.prod_map.values().all(literal) && state.test_map.is_empty())
                && let Some(mut ty) = fallback
            {
                let mut prod = std::mem::take(&mut state.prod_map);
                prod.retain(|_, c| !literal(c));
                let tests = std::mem::take(&mut state.test_map);
                let key = (ty.query_name.clone(), ty.rel_path.clone());
                if !seed_keys.insert(key.clone()) {
                    run.type_changes.extend(change.map(|c| (key, c)));
                    continue;
                }
                // A changed type speaks for itself: what changed in the field is the field's.
                match ty.compared {
                    true => ty.change = ty.change.or(Some(Change::Body)),
                    false => ty.change = change,
                }
                outcome = init_target_bfs(*ty, root, changed_file_set);
                if let Ok(TargetInitOutcome::Active(state)) = &mut outcome {
                    for (k, c) in prod {
                        state.prod_map.entry(k).or_insert(c);
                    }
                    for (k, t) in tests {
                        state.test_map.entry(k).or_insert(t);
                    }
                }
            }
            let outcome = match outcome {
                Ok(outcome) => outcome,
                Err(e) => {
                    run.failed_lookups.push(format!("`{target_name}`: {e}"));
                    continue;
                }
            };
            match outcome {
                // Nothing left uses it: a note, and its slot goes to the next target. A removed
                // method its hierarchy still names may leave an override overriding nothing.
                TargetInitOutcome::Active(state)
                    if matches!(change, Some(Change::Removed | Change::Moved))
                        && state.prod_map.is_empty()
                        && state.test_map.is_empty()
                        && state.unresolved_calls == 0
                        && !(removed
                            && !state.seed.overrode
                            && state.homonyms > 0
                            && state.seed.query_name.contains('.')) =>
                {
                    freed += 1;
                    match removed {
                        true => unfound.push(target_name),
                        false => unused_moved.push(target_name),
                    }
                }
                TargetInitOutcome::Active(state) => {
                    run.unsearched_files = run.unsearched_files.max(state.unsearched_files);
                    if state.homonyms > 0 {
                        notes.push(format!(
                            "removed `{}`: {} definition(s) with this name remain; some callers may refer to them",
                            state.seed.query_name, state.homonyms
                        ));
                    }
                    if state.overload_calls > 0 {
                        notes.push(format!(
                            "`{}`: {} call(s) left out whose argument count fits another overload",
                            state.seed.query_name, state.overload_calls
                        ));
                    }
                    if let Some(note) = &state.uses_note {
                        notes.push(format!("`{}`: {note}", state.seed.query_name));
                    }
                    if let Some(n) = state.lookup_total {
                        notes.push(format!(
                            "`{}`: {n} call sites found, the first {PER_LOOKUP_MAX_RESULTS} analyzed; direct and test counts are a lower bound",
                            state.seed.query_name
                        ));
                    }
                    run.states.push(*state);
                }
                TargetInitOutcome::Missing if removed => {
                    freed += 1;
                    unfound.push(target_name);
                }
                TargetInitOutcome::Missing => run.missing_symbols.push(target_name),
                TargetInitOutcome::AmbiguousGeneric(_) if removed => {
                    notes.push(format!(
                        "removed `{target_name}`: generic name, callers not traced"
                    ));
                }
                TargetInitOutcome::AmbiguousGeneric(msg) => run.ambiguous_errors.push(msg),
            }
        }
        // Refilled by targets that keep their slot, so one more round fills them: each round
        // scans the corpus again.
        let mut at = 0;
        while batch.len() < freed && at < rest.len() {
            match rest[at].change {
                Some(Change::Removed | Change::Moved) => at += 1,
                _ => batch.push(rest.remove(at)),
            }
        }
    }

    run.unused = unreferenced.len() + unfound.len() + unused_moved.len();
    for (names, what) in [
        (unreferenced, "removed, nothing references it any more"),
        (unfound, "removed, no call or use of it found"),
        (unused_moved, "moved, no call or use of it found"),
    ] {
        if names.is_empty() {
            continue;
        }
        const SHOWN: usize = 8;
        let shown: Vec<String> = names.iter().take(SHOWN).map(|n| format!("`{n}`")).collect();
        let more = names.len().saturating_sub(SHOWN);
        notes.push(format!(
            "{what}: {}{}",
            shown.join(", "),
            if more > 0 {
                format!(" +{more} more")
            } else {
                String::new()
            }
        ));
    }
    Ok(run)
}

/// Lists, unconfirmed, the lines of code its language can call that still write the name of a
/// removed definition none of whose uses a lookup found (a string, a macro, a homonym, a form the
/// resolver does not read): a name still written is never "no use".
pub(super) fn add_mentions(
    state: &mut TargetBfsState,
    root: &Path,
    changed: &HashSet<String>,
    homes: Option<&mut HashMap<PathBuf, Option<Rc<str>>>>,
) {
    let home_accesses = homes.is_some();
    let name = (state.seed.query_name.rsplit('.').next()).unwrap_or_default();
    let Some(old) = state.seed.old.clone() else {
        return;
    };
    let Some(lang) = path_lang(&old.key) else {
        return;
    };
    let files = match home_accesses {
        true => vec![root.join(&old.key)],
        false => {
            let pat = ident_boundary_pattern(name);
            match find_candidate_files(root, &pat, &all_extensions(), PER_LOOKUP_MAX_RESULTS) {
                Ok(scan) => scan.files,
                Err(_) => return,
            }
        }
    };
    let mut left = PER_LOOKUP_MAX_RESULTS;
    let mut homes = homes;
    for file in files {
        let path = rel_path_slash(root, &file);
        if !path_lang(&path).is_some_and(|l| l.can_call(lang)) {
            continue;
        }
        let read = || crate::lang::read_source_utf8_or_cp1250(&file).map(Rc::from);
        let src: Option<Rc<str>> = match homes.as_deref_mut() {
            Some(h) => h.entry(file.clone()).or_insert_with(read).clone(),
            None => read(),
        };
        let Some(src) = src else {
            continue;
        };
        // An owner's member read off it names it right after a dot.
        if home_accesses && !src.contains(&format!(".{name}")) {
            continue;
        }
        let facts = std::cell::OnceCell::new();
        let parsed = || (facts.get_or_init(|| parse_file(&file, src.as_bytes()))).as_ref();
        // In its own file a member is read off its owner's receiver inside the owner: `this.x`,
        // `self.x`, Go's `u.x` in `func (u *User)`; an owner gone from the file has no such reads.
        let owner = (state.seed.query_name.rsplit_once('.')).map_or("", |(o, _)| o);
        let owner_name = owner.rsplit('.').next().unwrap_or_default();
        let last = |n: &str| n.rsplit('.').next() == Some(owner_name);
        let home_facts = parsed().filter(|_| home_accesses);
        let scope: Vec<(usize, usize)> = match home_facts {
            Some(f) if f.types.iter().any(|t| last(&t.name)) => {
                let types = (f.types.iter()).filter(|t| last(&t.name)).map(|t| t.span);
                let methods = (f.symbols.iter())
                    .filter(|s| s.owner_type.as_deref().is_some_and(last))
                    .map(|s| s.span);
                (types.chain(methods))
                    .map(|s| (s.start_line, s.end_line))
                    .collect()
            }
            _ => Vec::new(),
        };
        if home_accesses && scope.is_empty() {
            continue;
        }
        // A removed method whose owner keeps a field of its name (Rust's `fn store(&self)` over
        // `store: S`): only a call reads the method, `self.store` reads the field.
        let calls_only = home_facts.is_some_and(|f| kept_field(f, owner_name, name));
        let mut receivers = vec!["this", "self"];
        receivers.extend(src.lines().filter_map(|l| {
            let recv = l.strip_prefix("func (")?.split(')').next()?;
            let (var, ty) = recv.split_once(' ')?;
            (ty.trim_start_matches('*') == owner).then_some(var)
        }));
        let needles: Vec<String> = receivers.iter().map(|r| format!("{r}.{name}")).collect();
        // A member is written after its owner's name (a free one after its module's), or bare
        // where the owner is in reach; `b.name` on another receiver is the lookup's to judge,
        // and it found no use.
        let qualifier = match owner.is_empty() {
            true => module_name(&old.key, lang),
            false => owner_name.to_string(),
        };
        // Go writes a free name bare only inside its own package (directory).
        let own_pkg = lang != LangId::Go || file.parent() == root.join(&old.key).parent();
        let owner_in_reach = match owner.is_empty() {
            true => own_pkg,
            false => has_word(&src, owner_name),
        };
        // The lines where the file declares the name (a definition, parameter or local), which
        // use nothing.
        let def_lines = std::cell::OnceCell::new();
        let defines = |line: usize| {
            let lines = def_lines.get_or_init(|| {
                let Some(f) = parsed() else {
                    return Vec::new();
                };
                let fields = f.types.iter().flat_map(|t| &t.fields);
                let declares =
                    |s: &&SymbolDef| s.name == name || s.params.iter().any(|p| p.name == name);
                let spans = (f.symbols.iter().filter(declares).map(|s| s.span))
                    .chain(f.types.iter().filter(|t| t.name == name).map(|t| t.span))
                    .chain(fields.filter(|d| d.name == name).map(|d| d.span));
                let locals = (f
                    .symbols
                    .iter()
                    .flat_map(|s| &s.locals)
                    .chain(&f.top_locals))
                .filter(|l| l.name == name)
                .filter_map(|l| Some(src.get(..l.decl_byte)?.matches('\n').count() + 1));
                spans
                    .filter_map(|s| {
                        let rows = src.lines().enumerate().skip(s.start_line.saturating_sub(1));
                        let mut rows = rows.take(s.end_line + 1 - s.start_line.min(s.end_line));
                        rows.find(|(_, l)| has_word(l, name)).map(|(i, _)| i + 1)
                    })
                    .chain(locals)
                    .collect::<Vec<usize>>()
            });
            lines.contains(&line)
        };
        let member_named = |row: &str| {
            word_hits(row, name, false, false).any(|i| {
                let (before, after) = (&row[..i], &row[i + name.len()..]);
                // A property key or type member (`{ format: "x" }`, `label?: string`).
                let rest = after.trim_start().trim_start_matches('?').trim_start();
                if rest.starts_with(':') && !rest.starts_with("::") {
                    return false;
                }
                let before = before.trim_end();
                match [".", "::", "->"]
                    .iter()
                    .find_map(|s| before.strip_suffix(s))
                {
                    Some(q) => q
                        .trim_end()
                        .strip_suffix(qualifier.as_str())
                        .is_some_and(|rest| !rest.ends_with(is_ident)),
                    None => owner_in_reach,
                }
            })
        };
        let comment = |t: &str| {
            ["//", "#", "*", "/*", "--"]
                .iter()
                .any(|c| t.starts_with(c))
        };
        for (i, row) in src.lines().enumerate() {
            if left == 0 {
                return;
            }
            let line = i + 1;
            let named = match home_accesses {
                true => {
                    needles.iter().any(|n| match calls_only {
                        true => called(row, n),
                        false => has_word(row, n),
                    }) && scope.iter().any(|&(a, b)| a <= line && line <= b)
                }
                false => member_named(row) && !defines(line),
            };
            let listed = |k: &(String, usize, String)| k.0 == path && k.1 == line;
            if comment(row.trim_start())
                || !named
                || state.prod_map.keys().any(listed)
                || state.test_map.keys().any(listed)
            {
                continue;
            }
            left -= 1;
            let snippet = format::trim_snippet(row);
            let key = (path.clone(), line, String::new());
            if is_non_prod_path(Path::new(&path)) {
                state.test_map.entry(key).or_insert_with(|| TestRef {
                    path: path.clone(),
                    line,
                    enclosing: String::new(),
                    depth: 1,
                    via: None,
                    confidence: "possible",
                    snippet,
                });
            } else {
                state.prod_map.entry(key).or_insert_with(|| CallerRef {
                    path: path.clone(),
                    line,
                    enclosing: String::new(),
                    depth: 1,
                    via: None,
                    confidence: "possible",
                    reason: match home_accesses {
                        true => "read off its owner in its own file".to_string(),
                        false => UNRESOLVED_MENTION.to_string(),
                    },
                    snippet,
                    outside_diff: !changed.is_empty() && !changed.contains(&path),
                });
            }
        }
    }
}

/// Follows the targets' callers up to `depth` hops.
pub(super) fn expand_hops(
    run: &mut BfsRun,
    root: &Path,
    depth: usize,
    changed_file_set: &HashSet<String>,
) -> Result<(), String> {
    let exts = all_extensions();
    let mut total_expansions = 0usize;
    for hop in 2..=depth {
        if cancelled() || run.states.iter().all(|s| s.frontier.is_empty()) {
            break;
        }
        let mut hop_tasks: Vec<(usize, String, String)> = Vec::new();
        for (idx, state) in run.states.iter_mut().enumerate() {
            let take_frontier = std::mem::take(&mut state.frontier);
            run.frontier_trimmed |= take_frontier.len() > MAX_EXPAND_PER_HOP;
            for (caller_sym, caller_path) in take_frontier.into_iter().take(MAX_EXPAND_PER_HOP) {
                if total_expansions >= MAX_TOTAL_EXPANSIONS {
                    run.expansion_capped = true;
                    break;
                }
                total_expansions += 1;
                hop_tasks.push((idx, caller_sym, caller_path));
            }
            if run.expansion_capped {
                break;
            }
        }
        if hop_tasks.is_empty() {
            break;
        }

        let hop_pats: Vec<String> = hop_tasks
            .iter()
            .flat_map(|(_, sym, _)| patterns_for_target(sym))
            .collect();
        if !hop_pats.is_empty() && !cancelled() {
            prescan_patterns(root, &hop_pats, &exts)?;
        }

        let mut hop_cache: HashMap<(String, String), ExploreResult> = HashMap::new();
        for (state_idx, caller_sym, caller_path) in hop_tasks {
            if cancelled() {
                break;
            }
            let cache_key = (caller_sym.clone(), caller_path.clone());
            if !hop_cache.contains_key(&cache_key) {
                match run_lookup(&format!("{caller_path} {caller_sym}"), root) {
                    Ok(res) => {
                        run.hop_trimmed |= res.total_calls > res.calls.len() + res.test_calls.len();
                        run.unsearched_files = run.unsearched_files.max(res.truncated_files);
                        hop_cache.insert(cache_key.clone(), res);
                    }
                    Err(e) => run.failed_lookups.push(format!("`{caller_sym}`: {e}")),
                }
            }
            if let Some(res) = hop_cache.get(&cache_key) {
                apply_hop_calls(
                    &mut run.states[state_idx],
                    res,
                    hop,
                    depth,
                    &caller_sym,
                    &caller_path,
                    changed_file_set,
                );
            }
        }
    }
    Ok(())
}

pub(super) struct TargetBfsState {
    pub(super) seed: TargetSeed,
    pub(super) prod_map: HashMap<(String, usize, String), CallerRef>,
    pub(super) test_map: HashMap<(String, usize, String), TestRef>,
    /// Callers already queued, by name and file: same-named functions elsewhere are others.
    pub(super) visited: HashSet<(String, String)>,
    pub(super) frontier: Vec<(String, String)>,
    /// Call sites the first lookup found when it returned fewer (the lookup caps its results).
    pub(super) lookup_total: Option<usize>,
    pub(super) unsearched_files: usize,
    /// Definitions still carrying the name of a removed target.
    pub(super) homonyms: usize,
    pub(super) unresolved_calls: usize,
    /// Every use found is a constructor keyword naming the field.
    keywords_only: bool,
    /// The places of those outside tests.
    pub(super) unresolved_at: Vec<(String, usize)>,
    pub(super) unclassified: Option<Unclassified>,
    /// The lookup did not search uses of the name (`ExploreResult::uses_note`).
    pub(super) uses_note: Option<String>,
    /// Calls left out because their argument count fits only an overload the change left alone.
    pub(super) overload_calls: usize,
}

pub(super) enum TargetInitOutcome {
    Active(Box<TargetBfsState>),
    Missing,
    AmbiguousGeneric(String),
}

pub(super) fn patterns_for_target(query_name: &str) -> Vec<String> {
    if let Some((owner, sym)) = query_name.split_once('.')
        && !sym.contains('.')
    {
        vec![word_pattern(owner), ident_boundary_pattern(sym)]
    } else {
        vec![ident_boundary_pattern(query_name)]
    }
}

pub(super) fn init_target_bfs(
    mut seed: TargetSeed,
    root: &Path,
    changed_file_set: &HashSet<String>,
) -> Result<TargetInitOutcome, String> {
    let known_rel = seed.rel_path.clone();
    // A constructor named apart from its type is called as the type: `new Cart(..)`, `Cart(..)`.
    let lang = known_rel.as_deref().and_then(path_lang);
    let ctor_owner = (seed.query_name.rsplit_once('.'))
        .filter(|(_, name)| lang.is_some_and(|l| l.ctor_named_apart(name)))
        .map(|(owner, _)| owner);
    let name = ctor_owner.unwrap_or(&seed.query_name);
    // A removed definition is put back in its file (`with_removed_defs`): asked there, its
    // uses resolve to it.
    let home = (seed.old.as_ref().filter(|_| seed.kind == "removed"))
        .map(|o| o.key.as_str())
        .filter(|k| vfs::is_file(&root.join(k)));
    let hop1_query = match known_rel.as_deref().or(home) {
        Some(rel) => format!("{rel} {name}"),
        None => name.to_string(),
    };
    let ctor = ctor_owner.is_some();
    // A removed overload's calls include those no surviving sibling accepts; a changed
    // signature's, those the new one no longer accepts.
    let removed_overload = seed.kind == "removed" && seed.overloads.is_some();
    let signature = seed.change == Some(Change::Signature);
    let mut hop1 = match removed_overload || signature {
        true => with_overload_misses(|| run_lookup(&hop1_query, root))?,
        false => run_lookup(&hop1_query, root)?,
    };
    add_cpp_builds(&mut hop1, &seed, lang, known_rel.as_deref(), root);
    // The removed definitions put back sit on line 0: no survivor.
    let lost_type = hop1.types.iter().any(|t| t.start_line == 0);
    hop1.defs.retain(|d| d.start_line > 0);
    hop1.types.retain(|t| t.start_line > 0);
    // A use inside a removed definition went with it.
    hop1.calls.retain(|c| c.line > 0);
    hop1.test_calls.retain(|c| c.line > 0);
    // A removed field's accessor its file still writes (`setAge`) is a method of its own: its
    // calls do not use the field.
    if let (Some(home), Some((_, field))) = (home, seed.query_name.rsplit_once('.'))
        && let Some(src) = crate::lang::read_source_utf8_or_cp1250(&root.join(home))
    {
        let own =
            |c: &CallResult| has_word(&c.snippet, field) || !accessor_kept(&src, &c.snippet, field);
        hop1.calls.retain(own);
        hop1.test_calls.retain(own);
    }
    keep_field_reads(&mut hop1, &seed, lang);
    let receivers = removed_type_receivers(&hop1, &seed, lost_type, root);
    let resolved = |r: &CallerRef| {
        let at = |c: &CallResult| (&c.path, c.line) == (&r.path, r.line);
        hop1.calls.iter().chain(&hop1.test_calls).any(at)
    };
    let literals: Vec<CallerRef> = own_literals(&seed, root, lang);
    let receivers = receivers
        .into_iter()
        .chain(literals.into_iter().filter(|r| !resolved(r)))
        .collect::<Vec<_>>();

    if known_rel.is_none()
        && home.is_none()
        && hop1.defs.is_empty()
        && hop1.types.is_empty()
        && hop1.calls.is_empty()
        && hop1.test_calls.is_empty()
    {
        return Ok(TargetInitOutcome::Missing);
    }

    let is_generic_bare = known_rel.is_none()
        && !seed.query_name.contains('.')
        && GENERIC_BARE_NAMES.contains(&seed.query_name.as_str());

    if is_generic_bare
        && (hop1.defs.iter().any(|d| d.owner_type.is_some())
            || (hop1.defs.is_empty()
                && hop1.types.is_empty()
                && (!hop1.calls.is_empty() || !hop1.test_calls.is_empty())))
    {
        let msg = ambiguous_generic_note(&hop1.defs, &seed.query_name);
        return Ok(TargetInitOutcome::AmbiguousGeneric(msg));
    }

    let target_langs: Vec<LangId> = if let Some(ref rel) = known_rel {
        path_lang(rel).into_iter().collect()
    } else {
        let mut langs = Vec::new();
        for p in hop1
            .defs
            .iter()
            .map(|d| d.path.as_str())
            .chain(hop1.types.iter().map(|t| t.path.as_str()))
        {
            if let Some(l) = path_lang(p)
                && !langs.contains(&l)
            {
                langs.push(l);
            }
        }
        langs
    };

    // A removed definition has no location: a survivor of the same name is some other symbol.
    let removed = seed.kind == "removed";
    let own_name = seed.query_name.rsplit('.').next().unwrap_or_default();
    let homonyms = match removed {
        true => {
            (hop1.defs.iter().filter(|d| d.name == own_name).count())
                + (hop1.types.iter().filter(|t| t.name == own_name).count())
        }
        false => 0,
    };
    // A file still defining a removed function's name calls its own one without a receiver.
    let survivor_files: HashSet<String> = hop1
        .defs
        .iter()
        .filter(|d| {
            removed
                && d.owner_type.is_none()
                && d.kind == "function"
                && path_lang(&d.path).is_some_and(LangId::own_function_shadows)
        })
        .map(|d| d.path.clone())
        .collect();

    if known_rel.is_none() && !is_generic_bare && !removed {
        adopt_location(&mut seed, &hop1);
    }

    let is_type_target = matches!(
        seed.kind,
        "class" | "interface" | "struct" | "trait" | "enum" | "type_alias"
    );

    let mut prod_map: HashMap<(String, usize, String), CallerRef> = HashMap::new();
    let mut test_map: HashMap<(String, usize, String), TestRef> = HashMap::new();
    let mut visited: HashSet<(String, String)> = HashSet::new();
    visited.insert((
        seed.query_name.clone(),
        seed.rel_path.clone().unwrap_or_default(),
    ));
    let unsearched_files = hop1.truncated_files;
    let unresolved_calls = hop1.unresolved_out;
    let mut unresolved_at = hop1.unresolved_at;
    unresolved_at
        .retain(|at| !is_non_prod_path(Path::new(&at.0)) && !hop1.unresolved_in_tests.contains(at));
    let mut frontier: Vec<(String, String)> = Vec::new();
    let lookup_total =
        (hop1.total_calls > hop1.calls.len() + hop1.test_calls.len()).then_some(hop1.total_calls);

    // A removed overload: the lookup's definitions of the name are its surviving siblings.
    if removed && let Some(ov) = &mut seed.overloads {
        let owner = seed.query_name.rsplit_once('.').map(|(o, _)| o);
        let siblings: Option<Vec<_>> = hop1
            .defs
            .iter()
            .filter(|d| owner.is_none_or(|o| d.owner_type.as_deref() == Some(o)))
            .map(|d| {
                let lang = path_lang(&d.path).filter(|l| l.overloaded())?;
                let vb = lang == LangId::VisualBasic;
                declared_arities(&d.signature, &d.name, vb)?
                    .first()
                    .copied()
            })
            .collect();
        match siblings {
            // Siblings the diff left alone, as far as this lookup tells.
            Some(s) if !s.is_empty() => ov.untouched = s.into_iter().map(|a| (a, 4)).collect(),
            _ => seed.overloads = None,
        }
    }
    let misses = hop1
        .overload_misses
        .into_iter()
        .filter(|c| match seed.overloads.as_ref() {
            Some(ov) => c.arity.is_some_and(|n| ov.touched_fits(n)),
            None => signature,
        });
    for r in receivers {
        prod_map.insert((r.path.clone(), r.line, r.enclosing.clone()), r);
    }
    let mut overload_calls = 0usize;
    let mut uses = hop1.calls.iter().chain(&hop1.test_calls).peekable();
    let keywords_only = uses.peek().is_some() && uses.all(|c| c.reason.starts_with("keyword: "));
    for mut c in hop1.calls.into_iter().chain(hop1.test_calls).chain(misses) {
        // A type constructing itself in its own body (`new Order(..)` in `withStatus`) uses it.
        let own_new = c.reason == "new" && matches!(seed.kind, "class" | "struct");
        if is_inside_seed(&seed, &c.path, c.line) && !own_new || (ctor && c.reason != "new") {
            continue;
        }
        let unknown_receiver = c.reason.starts_with(UNKNOWN_RECEIVER);
        // A call that fits a sibling as well goes to the riskiest change, marked as a guess.
        if let (Some(ov), Some(n)) = (&seed.overloads, c.arity) {
            match ov.claims(n) {
                None => {
                    overload_calls += 1;
                    continue;
                }
                Some(true) => {
                    c.confidence = "probable";
                    c.reason = "argument count fits another overload too".to_string();
                }
                Some(false) => {}
            }
        }
        if !caller_lang_compatible(&c.path, &target_langs)
            || (c.reason == "direct call" && survivor_files.contains(&c.path))
        {
            continue;
        }
        let key = (c.path.clone(), c.line, c.enclosing.clone());
        if c.is_test {
            test_map.entry(key).or_insert_with(|| TestRef {
                path: c.path,
                line: c.line,
                enclosing: c.enclosing,
                depth: 1,
                via: None,
                confidence: c.confidence,
                snippet: c.snippet,
            });
        } else {
            let outside_diff = !changed_file_set.is_empty() && !changed_file_set.contains(&c.path);
            let passive_type_mention =
                is_type_target && matches!(c.reason.as_str(), "return" | "param" | "local");
            // A receiver of unknown type is a guess: its callers are not the change's.
            let can_expand = !passive_type_mention
                && !unknown_receiver
                && is_expandable_caller(&c.enclosing, c.confidence)
                && visited.insert((c.enclosing.clone(), c.path.clone()));
            if can_expand {
                frontier.push((c.enclosing.clone(), c.path.clone()));
            }
            prod_map.entry(key).or_insert_with(|| CallerRef {
                path: c.path,
                line: c.line,
                enclosing: c.enclosing,
                depth: 1,
                via: None,
                confidence: c.confidence,
                reason: c.reason,
                snippet: c.snippet,
                outside_diff,
            });
        }
    }

    Ok(TargetInitOutcome::Active(Box::new(TargetBfsState {
        seed,
        prod_map,
        test_map,
        visited,
        frontier,
        lookup_total,
        unsearched_files,
        homonyms,
        unresolved_calls,
        keywords_only,
        unresolved_at,
        unclassified: hop1.unclassified.pop(),
        uses_note: hop1.uses_note,
        overload_calls,
    })))
}

/// A C++ constructor is called through its type: `User u(..)`, `T x{..}`, `make_unique<T>(..)`.
fn add_cpp_builds(
    hop1: &mut ExploreResult,
    seed: &TargetSeed,
    lang: Option<LangId>,
    known_rel: Option<&str>,
    root: &Path,
) {
    if let (Some(LangId::Cpp | LangId::C), Some((owner, member))) =
        (lang, seed.query_name.rsplit_once('.'))
        && owner.rsplit('.').next() == Some(member)
        && let Some(rel) = known_rel
        && let Ok(uses) = run_lookup(&format!("{rel} {member}"), root)
    {
        let builds = |c: &CallResult| constructs(&c.snippet, member);
        hop1.calls.extend(uses.calls.into_iter().filter(builds));
        hop1.test_calls
            .extend(uses.test_calls.into_iter().filter(builds));
        for c in cpp_builds(root, member) {
            let seen = |k: &CallResult| (&k.path, k.line) == (&c.path, c.line);
            if !hop1.calls.iter().chain(&hop1.test_calls).any(seen) {
                match c.is_test {
                    true => hop1.test_calls.push(c),
                    false => hop1.calls.push(c),
                }
            }
        }
    }
}

/// Rust keeps a field and a method of one name apart: `t.title()` calls the method, only
/// `t.title` reads the field.
fn keep_field_reads(hop1: &mut ExploreResult, seed: &TargetSeed, lang: Option<LangId>) {
    if lang == Some(LangId::Rust)
        && seed.kind == "field"
        && let Some((owner, field)) = seed.query_name.rsplit_once('.')
        && (hop1.defs.iter()).any(|d| {
            d.kind == "method"
                && d.name == field
                && (d.owner_type.as_deref()).and_then(|o| o.rsplit('.').next())
                    == owner.rsplit('.').next()
        })
    {
        let reads = |c: &CallResult| {
            let pat = format!(".{field}");
            c.snippet.match_indices(&pat).any(|(i, _)| {
                let after = &c.snippet[i + pat.len()..];
                !after.starts_with(is_ident) && !after.trim_start().starts_with(['(', ':'])
            })
        };
        let before = hop1.calls.len() + hop1.test_calls.len();
        hop1.calls.retain(reads);
        hop1.test_calls.retain(reads);
        let dropped = before - hop1.calls.len() - hop1.test_calls.len();
        hop1.total_calls = hop1.total_calls.saturating_sub(dropped);
    }
}

/// A removed type's methods declared apart (Go receivers, Rust `impl`) still name it; Rust
/// names it once, in the `impl` header that holds them.
fn removed_type_receivers(
    hop1: &ExploreResult,
    seed: &TargetSeed,
    lost_type: bool,
    root: &Path,
) -> Vec<CallerRef> {
    let mut receivers: Vec<CallerRef> = Vec::new();
    for d in (hop1.defs.iter())
        .filter(|d| lost_type && d.owner_type.as_deref() == Some(seed.query_name.as_str()))
    {
        let header = (path_lang(&d.path) == Some(LangId::Rust))
            .then(|| crate::lang::read_source_utf8_or_cp1250(&root.join(&d.path)))
            .flatten()
            .and_then(|src| {
                let rows = src.lines().take(d.start_line.saturating_sub(1)).enumerate();
                let (i, l) = rows
                    .filter(|(_, l)| l.trim_start().starts_with("impl"))
                    .last()?;
                Some((i + 1, l.trim().to_string()))
            });
        let (line, enclosing, snippet, reason) = match header {
            Some((line, l)) => (line, seed.query_name.clone(), l, "impl of the removed type"),
            None => (
                d.start_line,
                format!("{}.{}", seed.query_name, d.name),
                d.signature.clone(),
                "method of the removed type",
            ),
        };
        if !(receivers.iter()).any(|r| (&r.path, r.line) == (&d.path, line)) {
            receivers.push(CallerRef {
                path: d.path.clone(),
                line,
                enclosing,
                depth: 1,
                via: None,
                confidence: "exact",
                reason: reason.to_string(),
                snippet: format::trim_snippet(&snippet),
                outside_diff: false,
            });
        }
    }
    receivers
}

/// The note for a bare generic name (`new`, `get`) defined by several types.
fn ambiguous_generic_note(defs: &[DefResult], name: &str) -> String {
    let mut examples: Vec<String> = Vec::new();
    for d in defs {
        let q = match d.owner_type.as_deref() {
            Some(o) => format!("{o}.{}", d.name),
            None => d.name.clone(),
        };
        if !examples.contains(&q) {
            examples.push(q);
        }
        if examples.len() >= 4 {
            break;
        }
    }
    if examples.is_empty() {
        format!(
            "ambiguous bare generic name `{}` — qualify as `Type.{}` for accurate impact",
            name, name
        )
    } else {
        format!(
            "ambiguous bare generic name `{}` — qualify as `Type.{}` (matched: {})",
            name,
            name,
            examples.join(", ")
        )
    }
}

/// A target asked without a file takes the place and kind of its one type or definition, else
/// the kind of the first.
fn adopt_location(seed: &mut TargetSeed, hop1: &ExploreResult) {
    if hop1.types.len() == 1
        && let Some(t) = hop1.types.first()
    {
        seed.rel_path = Some(t.path.clone());
        seed.start_line = Some(t.start_line);
        seed.end_line = Some(t.end_line);
        seed.kind = t.kind;
    } else if let Some(t) = hop1.types.first() {
        seed.kind = t.kind;
    } else if hop1.defs.len() == 1
        && let Some(d) = hop1.defs.first()
    {
        seed.rel_path = Some(d.path.clone());
        seed.start_line = Some(d.start_line);
        seed.end_line = Some(d.end_line);
        seed.kind = def_kind(d);
    } else if let Some(d) = hop1.defs.first() {
        seed.kind = def_kind(d);
    }
}

pub(super) fn apply_hop_calls(
    state: &mut TargetBfsState,
    res: &ExploreResult,
    hop: usize,
    max_depth: usize,
    caller_sym: &str,
    caller_path: &str,
    changed_file_set: &HashSet<String>,
) {
    let hop_langs: Vec<LangId> = path_lang(caller_path).into_iter().collect();
    for c2 in res.calls.iter().chain(res.test_calls.iter()) {
        if c2.enclosing == caller_sym && c2.path == caller_path {
            continue;
        }
        if is_inside_seed(&state.seed, &c2.path, c2.line) {
            continue;
        }
        if !caller_lang_compatible(&c2.path, &hop_langs) {
            continue;
        }
        let key = (c2.path.clone(), c2.line, c2.enclosing.clone());
        if c2.is_test {
            state.test_map.entry(key).or_insert_with(|| TestRef {
                path: c2.path.clone(),
                line: c2.line,
                enclosing: c2.enclosing.clone(),
                depth: hop,
                via: Some(caller_sym.to_string()),
                confidence: c2.confidence,
                snippet: c2.snippet.clone(),
            });
        } else {
            let outside_diff = !changed_file_set.is_empty() && !changed_file_set.contains(&c2.path);
            let can_expand = hop < max_depth
                && !c2.reason.starts_with(UNKNOWN_RECEIVER)
                && is_expandable_caller(&c2.enclosing, c2.confidence)
                && state
                    .visited
                    .insert((c2.enclosing.clone(), c2.path.clone()));
            if can_expand {
                state.frontier.push((c2.enclosing.clone(), c2.path.clone()));
            }
            state.prod_map.entry(key).or_insert_with(|| CallerRef {
                path: c2.path.clone(),
                line: c2.line,
                enclosing: c2.enclosing.clone(),
                depth: hop,
                via: Some(caller_sym.to_string()),
                confidence: c2.confidence,
                reason: c2.reason.clone(),
                snippet: c2.snippet.clone(),
                outside_diff,
            });
        }
    }
}

pub(super) fn finalize_target_bfs(state: TargetBfsState, max_results: usize) -> TargetImpact {
    let mut direct_callers: Vec<CallerRef> = Vec::new();
    let mut transitive_callers: Vec<CallerRef> = Vec::new();
    for caller in state.prod_map.into_values() {
        if caller.depth <= 1 {
            direct_callers.push(caller);
        } else {
            transitive_callers.push(caller);
        }
    }
    direct_callers.sort_by(|a, b| {
        b.outside_diff
            .cmp(&a.outside_diff)
            .then(a.path.cmp(&b.path))
            .then(a.line.cmp(&b.line))
            .then(a.enclosing.cmp(&b.enclosing))
    });
    transitive_callers.sort_by(|a, b| {
        a.depth
            .cmp(&b.depth)
            .then(b.outside_diff.cmp(&a.outside_diff))
            .then(a.path.cmp(&b.path))
            .then(a.line.cmp(&b.line))
            .then(a.enclosing.cmp(&b.enclosing))
    });

    let mut tests: Vec<TestRef> = state.test_map.into_values().collect();
    tests.sort_by(|a, b| {
        a.depth
            .cmp(&b.depth)
            .then(a.path.cmp(&b.path))
            .then(a.line.cmp(&b.line))
            .then(a.enclosing.cmp(&b.enclosing))
    });

    let total_direct = direct_callers.len();
    let total_transitive = transitive_callers.len();
    let total_tests = tests.len();

    direct_callers.truncate(max_results);
    transitive_callers.truncate(max_results);
    tests.truncate(max_results);

    TargetImpact {
        target: state.seed.query_name,
        kind: state.seed.kind,
        path: state.seed.rel_path,
        start_line: state.seed.start_line,
        end_line: state.seed.end_line,
        change: state.seed.change.map(Change::as_str),
        total_direct,
        total_transitive,
        total_tests,
        unresolved_calls: state.unresolved_calls,
        unclassified_lines: 0,
        unclassified_files: 0,
        unclassified: state.unclassified,
        direct_callers,
        transitive_callers,
        tests,
        callees: Vec::new(),
        implementors: Vec::new(),
        change_lines: Vec::new(),
        change_lines_omitted: 0,
        old: state.seed.old,
        also: state.seed.also,
    }
}
