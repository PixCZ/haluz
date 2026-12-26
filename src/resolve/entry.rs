//! The public entry points: a query's root and scope, retries, and the run at one root.

use super::modes::{android_resource, spaced_key};
use super::*;

pub fn explore(req: &ExploreRequest) -> Result<String, String> {
    explore_structured(req).map(|r| r.format_text())
}

pub fn explore_structured(req: &ExploreRequest) -> Result<ExploreResult, String> {
    explore_structured_with_ceiling(req, None)
}

pub fn explore_structured_with_ceiling(
    req: &ExploreRequest,
    ceiling: Option<&Path>,
) -> Result<ExploreResult, String> {
    match split_dir_tokens(req, ceiling) {
        Some((base, dir, rest)) => explore_in_named_dir(req.with_query(rest), base, dir, ceiling),
        None => explore_query(req, ceiling),
    }
}

/// `src/resolve/ Type.run "text"`: the directory such a query names (several: the one around
/// them all), the root its answer's paths are relative to, and the rest of the query. Only words
/// outside quotes, with a separator, that are a directory under `path` or the repository root.
fn split_dir_tokens(
    req: &ExploreRequest,
    ceiling: Option<&Path>,
) -> Option<(PathBuf, PathBuf, String)> {
    if !req.query.contains(['/', '\\']) || crate::vfs::is_unc_or_device_path(&req.path) {
        return None;
    }
    let path = crate::vfs::canonicalize(&req.path).ok()?;
    if !crate::vfs::is_dir(&path) || is_broad_directory(&path) {
        return None;
    }
    let repo = find_repo_root(&path, ceiling);
    // shortcut: outside a repository `--exclude` counts from the searched directory, so a
    // narrower one would show what it hides; pass the base down when someone needs both.
    if repo.is_none() && crate::vfs::has_excludes() {
        return None;
    }
    let base = repo.unwrap_or_else(|| path.clone());
    let named = |w: &str| {
        let w = w.trim_end_matches(',');
        let dir = |root: &PathBuf| {
            let dir = root.join(w);
            crate::vfs::is_dir(&dir)
                .then(|| validate_path_within_root(&dir, root).ok())
                .flatten()
        };
        (w.contains(['/', '\\']))
            .then(|| dir(&path).or_else(|| dir(&base)))
            .flatten()
    };
    let q = req.query.as_str();
    let mut scope: Option<PathBuf> = None;
    let (mut rest, mut at) = (String::new(), 0);
    let mut quote: Option<char> = None;
    for w in q.split_whitespace() {
        // As in `split_file_token`: the `'` of `don't` opens no quoted text.
        let opened = || {
            let mut marks = w.char_indices();
            let opens = |&(i, c): &(usize, char)| {
                c == '"' || c == '\'' && (i == 0 || w[..i].ends_with('='))
            };
            marks.find(opens).map(|(_, c)| c)
        };
        let Some(c) = quote.or_else(opened) else {
            if let Some(dir) = named(w) {
                let start = w.as_ptr() as usize - q.as_ptr() as usize;
                rest.push_str(&q[at..start]);
                at = start + w.len();
                scope = match scope {
                    Some(s) => (s.ancestors().find(|a| dir.starts_with(a))).map(Path::to_path_buf),
                    None => Some(dir),
                };
            }
            continue;
        };
        let odd = w.matches(c).count() % 2 == 1;
        quote = (odd != quote.is_some()).then_some(c);
    }
    rest.push_str(&q[at..]);
    let rest = rest.trim();
    (!rest.is_empty()).then_some((base, scope?, rest.to_string()))
}

/// `req` looked up in `dir`, as with `dir` for its `path`; the paths stay relative to `base`.
fn explore_in_named_dir(
    mut req: ExploreRequest,
    base: PathBuf,
    dir: PathBuf,
    ceiling: Option<&Path>,
) -> Result<ExploreResult, String> {
    let root = find_repo_root(&dir, ceiling).unwrap_or_else(|| dir.clone());
    let rel = root.strip_prefix(&base).map(slashed).unwrap_or_default();
    if rel.is_empty() {
        req.path = dir;
        return explore_query(&req, ceiling);
    }
    // Outside a repository, or in one nested in `base`: a file named from `base` counts, and the
    // paths of the answer are the directory's own.
    let q = req.query.trim();
    let of_base = split_file_token(q, &dir).is_none() && split_file_token(q, &base).is_some();
    if !of_base {
        req.path = dir;
        if let Ok(mut res) = explore_query(&req, ceiling)
            && (!res.is_empty() || res.outline || !res.lines.is_empty())
        {
            res.prefix_paths(&rel);
            res.notes.push(format!("searched only `{rel}`"));
            return Ok(res);
        }
    }
    req.path = base;
    let mut res = explore_query(&req, ceiling)?;
    if !of_base {
        (res.notes).push(format!("no matches in `{rel}`: searched all"));
    }
    Ok(res)
}

fn explore_query(req: &ExploreRequest, ceiling: Option<&Path>) -> Result<ExploreResult, String> {
    crate::vfs::with_query_cache(|| {
        // The names of a list, and what is tried for one not found, read many of the same files.
        let root = crate::vfs::canonicalize(&req.path).unwrap_or_else(|_| req.path.clone());
        let _cache = open_scan_cache(&root, &all_extensions());
        let lookup = || explore_with_retry(req, ceiling);
        let mut res = crate::lang::with_kept_parses(lookup)?.of_one_name();
        res.count_unclassified();
        // Relative to what the answer's paths are.
        let base = find_repo_root(&root, ceiling).unwrap_or(root);
        let unread = crate::vfs::unread_note(&base, res.scope_note.as_deref());
        for note in [crate::vfs::exclude_note(), unread].into_iter().flatten() {
            res.scope_note = Some(match res.scope_note.take() {
                Some(prev) => format!("{prev}; {note}"),
                None => note,
            });
        }
        Ok(res)
    })
}

/// The answer, with what the caller should know about how the query was read.
pub(super) fn explore_with_retry(
    req: &ExploreRequest,
    ceiling: Option<&Path>,
) -> Result<ExploreResult, String> {
    if let Some(in_range) = explore_line_range(req, ceiling) {
        return in_range;
    }
    let mut res = explore_retried(req, ceiling)?.of_one_name();
    // What a name alone gets beyond the lookup where the others were found: the repository
    // around a subdirectory, a component's other spelling, the only similar name.
    for name in std::mem::take(&mut res.missing) {
        match explore_retried(&req.with_query(name.clone()), ceiling) {
            Ok(found) if found.outline => res.notes.push(file_among_names(&name)),
            // Text of the named file is no definition or use of the name.
            Ok(found) if found.result_kind == ResultKind::TextMatches => res.missing.push(name),
            Ok(found) => {
                if found.is_empty() {
                    res.missing.push(name);
                } else if let Some(note) = &found.scope_note
                    && found.scope_note != res.scope_note
                {
                    res.notes.push(format!("`{name}`: {note}"));
                }
                res.absorb(found.of_one_name());
            }
            Err(e) => res.notes.push(format!("`{name}`: {e}")),
        }
    }
    // A word the answer lists was searched after all (`src/app.go find`); a text match read
    // the query as its words.
    // A member row of a listed type (`Repo Find`) is not that word searched.
    let listed = |w: &String| {
        let is = |n: &str| n.eq_ignore_ascii_case(w);
        let member = |d: &DefResult| {
            (res.types.iter()).any(|t| d.owner_type.as_deref() == Some(t.name.as_str()))
        };
        res.defs.iter().any(|d| is(&d.name) && !member(d)) || res.types.iter().any(|t| is(&t.name))
    };
    // A named file's path is no words of the query, with spaces either.
    let root = crate::vfs::canonicalize(&req.path).unwrap_or_else(|_| req.path.clone());
    let named_file = split_file_token(req.query.trim(), &root);
    let query = (named_file.as_ref()).map_or(req.query.trim(), |(.., rest)| rest.as_str());
    let skipped: Vec<String> = match res.result_kind {
        ResultKind::TextMatches => Vec::new(),
        _ => (skipped_fillers(query).into_iter())
            .filter(|w| !listed(w))
            .collect(),
    };
    // A capitalized stop word that names a definition was a name after all (`Execute ExecuteC
    // Find`): it is searched like the rest, beside the file the query prefers. A lower-case
    // one may be a word of a request (`save method`, `find callers of X`) and keeps the note.
    let words = query.split_whitespace();
    let file = (named_file.as_ref())
        .map(|(_, f, _)| slashed(f.strip_prefix(&root).unwrap_or(f)))
        .or_else(|| {
            let path = |w: &&str| w.contains(['/', '\\']) && w.contains('.');
            words.clone().find(path).map(str::to_string)
        });
    let list = words.count() <= MAX_EXACT_TERMS
        && !opens_with_filler(query)
        && res.total_defs + res.total_calls > 0;
    let mut unsearched = Vec::new();
    for w in skipped {
        // A member of a type the answer lists (`Repo Find`) is asked for as that member.
        let of_listed = (res.defs.iter())
            .filter(|d| d.name.eq_ignore_ascii_case(&w))
            .filter_map(|d| d.owner_type.as_deref())
            .find(|o| res.types.iter().any(|t| t.name == *o));
        let name = of_listed.map_or_else(|| w.clone(), |o| format!("{o}.{w}"));
        let alone =
            req.with_query((file.as_ref()).map_or_else(|| name.clone(), |f| format!("{f} {name}")));
        let named = (list && starts_uppercase(&w))
            .then(|| explore_retried(&alone, ceiling).ok())
            .flatten()
            // The word itself, found where the rest was: not a similar name, not a wider scope.
            .filter(|n| {
                let is = |name: &str| name.eq_ignore_ascii_case(&w);
                n.scope_note == res.scope_note
                    && n.result_kind != ResultKind::TextMatches
                    && (n.defs.iter().any(|d| is(&d.name)) || n.types.iter().any(|t| is(&t.name)))
            });
        match named {
            Some(named) => res.absorb(named.of_one_name()),
            None => unsearched.push(w),
        }
    }
    if !res.missing.is_empty() {
        res.notes.push(not_found(&res.missing));
    }
    if !unsearched.is_empty() {
        res.notes.push(format!(
            "not searched, read as filler: {}; ask for one alone or as `Type.name`",
            quoted(&unsearched)
        ));
    }
    Ok(res)
}

fn quoted(names: &[String]) -> String {
    let names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    names.join(", ")
}

pub(super) fn not_found(names: &[String]) -> String {
    format!("not found: {}", quoted(names))
}

/// A bare file name in a list: its outline would bury the names' answers.
pub(super) fn file_among_names(name: &str) -> String {
    format!("`{name}` is a file: ask for it alone, or by its path beside names")
}

/// `src/app.go:25-33` (what an outline's rows and a cut source invite): the file's definitions
/// on those lines and, unless locations alone are asked for, the lines themselves.
fn explore_line_range(
    req: &ExploreRequest,
    ceiling: Option<&Path>,
) -> Option<Result<ExploreResult, String>> {
    let (file, spec) = req.query.trim().rsplit_once(':')?;
    let (from, to) = spec.split_once('-').unwrap_or((spec, spec));
    let (from, to) = (from.parse::<usize>().ok()?, to.parse::<usize>().ok()?);
    // `:0` is the first line, `5-2` is `2-5`.
    let (from, to) = (from.min(to).max(1), from.max(to).max(1));
    // The whole outline, cut to the lines and only then to the outline's ceiling: the lines
    // asked for may lie past it.
    let outline = ExploreRequest {
        query: file.to_string(),
        path: req.path.clone(),
        max_results: 1_000_000,
        include_source: req.include_source,
    };
    let mut res = match explore_retried(&outline, ceiling) {
        Ok(res) if res.outline => res,
        // A file that is missing or cannot be read says so, as it does without the lines.
        Err(e) if looks_like_file_path(file) => return Some(Err(e)),
        _ => return None,
    };
    res.types
        .retain(|t| t.start_line <= to && from <= t.end_line);
    res.defs
        .retain(|d| d.start_line <= to && from <= d.end_line);
    for t in &mut res.types {
        // Beside the lines themselves the names would only repeat them.
        (t.fields).retain(|f| !req.include_source && from <= f.line && f.line <= to);
    }
    res.calls.clear();
    res.test_calls.clear();
    res.total_defs = res.types.len() + res.defs.len();
    res.types.truncate(MIN_OUTLINE_RESULTS);
    res.defs.truncate(MIN_OUTLINE_RESULTS - res.types.len());
    res.total_types = res.types.len();
    res.total_calls = 0;
    res.max_results = MIN_OUTLINE_RESULTS;
    res.truncated_defs.clear();
    let which = match from == to {
        true => format!("line {from}"),
        false => format!("lines {from}-{to}"),
    };
    if !req.include_source {
        res.notes.push(format!(
            "{which}: the definitions there; their source comes with a name (`Type.name`)"
        ));
        return Some(Ok(res));
    }
    let text = (res.outline_file.as_deref())
        .and_then(read_source_utf8_or_cp1250)
        .unwrap_or_default();
    let wanted = (to - from).saturating_add(1);
    res.lines = (text.lines().enumerate())
        .skip(from - 1)
        .take(wanted.min(MAX_TOTAL_SOURCE_LINES))
        .map(|(i, l)| (i + 1, l.to_string()))
        .collect();
    let last = res.lines.last().map_or(from, |(n, _)| *n);
    let end = to.min(text.lines().count());
    if res.lines.is_empty() {
        res.notes
            .push(format!("{which}: `{file}` has {end} line(s)"));
    } else if last < end {
        res.notes.push(format!(
            "{which}: {from}-{last} shown; the rest is `{file}:{}-{end}`",
            last + 1
        ));
    }
    Some(Ok(res))
}

fn explore_retried(req: &ExploreRequest, ceiling: Option<&Path>) -> Result<ExploreResult, String> {
    let res = explore_scoped(req, ceiling)?;
    // `ClickUp` with only `ClickUpClient` to suggest: answer for it instead of costing a
    // second round. Only a name the query starts (case aside), never a typo or a shared word.
    // shortcut: suggestions scan 30 files, so a same-prefix name further on can be missed.
    let q = req.query.trim();
    if res.total_defs == 0
        && res.total_calls == 0
        && let [only] = res.suggestions.as_slice()
        && is_identifier(q)
        && is_identifier(only)
        && only.to_lowercase().starts_with(&q.to_lowercase())
    {
        let retry_req = req.with_query(only.clone());
        if let Ok(mut retry) = explore_scoped(&retry_req, ceiling)
            && (retry.total_defs > 0 || retry.total_calls > 0)
        {
            let note = format!("no `{q}`; showing `{only}`, the only similar name found");
            retry.scope_note = Some(match retry.scope_note {
                Some(prev) => format!("{note}; {prev}"),
                None => note,
            });
            return Ok(retry);
        }
    }
    // Vue, Svelte: `<router-link>` and `<RouterLink>` name one component. No file spells the
    // kebab form here; where some do, `symbol_candidates` adds the files of the other one.
    let tag = q.trim_start_matches('<').trim_end_matches('>');
    if res.total_defs == 0
        && res.total_calls == 0
        && tag.contains('-')
        && tag.starts_with(|c: char| c.is_ascii_lowercase())
        && (tag.chars()).all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')
    {
        let pascal = crate::lang::web::pascal_case(tag);
        let retry_req = req.with_query(pascal.clone());
        // Only a component: `max-results` is no spelling of a class `MaxResults`.
        let sfc = |p: &String| p.ends_with(".vue") || p.ends_with(".svelte");
        if let Ok(mut retry) = explore_scoped(&retry_req, ceiling)
            && ((retry.defs.iter().map(|d| &d.path))
                .chain(retry.types.iter().map(|t| &t.path))
                .chain(retry.calls.iter().map(|c| &c.path))
                .any(sfc))
        {
            retry.notes.push(format!(
                "no `{tag}`; showing `{pascal}`, the same component's other spelling"
            ));
            return Ok(retry);
        }
    }
    Ok(res)
}

pub const CODE_EXPLORE_USAGE_HINT: &str = "\
`code_explore` usage — pass a code/config/text query (not prose):\n\
- Symbol / method / overload: `Name`, `Type.method`, `Type.method(ArgType)`\n\
- Multi-term (up to 6): `TypeA TypeB Type.method`\n\
- File outline / its lines / prefer file: `src/path/file.ext`, `src/path/file.ext:10-40`, `src/path/file.ext SymA SymB`\n\
- Web / config / SQL / literal text: `.class-name`, `<tag-name>`, `a.b.key`, `dbo.Table`, `\"exact text\"` (`\"a\" \"b\"`)\n\
- Impact (blast radius — callers + tests): `impact [depth=1..3] <Type.method|Symbol|file:a-b|file>...`, `impact diff:FILE` or `impact <unified diff>`\n\
- Params: `query` (required), `path` (optional repo root/subdir), `max_results` (1..200, default 20), `include_source` (bool, default true; false = locations only), `include_calls` (bool, default true; false = defs only)";

pub(super) fn explore_scoped(
    req: &ExploreRequest,
    ceiling: Option<&Path>,
) -> Result<ExploreResult, String> {
    let trimmed = req.query.trim();
    if trimmed.is_empty() {
        return Err(format!(
            "query must not be empty\n\n{CODE_EXPLORE_USAGE_HINT}"
        ));
    }
    if matches!(trimmed, "?" | "--help" | "-h") {
        return Err(CODE_EXPLORE_USAGE_HINT.to_string());
    }
    if crate::vfs::is_unc_or_device_path(&req.path) {
        return Err("access denied: network/UNC paths are not allowed".to_string());
    }
    if !crate::vfs::exists(&req.path) {
        return Err(format!("path does not exist: {}", req.path.display()));
    }

    let canon = crate::vfs::canonicalize(&req.path).unwrap_or_else(|_| req.path.clone());
    if crate::vfs::is_dir(&canon) && is_broad_directory(&canon) {
        return Err(format!(
            "refusing to scan broad directory `{}` (home directory or filesystem root); pass a project directory in `path`",
            plain_path(&canon)
        ));
    }

    if crate::vfs::is_file(&canon) {
        let Some(parent) = canon.parent() else {
            return Err(format!("invalid file path `{}`", req.path.display()));
        };
        let file_label = canon
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("file")
            .to_string();
        if is_broad_directory(parent) {
            crate::vfs::name_file(&req.path, &canon, &canon)?;
            // A file directly in `$HOME` or `/`: scan just that file, as before expansion existed.
            let mut res = explore_at_root(req, &canon, Some(&canon))?;
            if !res.outline {
                res = or_text_in_file(res, req, &canon, &canon)?;
            }
            res.scope_note = Some(format!(
                "searched only file `{file_label}` (its directory is too broad to scan)"
            ));
            return Ok(res);
        }
        let mut expanded_root =
            find_repo_root(parent, ceiling).unwrap_or_else(|| parent.to_path_buf());
        // The walk skips hidden entries below its root, so a file under `.config/` etc. would
        // vanish from its own results; root the walk at its directory instead.
        let hidden_below_root = canon.strip_prefix(&expanded_root).is_ok_and(|rel| {
            rel.parent().is_some_and(|dirs| {
                dirs.components()
                    .any(|c| c.as_os_str().to_string_lossy().starts_with('.'))
            })
        });
        if is_broad_directory(&expanded_root) || hidden_below_root {
            expanded_root = parent.to_path_buf();
        }
        // Pinned: the named file counts even when `--exclude` or an ignore rule hides it.
        crate::vfs::name_file(&req.path, &canon, &expanded_root)?;
        let mut res = crate::search::with_pinned_file(&canon, || {
            explore_at_root(req, &expanded_root, Some(&canon))
        })?;
        // An outline without definitions is the answer to a file's name, not a miss.
        if !res.outline {
            res = or_text_in_file(res, req, &expanded_root, &canon)?;
        }
        res.scope_note = Some(format!(
            "expanded from file `{file_label}` to `{}`",
            plain_path(&expanded_root)
        ));
        note_unread_file(&mut res, &canon);
        return Ok(res);
    }

    if let Some(repo_root) = find_repo_root(&canon, ceiling)
        && repo_root != canon
    {
        let sub_rel = canon
            .strip_prefix(&repo_root)
            .map(slashed)
            .unwrap_or_else(|_| req.path.display().to_string());
        let at_repo_root = || {
            let mut res = explore_at_root(req, &repo_root, None)?;
            let note = format!(
                "the file is named from the repository root: searched `{}`, not only `{sub_rel}`",
                plain_path(&repo_root)
            );
            res.scope_note = Some(match res.scope_note.take() {
                Some(prev) => format!("{note}; {prev}"),
                None => note,
            });
            Ok(res)
        };
        // `src/lang/go.rs go_tparams` in `src`: the file is named from the repository root. A
        // file of the subdirectory comes first, also one with a space in its name.
        let whole = for_path(Path::new(trimmed))
            .is_some()
            .then(|| repo_root.join(trimmed))
            .filter(|f| crate::vfs::is_file(f));
        if !crate::vfs::is_file(&canon.join(trimmed))
            && split_file_token(trimmed, &canon).is_none()
            && let Some(named) =
                whole.or_else(|| split_file_token(trimmed, &repo_root).map(|(asked, ..)| asked))
        {
            // A bare `index.ts` of a package is not the one at the repository root.
            let name = (named.file_name()).map_or_else(String::new, |n| n.to_string_lossy().into());
            let bare = !["/", "\\"]
                .iter()
                .any(|s| trimmed.contains(&format!("{s}{name}")));
            if !bare || files_named(&canon, &name, true).is_empty() {
                return at_repo_root();
            }
        }
        let mut res = match explore_at_root(req, &canon, None) {
            // A file path may be relative to the repository root rather than the subdirectory.
            Err(e) => return at_repo_root().map_err(|_: String| e),
            Ok(r) => r,
        };
        let is_outline = looks_like_file_path(req.query.trim()) && {
            let qp = Path::new(req.query.trim());
            let c = if qp.is_absolute() {
                qp.to_path_buf()
            } else {
                canon.join(qp)
            };
            crate::vfs::is_file(&c) && for_path(&c).is_some()
        };
        if res.total_defs == 0 && res.total_calls == 0 && !is_outline {
            let mut retry = explore_at_root(req, &repo_root, None)?;
            if retry.total_defs > 0 || retry.total_calls > 0 {
                retry.scope_note = Some(format!(
                    "no matches in subdirectory `{sub_rel}`, expanded to repository root `{}`",
                    plain_path(&repo_root)
                ));
                return Ok(retry);
            }
        }
        res.prefix_paths(&sub_rel);
        res.scope_note = Some(format!(
            "searched subdirectory `{sub_rel}` (repository root: `{}`)",
            plain_path(&repo_root)
        ));
        return Ok(res);
    }

    explore_at_root(req, &canon, None)
}

/// Looks `req` up in exactly `req.path`, a canonical directory: result paths stay relative to
/// it, with no repository-root expansion or prefixing.
pub(crate) fn explore_in_root(req: &ExploreRequest) -> Result<ExploreResult, String> {
    explore_at_root(req, &req.path, None)
}

/// One output format on every OS; on Unix `\\` is a legal file-name byte, so it stays.
pub(crate) fn slashed(path: &Path) -> String {
    let s = path.display().to_string();
    if cfg!(windows) {
        s.replace('\\', "/")
    } else {
        s
    }
}

/// Path for messages: Windows canonical paths carry a `\\?\` prefix that means nothing to a user.
pub(crate) fn plain_path(path: &Path) -> String {
    let s = path.display().to_string();
    match s.strip_prefix(r"\\?\") {
        // `\\?\UNC\server\share` is a network path: it needs more than the prefix removed.
        Some(rest) if !rest.starts_with("UNC\\") => rest.to_string(),
        _ => s,
    }
}

pub(crate) fn is_broad_directory(canon: &Path) -> bool {
    if canon.parent().is_none() {
        return true;
    }
    for var in ["HOME", "USERPROFILE"] {
        if let Ok(home) = std::env::var(var)
            && !home.trim().is_empty()
            && let Ok(canon_home) = crate::vfs::canonicalize(Path::new(&home))
            && canon == canon_home
        {
            return true;
        }
    }
    false
}

pub(crate) fn find_repo_root(start_dir: &Path, ceiling: Option<&Path>) -> Option<PathBuf> {
    let canon_ceiling = ceiling.and_then(|c| crate::vfs::canonicalize(c).ok());
    let mut dirs = Vec::new();
    for dir in start_dir.ancestors() {
        if is_broad_directory(dir) {
            break;
        }
        dirs.push(dir);
        if canon_ceiling.as_deref() == Some(dir) {
            break;
        }
    }
    // An outer git repository goes before a nearer `.hg` or `.svn`, which a commit can add.
    let nearest = |is_root: fn(&Path) -> bool| dirs.iter().find(|d| is_root(d));
    nearest(crate::vfs::is_git_root)
        .or_else(|| nearest(crate::vfs::is_hg_or_svn_root))
        .map(|d| d.to_path_buf())
}

pub(super) fn explore_at_root(
    req: &ExploreRequest,
    root: &Path,
    orig_file: Option<&Path>,
) -> Result<ExploreResult, String> {
    // `valid?` / `save!` are Ruby/Elixir names, but `User?` (nullable) and `my_macro!` (Rust)
    // mean the bare name: types go straight to the bare name, members retry without the suffix
    // when the literal name finds nothing.
    // shortcut: a Rust `my_macro!` query still pays a second pass; skip it per language if slow.
    let q = req.query.trim();
    if let Some(stripped) = q.strip_suffix(['?', '!'])
        && stripped.starts_with(|c: char| c.is_uppercase())
        && is_identifier(stripped)
    {
        let bare = req.with_query(stripped.to_string());
        return explore_at_root_once(&bare, root, orig_file);
    }
    // `gradle.properties version`: the key of the named configuration file, not a code symbol
    // of the same name (`a.version()`); so with an Android
    // resource (`R.layout.main`) and a key with spaces (`common.New API key`).
    if orig_file
        .and_then(for_path)
        .is_some_and(|l| l.id.is_config())
        || android_resource(q).is_some()
        || spaced_key(q).is_some()
    {
        let mut session = QuerySession::new(root.to_path_buf());
        session.prefer_path = orig_file.map(Path::to_path_buf);
        if let Some(cfg) = session.config_key_lookup(q, q, req.max_results, req.include_source)? {
            return Ok(cfg);
        }
    }
    let res = explore_at_root_once(req, root, orig_file)?;
    if res.total_defs == 0
        && res.total_calls == 0
        && let Some(stripped) = q.strip_suffix(['?', '!'])
        && !stripped.is_empty()
    {
        let retry = req.with_query(stripped.to_string());
        return explore_at_root_once(&retry, root, orig_file);
    }
    // `UserMapper.selectById`: the Java method, plus its `<select id>` in the mapper XML.
    if res.total_defs > 0
        && let Some((owner, member)) = q.split_once('.')
        && !member.contains('.')
        && ["Mapper", "Dao", "DAO"].iter().any(|s| owner.ends_with(s))
    {
        let mut session = QuerySession::new(root.to_path_buf());
        if let Some(xml) = session.mapper_xml_defs(req, owner, member)? {
            let mut res = res;
            res.absorb(xml);
            return Ok(res);
        }
    }
    // `Domain.DomainBuilder`: the builder Lombok writes for `@Builder class Domain`.
    if res.total_defs == 0 && res.total_calls == 0 {
        let mut session = QuerySession::new(root.to_path_buf());
        if let Some(builder) = session.lombok_builder_lookup(req)? {
            return Ok(builder);
        }
    }
    // Nothing in the code: a configuration key (`server.port`) or a job, bean or class named
    // in YAML / XML / `.properties`.
    if res.total_defs == 0 && res.total_calls == 0 {
        let mut session = QuerySession::new(root.to_path_buf());
        session.prefer_path = orig_file.map(Path::to_path_buf);
        if let Some(cfg) = session.config_key_lookup(
            &req.query,
            &req.query,
            req.max_results,
            req.include_source,
        )? {
            let mut cfg = cfg;
            // The code may still name it (`settings.retries`); of `server.port` only `port`.
            if req.query.trim().chars().all(is_ident) {
                cfg.unclassified = res.unclassified;
                let rows = cfg.calls.iter().chain(&cfg.test_calls);
                let told: Vec<_> = (rows.map(|c| (path_under(root, &c.path), c.line)))
                    .chain((cfg.defs.iter()).map(|d| (path_under(root, &d.path), d.start_line)))
                    .collect();
                for left in &mut cfg.unclassified {
                    told.iter().for_each(|(p, line)| left.account(p, *line));
                }
            }
            return Ok(cfg);
        }
    }
    Ok(res)
}

/// Says so in the answer when the file a query or `path` names could not be read.
pub(super) fn note_unread_file(res: &mut ExploreResult, file: &Path) {
    if let Some(note) = crate::search::unread_file_note(file) {
        crate::vfs::note_unread_named(file);
        res.scope_note = Some(match res.scope_note.take() {
            Some(prev) => format!("{note}; {prev}"),
            None => note,
        });
    }
}

/// `res`, or when it found nothing, the lines of `file` with the query's text
/// (`src/java.rs instanceof_expression`: no symbol, but text of the named file).
fn or_text_in_file(
    res: ExploreResult,
    req: &ExploreRequest,
    root: &Path,
    file: &Path,
) -> Result<ExploreResult, String> {
    // A `path` like `.env` or `server.key` is no source file: its text is not shown.
    if res.total_defs > 0 || res.total_calls > 0 || for_path(file).is_none() {
        return Ok(res);
    }
    let text = QuerySession::new(root.to_path_buf()).try_literal_phrase_search(
        &format!("\"{}\"", req.query.trim()),
        Some(file),
        req.max_results,
        req.include_source,
    )?;
    Ok(text.unwrap_or(res))
}

/// Up to 20 files called `name` under `root`, relative to it: source files, or also those haluz
/// does not parse.
fn files_named(root: &Path, name: &str, source_only: bool) -> Vec<PathBuf> {
    let rel = |p: &Path| p.strip_prefix(root).unwrap_or(p).to_path_buf();
    if crate::vfs::is_broker_active() {
        (crate::vfs::walk_files(root, source_only, &[]).iter())
            .filter(|p| p.file_name() == Some(std::ffi::OsStr::new(name)))
            .take(20)
            .map(|p| rel(p))
            .collect()
    } else {
        (crate::vfs::walk_builder(root, source_only).build())
            .filter_map(Result::ok)
            .filter(|e| e.file_type().is_some_and(|t| t.is_file()))
            .filter(|e| e.file_name() == name)
            .take(20)
            .map(|e| rel(e.path()))
            .collect()
    }
}

/// Words in the longest path tried as one: a pasted text costs time by its length, not its cube.
pub(crate) const MAX_PATH_WORDS: usize = 32;

/// The first word of `q` outside quotes, or run of words (`db/Stored Procedures/a.sql`), that
/// names an existing source file under `root` (as named and resolved), and the rest of the query
/// in its order. None when there is no such word or nothing beside it.
fn split_file_token(q: &str, root: &Path) -> Option<(PathBuf, PathBuf, String)> {
    let mut at = 0;
    while let Some(skip) = q[at..].find(|c: char| !c.is_whitespace()) {
        let start = at + skip;
        let len = q[start..].find(char::is_whitespace);
        let end = len.map_or(q.len(), |l| start + l);
        let token = &q[start..end];
        // `"in src/a.rs"`, `[title='in src/a.rs']`: quoted text; the `'` of `don't` opens none.
        let quote = token
            .char_indices()
            .find(|&(i, c)| c == '"' || c == '\'' && (i == 0 || token[..i].ends_with('=')));
        if let Some((i, c)) = quote
            && let Some(close) = q[start + i + 1..].find(c)
        {
            at = start + i + 1 + close + 1;
            continue;
        }
        // The longest run first: `My Dir/a.rs` before `My`.
        let gaps = q[start..].match_indices(char::is_whitespace);
        let ends = (gaps.map(|(i, _)| start + i)).chain([q.len()]);
        let ends: Vec<usize> = ends.take(MAX_PATH_WORDS).collect();
        let named = ends.into_iter().rev().find_map(|e| {
            let run = &q[start..e];
            let file = root.join(run);
            (for_path(Path::new(run)).is_some() && crate::vfs::is_file(&file))
                .then(|| validate_path_within_root(&file, root).ok())
                .flatten()
                .map(|safe| (file, safe, e))
        });
        if let Some((file, safe, e)) = named {
            let rest = format!("{} {}", q[..start].trim_end(), q[e..].trim_start());
            return (!rest.trim().is_empty()).then(|| (file, safe, rest.trim().to_string()));
        }
        at = end;
    }
    None
}

pub(super) fn explore_at_root_once(
    req: &ExploreRequest,
    root: &Path,
    orig_file: Option<&Path>,
) -> Result<ExploreResult, String> {
    let orig_parent = orig_file.and_then(Path::parent);
    let trimmed_q = req.query.trim();
    // A path with spaces counts only when that file exists, before any of its words does.
    let spaced_file = trimmed_q.contains(char::is_whitespace)
        && for_path(Path::new(trimmed_q)).is_some()
        && (crate::vfs::is_file(&root.join(trimmed_q))
            || orig_parent.is_some_and(|p| crate::vfs::is_file(&p.join(trimmed_q))));
    // `src/app.go Type.run Type.stop`: an existing source file and what to look up in it.
    if !spaced_file && let Some((asked, safe, rest)) = split_file_token(trimmed_q, root) {
        crate::vfs::name_file(&asked, &safe, root)?;
        let rest_req = req.with_query(rest);
        // `src/a.rs "boot"`: the text of the named file; elsewhere only when it has none.
        let quoted = ['"', '\''].iter().any(|&q| {
            rest_req.query.len() > 1 && rest_req.query.starts_with(q) && rest_req.query.ends_with(q)
        });
        if quoted
            && let Some(mut res) = QuerySession::new(root.to_path_buf()).try_literal_phrase_search(
                &rest_req.query,
                Some(&safe),
                req.max_results,
                req.include_source,
            )?
        {
            note_unread_file(&mut res, &safe);
            return Ok(res);
        }
        // Through `explore_at_root`, so a key in the named config file is found too. Pinned:
        // a named file counts even when `--exclude` or an ignore rule hides it.
        let res = crate::search::with_pinned_file(&safe, || {
            explore_at_root(&rest_req, root, Some(&safe))
        })?;
        let mut res = or_text_in_file(res, &rest_req, root, &safe)?;
        // A name not found is asked for again alone, in this file as here.
        let file = slashed(safe.strip_prefix(root).unwrap_or(&safe));
        for name in &mut res.missing {
            *name = format!("{file} {name}");
        }
        note_unread_file(&mut res, &safe);
        return Ok(res);
    }
    let note_only = |note: String| {
        let session = QuerySession::new(root.to_path_buf());
        let (max, source) = (req.max_results, req.include_source);
        let found = Answer::default();
        let mut res = session.build_result(trimmed_q, trimmed_q, max, source, found);
        res.scope_note = Some(note);
        res
    };
    // `client.py` for `pkg/client.py`: a bare file name finds the file.
    if !trimmed_q.contains(['/', '\\', ' '])
        && looks_like_file_path(trimmed_q)
        && !crate::vfs::exists(&root.join(trimmed_q))
        && orig_parent.is_none_or(|p| !crate::vfs::exists(&p.join(trimmed_q)))
    {
        match files_named(root, trimmed_q, true).as_slice() {
            [one] => {
                let rel = req.with_query(one.display().to_string());
                return explore_at_root_once(&rel, root, orig_file);
            }
            [] => {}
            many => {
                return Ok(note_only(format!(
                    "`{trimmed_q}` is {} files; ask for one by its path: {}.",
                    many.len(),
                    many.iter()
                        .map(|p| slashed(p))
                        .collect::<Vec<_>>()
                        .join(", ")
                )));
            }
        }
    }
    // `application.properties`, `pom.xml`: a file haluz does not parse. Say where it is, not `0`.
    if !trimmed_q.contains(['/', '\\', ' '])
        && for_path(Path::new(trimmed_q)).is_none()
        && let Some((stem, ext)) = trimmed_q.rsplit_once('.')
        && !stem.is_empty()
        && stem.starts_with(|c: char| c.is_lowercase())
        && matches!(
            ext,
            "properties"
                | "xml"
                | "yml"
                | "yaml"
                | "json"
                | "toml"
                | "ini"
                | "cfg"
                | "conf"
                | "gradle"
                | "kts"
                | "txt"
                | "md"
                | "env"
                | "lock"
                | "csv"
                | "tf"
        )
    {
        let found: Vec<String> = (files_named(root, trimmed_q, false).iter())
            .map(|p| slashed(p))
            .collect();
        if !found.is_empty() {
            return Ok(note_only(format!(
                "`{trimmed_q}` is not a language haluz parses (no outline). Found: {}. Read it directly.",
                found.join(", ")
            )));
        }
    }
    if spaced_file || looks_like_file_path(trimmed_q) {
        let q_path = Path::new(trimmed_q);
        let candidate = if q_path.is_absolute() {
            q_path.to_path_buf()
        } else {
            let direct = root.join(q_path);
            if crate::vfs::exists(&direct) {
                direct
            } else if let Some(p) = orig_parent {
                p.join(q_path)
            } else {
                direct
            }
        };
        if crate::vfs::exists(&candidate) {
            let safe_path = validate_path_within_root(&candidate, root)?;
            if crate::vfs::is_file(&safe_path) && for_path(&safe_path).is_some() {
                crate::vfs::name_file(&candidate, &safe_path, root)?;
                let mut session = QuerySession::new(root.to_path_buf());
                return session.explore_file_outline(
                    &req.query,
                    &safe_path,
                    req.max_results,
                    req.include_source,
                );
            }
        } else if trimmed_q.contains("..") {
            return Err(format!("access denied or file not found: `{trimmed_q}`"));
        } else if (trimmed_q.contains('/') || trimmed_q.contains('\\'))
            && for_path(q_path).is_some()
        {
            // A source path that does not exist must not fall through to a fuzzy text search.
            return Err(format!("file not found: `{trimmed_q}`"));
        }
    }

    let parsed = parse_query(&req.query);
    let mut session = QuerySession::new(root.to_path_buf());
    session.prefer_path = orig_file.map(Path::to_path_buf);
    if attribute_phrases(&req.query).is_some()
        && let Some(lit) = session.try_literal_phrase_search(
            &req.query,
            None,
            req.max_results,
            req.include_source,
        )?
    {
        return Ok(lit);
    }

    match parsed {
        ParsedQuery::Qualified {
            owner_type,
            symbol,
            arg_types,
        } => {
            let mut res = session.explore_qualified(
                &req.query,
                &req.query,
                owner_type.as_deref(),
                &symbol,
                arg_types.as_deref(),
                req.max_results,
                req.include_source,
            )?;
            // `Store.save` where `Store` is `import { Storage as Store }`.
            if res.total_defs == 0
                && let Some(owner) = owner_type.as_deref()
                && let Some(orig) = session.import_alias_target(owner)?
            {
                res = session.explore_symbol(
                    &req.query,
                    Some(&orig),
                    &symbol,
                    arg_types.as_deref(),
                    false,
                    req.max_results,
                    req.include_source,
                )?;
                res.query = format!("{} (`{owner}` is an import alias of `{orig}`)", req.query);
            }
            // `dbo.Orders`: a table or view is a type under its schema, not a member of it. One
            // created without a schema answers where SQL uses the name under that schema. A
            // same-named type of another language beside it is left to the lookup below.
            if res.total_defs == 0
                && arg_types.is_none()
                && let Some(owner) = owner_type.as_deref()
                && session.files.values().any(|f| f.lang == LangId::Sql)
            {
                // Uncut: the table may come after `max_results` same-named types.
                let named = session.explore_single_ident(
                    &req.query,
                    &symbol,
                    false,
                    1_000_000,
                    req.include_source,
                )?;
                let created = |schema: Option<Option<&str>>| -> Vec<(String, usize)> {
                    let sql = session.files.iter().filter(|(_, f)| f.lang == LangId::Sql);
                    sql.flat_map(|(p, f)| f.types.iter().map(move |t| (p, t)))
                        .filter(|(_, t)| {
                            t.name.eq_ignore_ascii_case(&symbol)
                                && match (schema, &t.schema) {
                                    (None, _) | (Some(None), None) => true,
                                    (Some(Some(s)), Some(of)) => of.eq_ignore_ascii_case(s),
                                    _ => false,
                                }
                        })
                        .map(|(p, t)| (session.rel_path(p), t.span.start_line))
                        .collect()
                };
                let mut tables = created(Some(Some(owner)));
                let named_so = (res.calls.iter().chain(&res.test_calls))
                    .any(|c| c.reason.ends_with("(schema)") || is_sql_change(&c.reason));
                if tables.is_empty() && named_so {
                    tables = created(Some(None));
                }
                let any_table = created(None);
                let at = |t: &TypeResult| (t.path.clone(), t.start_line);
                let only_sql = named.types.iter().all(|t| any_table.contains(&at(t)));
                let mut types = named.types;
                types.retain(|t| tables.contains(&at(t)));
                types.truncate(req.max_results);
                if !types.is_empty() && (only_sql || res.total_calls > 0) {
                    for left in &mut res.unclassified {
                        for t in &types {
                            left.account(&path_under(&session.root, &t.path), t.start_line);
                        }
                    }
                    res.total_types = types.len();
                    res.total_defs += types.len();
                    res.types = types;
                    res.suggestions.clear();
                }
            }
            // Scala `lazy val Orders = TableQuery[Orders]` beside `class Orders`: a use names both.
            let twin_val = res.total_calls == 0
                && session.named_members(&symbol).any(|(f, s)| {
                    f.lang == LangId::Scala
                        && s.kind == SymbolKind::Variable
                        && s.owner_type == owner_type
                });
            // `Storage.Builder`: a nested type, not a member.
            if (res.total_defs == 0 || twin_val)
                && (res.total_calls == 0 || session.kotlin_nested(owner_type.as_deref(), &symbol))
                && arg_types.is_none()
                && starts_uppercase(&symbol)
            {
                let nested = session.explore_single_ident(
                    &req.query,
                    &symbol,
                    false,
                    req.max_results,
                    req.include_source,
                )?;
                let mut nested = nested;
                let mut rivals: HashSet<String> = HashSet::new();
                // `StatusA.Converter`: only the `Converter` that sits inside `StatusA`.
                if let Some(owner) = owner_type.as_deref() {
                    let mut owner_spans: Vec<(String, usize, usize)> = Vec::new();
                    for (path, facts) in &session.files {
                        let inside =
                            |t: &&TypeDef| t.name == owner || ruby::written_in(facts, t, owner);
                        for t in facts.types.iter().filter(inside) {
                            owner_spans.push((
                                session.rel_path(path),
                                t.span.start_line,
                                t.span.end_line,
                            ));
                        }
                    }
                    if !owner_spans.is_empty() {
                        nested.types.retain(|t| {
                            let kept = owner_spans.iter().any(|(p, from, to)| {
                                *p == t.path && *from <= t.start_line && t.end_line <= *to
                            });
                            if !kept {
                                rivals.insert(t.path.clone());
                            }
                            for left in nested.unclassified.iter_mut().filter(|_| !kept) {
                                left.restore(&path_under(&session.root, &t.path), t.start_line);
                            }
                            kept
                        });
                        // The members and usages listed belong to the kept types only.
                        let kept: Vec<(String, usize, usize)> = nested
                            .types
                            .iter()
                            .map(|t| (t.path.clone(), t.start_line, t.end_line))
                            .collect();
                        nested.defs.retain(|d| {
                            kept.iter().any(|(p, from, to)| {
                                *p == d.path && *from <= d.start_line && d.end_line <= *to
                            })
                        });
                        nested.total_types = nested.types.len();
                        // `max_results` cut the members of all the types together.
                        let members = |(p, from, to): &(String, usize, usize)| {
                            let f = session.files.get(&path_under(&session.root, p));
                            f.map_or(0, |f| {
                                let of = |s: &&SymbolDef| s.owner_type.as_ref() == Some(&symbol);
                                let fields = (f.types.iter())
                                    .filter(|t| t.name == symbol && t.span.start_line == *from)
                                    .map(|t| session.symbolless_members(f, t).len());
                                fields.sum::<usize>()
                                    + (f.symbols.iter())
                                        .filter(of)
                                        .filter(|s| {
                                            *from <= s.span.start_line && s.span.end_line <= *to
                                        })
                                        .count()
                            })
                        };
                        nested.total_defs = nested.types.len()
                            + (nested.defs.len()).max(kept.iter().map(members).sum());
                        nested.truncated_defs.clear();
                    }
                }
                if !nested.types.is_empty() && twin_val {
                    // A file with a type of the name of its own may mean that one.
                    for c in (nested.calls.iter_mut()).filter(|c| rivals.contains(&c.path)) {
                        c.confidence = "probable";
                    }
                    res.absorb(nested);
                } else if !nested.types.is_empty() {
                    return Ok(nested);
                }
            }
            // `MyEnum enum`: the second word is no member of the first; look each up on its own.
            if res.total_defs == 0
                && res.total_calls == 0
                && req.query.trim().contains(char::is_whitespace)
            {
                let joined = match session.explore_terms(req)? {
                    Some(joined) if !joined.is_empty() => return Ok(joined),
                    joined => joined,
                };
                if let Some(lit) = session.try_literal_phrase_search(
                    &req.query,
                    None,
                    req.max_results,
                    req.include_source,
                )? {
                    return Ok(lit);
                }
                if let Some(joined) = joined.filter(|j| j.missing.len() > 1) {
                    return Ok(joined);
                }
            }
            Ok(res)
        }
        ParsedQuery::SingleIdent {
            ident,
            selector_hint,
        } => session.explore_single_ident(
            &req.query,
            &ident,
            selector_hint,
            req.max_results,
            req.include_source,
        ),
        ParsedQuery::Natural(tokens) => {
            let joined = match session.explore_terms(req)? {
                Some(joined) if !joined.is_empty() => return Ok(joined),
                joined => joined,
            };
            // No name matched: plain words (`request context`) are scored instead.
            let mut res = session.explore_natural(
                &req.query,
                &tokens,
                req.max_results,
                req.include_source,
            )?;
            let Some(mut joined) = joined else {
                if res.result_kind != ResultKind::TextMatches
                    && !is_prose(&req.query)
                    && query_names(&req.query).len() > MAX_EXACT_TERMS
                {
                    res.notes.push(format!(
                        "more than {MAX_EXACT_TERMS} names: scored together, not looked up one by one; ask for at most {MAX_EXACT_TERMS} at a time"
                    ));
                }
                return Ok(res);
            };
            if res.is_empty() {
                return Ok(joined);
            }
            if res.result_kind != ResultKind::TextMatches {
                let listed = |n: &str| {
                    (res.defs.iter()).any(|d| d.name.eq_ignore_ascii_case(n))
                        || res.types.iter().any(|t| t.name.eq_ignore_ascii_case(n))
                };
                joined.missing.retain(|n| !listed(n));
                if !joined.missing.is_empty() {
                    joined.notes.push(not_found(&joined.missing));
                }
                res.notes.extend(joined.notes);
            }
            Ok(res)
        }
    }
}
