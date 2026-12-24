use super::sql::is_sql_path;
use super::*;
use crate::lang::sql_scan::Scan;

impl ExploreResult {
    pub fn format_text(&self) -> String {
        let mut out = String::new();
        if self.symbol.is_empty() && self.total_defs == 0 && self.total_calls == 0 {
            let _ = writeln!(
                out,
                "# {} — 0 defs, 0 calls (no searchable terms)\n\n{}",
                self.query, CODE_EXPLORE_USAGE_HINT
            );
            return out;
        }
        let (item_noun, section_hdr) = match self.result_kind {
            ResultKind::Calls => ("call", "\n## Calls\n"),
            ResultKind::TypeUsages => ("usage", "\n## Usages\n"),
            ResultKind::TextMatches => ("match", "\n## Matches\n"),
        };
        // An outline's rows are all in one file: the heading names it, the rows only their lines.
        let outline_path = (self.types.first().map(|t| t.path.as_str()))
            .or(self.defs.first().map(|d| d.path.as_str()))
            .filter(|_| self.outline);
        let title = outline_path.unwrap_or(&self.query);
        let at = |path: &str| match outline_path {
            Some(_) => String::new(),
            None => format!("{path}:"),
        };
        let mut admits_unknown = false;
        if self.filtered_out > 0 {
            let filter_desc = match self.filtered_terms.as_slice() {
                [(sym, _)] => format!("other '{sym}' call(s)"),
                terms if terms.len() > 1 => {
                    let parts: Vec<String> =
                        terms.iter().map(|(s, n)| format!("{n} '{s}'")).collect();
                    format!("other call(s): {}", parts.join(", "))
                }
                _ => {
                    let syms = self
                        .symbol
                        .split(' ')
                        .map(|t| format!("'{t}'"))
                        .collect::<Vec<_>>()
                        .join(" ");
                    format!("other {syms} call(s)")
                }
            };
            // `Repo.save` leaves out `x.save()` of an untyped `x`; it may be one after all.
            let unknown = match (self.unresolved_out, self.filtered_terms.as_slice()) {
                (0, _) => String::new(),
                (n, [(sym, _)]) if *sym != self.query => {
                    format!(", {n} on a receiver of unknown type")
                }
                (_, [_]) => String::new(),
                (n, _) => format!("; {n} on a receiver of unknown type"),
            };
            admits_unknown = !unknown.is_empty();
            let _ = writeln!(
                out,
                "# {title} — {} def(s), {} {item_noun}(s) (filtered {} {filter_desc}{unknown})",
                self.total_defs, self.total_calls, self.filtered_out
            );
        } else {
            let _ = writeln!(
                out,
                "# {title} — {} def(s), {} {item_noun}(s)",
                self.total_defs, self.total_calls
            );
        }
        if let Some(note) = &self.scope_note {
            let _ = writeln!(out, "> Scope: {note}");
        }
        if let Some(note) = &self.uses_note {
            let _ = writeln!(out, "> Note: {note}");
        }
        for note in &self.notes {
            let _ = writeln!(out, "> Note: {note}");
        }
        if self.truncated_files > 0 {
            let _ = writeln!(
                out,
                "> Note: {} additional matching file(s) skipped due to scan limit; narrow `path` for complete results.",
                self.truncated_files
            );
        }
        for note in self.unclassified_notes() {
            let _ = writeln!(out, "> Note: {note}");
        }

        // `ALTER TABLE orders ..` beside the table: what it changes, not a member.
        let (altered, members): (Vec<_>, Vec<_>) = (self.defs.iter()).partition(|d| {
            d.kind == "variable" && d.owner_type.is_none() && is_sql_path(Path::new(&d.path))
        });
        if !self.types.is_empty()
            || (!self.defs.is_empty() && self.result_kind != ResultKind::TypeUsages)
        {
            out.push_str("\n## Defs\n");
            for td in &self.types {
                let sups = if td.supertypes.is_empty() {
                    String::new()
                } else if td.path.ends_with(".sql") {
                    // A foreign key is a relation, not inheritance.
                    format!(" -> {}", td.supertypes.join(", "))
                } else if td.kind == TypeKind::TypeAlias.as_str() && td.path.ends_with(".go") {
                    format!(" = {}", td.supertypes.join(", "))
                } else {
                    format!(" : {}", td.supertypes.join(", "))
                };
                let _ = writeln!(
                    out,
                    "- {}{} `type {}{}`",
                    at(&td.path),
                    lines(td.start_line, td.end_line),
                    td.name,
                    sups
                );
            }
            if self.result_kind != ResultKind::TypeUsages {
                // An outline's rows come in runs of one owner: its name once, on its own line
                // (`[top-level]` after an owner's run), as a call's tag.
                let mut owner_in_force: Option<&str> = None;
                for d in &self.defs {
                    let owner = d.owner_type.as_deref();
                    let owner_tag = match (self.outline, owner) {
                        (true, _) => {
                            if owner != owner_in_force {
                                let _ = writeln!(out, "[{}]", owner.unwrap_or("top-level"));
                                owner_in_force = owner;
                            }
                            String::new()
                        }
                        (false, Some(o)) => format!("[{o}] "),
                        (false, None) => String::new(),
                    };
                    // A callable's signature is a query away; a constant's line is its value.
                    let what = match self.names_only && d.kind != "variable" {
                        true => format!("{} {}", d.kind, d.name),
                        false => format!("`{}`", d.signature),
                    };
                    let _ = writeln!(
                        out,
                        "- {}{} {owner_tag}{what}",
                        at(&d.path),
                        lines(d.start_line, d.end_line)
                    );
                }
                let shown = self.types.len() + self.defs.len();
                if self.total_defs > shown {
                    let _ = writeln!(
                        out,
                        "- ... ({} more defs truncated by max_results={}{})",
                        self.total_defs - shown,
                        self.max_results,
                        self.trunc_suffix(&self.truncated_defs)
                    );
                }
            } else {
                for d in &altered {
                    let place = lines(d.start_line, d.end_line);
                    let _ = writeln!(out, "- {}{place} `{}`", at(&d.path), d.signature);
                }
                let shown = self.types.len() + altered.len();
                if self.total_types > shown {
                    let _ = writeln!(
                        out,
                        "- ... ({} more defs truncated by max_results={}{})",
                        self.total_types - shown,
                        self.max_results,
                        self.trunc_suffix(&self.truncated_defs)
                    );
                }
            }
        }
        if self.result_kind == ResultKind::TypeUsages && !members.is_empty() {
            out.push_str("\n## Members\n");
            let shown: Vec<String> = members
                .iter()
                .take(MAX_TYPE_COMPACT_MEMBERS)
                .map(|d| format!("{}:{}", d.name, d.start_line))
                .collect();
            for chunk in shown.chunks(8) {
                let _ = writeln!(out, "- {}", chunk.join(", "));
            }
            let total_members = self.total_defs.saturating_sub(self.total_types);
            if total_members > shown.len() {
                let _ = writeln!(out, "- ... (+{} more members)", total_members - shown.len());
            }
        }

        // Source blocks and their line budget: definitions asked for by name come before call
        // snippets, so when the budget cuts them, the snippets' lines go to the source instead.
        let blocks: Vec<SourceBlock> = if self.include_source {
            self.types
                .iter()
                .filter_map(|t| {
                    let src = t.source.as_deref()?;
                    let at = (t.path.as_str(), t.name.as_str(), t.start_line, t.end_line);
                    Some((at, None, src, t.source_truncated_lines))
                })
                .chain(self.defs.iter().filter_map(|d| {
                    let src = d.source.as_deref()?;
                    let at = (d.path.as_str(), d.name.as_str(), d.start_line, d.end_line);
                    Some((at, d.owner_type.as_deref(), src, d.source_truncated_lines))
                }))
                .map(|((path, name, start, end), owner, src, cut)| SourceBlock {
                    path,
                    name,
                    owner,
                    start,
                    end,
                    lines: src.lines().collect(),
                    cut,
                })
                .collect()
        } else {
            Vec::new()
        };
        let available: usize = blocks.iter().map(|b| b.lines.len()).sum();
        let source_first = blocks.len() > 1 && available > MAX_TOTAL_SOURCE_LINES;
        let snippet_lines = if source_first {
            self.calls.len() + self.test_calls.len()
        } else {
            0
        };

        let notes = self.truncation_notes();
        // Locations only keep the line where the reader must judge the row (a guessed receiver)
        // or where it is the answer (a literal match, a configuration file's use of a key).
        let snippet = |c: &CallResult| {
            !source_first
                && (self.include_source
                    || matches!(c.confidence, "probable" | "unresolved")
                    || matches!(c.reason.as_str(), "literal match" | "config reference"))
        };
        if !self.calls.is_empty() {
            out.push_str(section_hdr);
            write_calls(&mut out, &self.calls, snippet);
            out.push_str(&notes.0);
        }

        if !self.test_calls.is_empty() {
            out.push_str("\n## Tests & examples\n");
            write_calls(&mut out, &self.test_calls, snippet);
            out.push_str(&notes.1);
        }
        if snippet_lines > 0 {
            out.push_str("- (call snippets left out for the source below)\n");
        }

        if admits_unknown && !self.unresolved_at.is_empty() {
            write_unknown(&mut out, &self.unresolved_at);
        }

        if !self.callees.is_empty() {
            // Located callees by file, then the other domain calls; calls on builtin types and
            // on receivers of unknown type only count.
            let mut located: Vec<&str> = Vec::new();
            let mut defs: Vec<&CalleeDef> = Vec::new();
            for d in &self.callee_defs {
                if !located.contains(&d.callee.as_str()) {
                    if located.len() == MAX_SHOWN_CALLEES {
                        continue;
                    }
                    located.push(&d.callee);
                }
                defs.push(d);
            }
            let rest: Vec<&str> = self
                .domain_callees
                .iter()
                .map(String::as_str)
                .filter(|c| !located.contains(c))
                .take(MAX_SHOWN_CALLEES - located.len())
                .collect();
            let left = self
                .callees
                .len()
                .saturating_sub(located.len() + rest.len());
            if !defs.is_empty() || !rest.is_empty() {
                out.push_str("\n## Callees\n");
                // The file every def above is in reads `this file`.
                let home = self
                    .defs
                    .first()
                    .map(|d| d.path.as_str())
                    .filter(|p| self.defs.iter().all(|x| x.path == *p));
                write_located(&mut out, &defs, home, |_| false);
                if !rest.is_empty() {
                    let _ = writeln!(out, "- {}", rest.join(", "));
                }
                if left > 0 {
                    let _ = writeln!(out, "- ... (+{left} more callees)");
                }
            } else {
                let _ = writeln!(
                    out,
                    "\n## Callees\n- {left} call(s) on builtin types or receivers of unknown type"
                );
            }
        }

        if !self.suggestions.is_empty() {
            out.push_str("\n## Did you mean\n");
            let _ = writeln!(out, "- {}", self.suggestions.join(", "));
        }

        if !self.lines.is_empty() {
            let _ = writeln!(out, "\n## Source\n### {title}");
            for (n, text) in &self.lines {
                let _ = writeln!(out, "{n:>4}: {text}");
            }
        }

        if !blocks.is_empty() {
            // Several definitions cut by the budget were asked for by name: they get half as
            // much again, paid for by the call snippets and callee signatures left out.
            let budget = match source_first {
                true => MAX_TOTAL_SOURCE_LINES * 3 / 2 + snippet_lines,
                false => MAX_TOTAL_SOURCE_LINES,
            };
            let shown = share_lines(&blocks, budget);
            let mut omitted: Vec<String> = Vec::new();
            let mut last_path = "";
            out.push_str("\n## Source\n");
            for (b, take) in blocks.iter().zip(shown) {
                if take == 0 {
                    omitted.push(format!("{}:{}-{}", b.path, b.start, b.end));
                    continue;
                }
                // One header for consecutive definitions of a file: line numbers tell them apart.
                if b.path != last_path {
                    let _ = writeln!(out, "### {}", b.path);
                    last_path = b.path;
                }
                for (offset, line_txt) in b.lines.iter().take(take).enumerate() {
                    let _ = writeln!(out, "{:>4}: {line_txt}", b.start + offset);
                }
                let cut = b.cut + b.lines.len() - take;
                if cut > 0 {
                    let from = b.end.saturating_sub(cut) + 1;
                    // Asked alone, a definition the budget cut shows more; a homonym by its owner,
                    // else by its file.
                    let homonyms = self.types.iter().filter(|t| t.name == b.name).count()
                        + self.defs.iter().filter(|d| d.name == b.name).count();
                    let ask = match (homonyms > 1, b.owner) {
                        (false, _) => b.name.to_string(),
                        (true, Some(owner)) => format!("{owner}.{}", b.name),
                        (true, None) => format!("{} {}", b.path, b.name),
                    };
                    let alone = match take < b.lines.len() {
                        true => format!(" or ask for `{ask}` alone"),
                        false => String::new(),
                    };
                    let _ = writeln!(
                        out,
                        "... ({cut} more lines: read {}:{from}-{}{alone})",
                        b.path, b.end
                    );
                }
            }
            if !omitted.is_empty() {
                let _ = writeln!(
                    out,
                    "... (source truncated; omitted: {})",
                    omitted.join(", ")
                );
            }
            // Past the line budget the result carries no source at all; with a type's source
            // shown, its members go without on purpose.
            let unsourced = self.defs.iter().filter(|d| d.source.is_none()).count();
            if unsourced > 0
                && self.result_kind != ResultKind::TypeUsages
                && self.types.iter().all(|t| t.source.is_none())
            {
                let _ = writeln!(
                    out,
                    "... (no source for {unsourced} more def(s) above: past the source budget)"
                );
            }
        }

        out
    }

    /// `--rows`: the listed uses alone, one per line, for scripts that want only those, then the
    /// places of calls on a receiver of unknown type; and what the text answer says beside them:
    /// how the query was read, and the rows left out.
    pub fn format_rows(&self) -> (String, String) {
        let mut rows: String = (self.calls.iter().chain(&self.test_calls))
            .map(|c| c.row() + "\n")
            .collect();
        for ((_, path), lines) in places_by_file(&self.unresolved_at) {
            for line in lines.keys() {
                let _ = writeln!(rows, "{path}:{line} [{UNKNOWN_RECEIVER}]");
            }
        }
        let read = self.notes.iter().map(|n| format!("> Note: {n}\n"));
        let (prod, test) = self.truncation_notes();
        (rows, read.collect::<String>() + &prod + &test)
    }

    /// A multi-term query's terms whose rows a cap left out.
    fn trunc_suffix(&self, terms: &[(String, usize)]) -> String {
        if !self.symbol.contains(' ') || terms.is_empty() {
            return String::new();
        }
        match terms {
            [(sym, _)] => format!(": '{sym}'"),
            _ => {
                let parts: Vec<String> = terms.iter().map(|(s, n)| format!("{n} '{s}'")).collect();
                format!(": {}", parts.join(", "))
            }
        }
    }

    /// The lines saying how many production and test rows `max_results` left out.
    fn truncation_notes(&self) -> (String, String) {
        let plural = match self.result_kind {
            ResultKind::Calls => "calls",
            ResultKind::TypeUsages => "usages",
            ResultKind::TextMatches => "matches",
        };
        let mut notes = (String::new(), String::new());
        if self.total_prod_calls > self.calls.len() {
            let _ = writeln!(
                notes.0,
                "- ... ({} more {plural} truncated by max_results={}{})",
                self.total_prod_calls - self.calls.len(),
                self.max_results,
                self.trunc_suffix(&self.truncated_prod_calls)
            );
        }
        if self.total_test_calls > self.test_calls.len() {
            let _ = writeln!(
                notes.1,
                "- ... ({} more test {plural}{})",
                self.total_test_calls - self.test_calls.len(),
                self.trunc_suffix(&self.truncated_test_calls)
            );
        }
        notes
    }
}

/// A definition's source as the text answer prints it.
struct SourceBlock<'a> {
    path: &'a str,
    name: &'a str,
    owner: Option<&'a str>,
    start: usize,
    end: usize,
    lines: Vec<&'a str>,
    /// Lines past `lines` the result already left out.
    cut: usize,
}

/// Lines of each block within `budget`: a block shorter than an even share keeps all of it and
/// leaves the rest to longer ones, so the longest is cut least; at least `MIN_BLOCK_LINES` each
/// while the budget lasts, later blocks then get none.
fn share_lines(blocks: &[SourceBlock], budget: usize) -> Vec<usize> {
    const MIN_BLOCK_LINES: usize = 20;
    let mut order: Vec<usize> = (0..blocks.len()).collect();
    order.sort_by_key(|&i| blocks[i].lines.len());
    let mut shown = vec![0; blocks.len()];
    let mut left = budget;
    for (k, &i) in order.iter().enumerate() {
        let share = (left / (blocks.len() - k)).max(MIN_BLOCK_LINES).min(left);
        shown[i] = blocks[i].lines.len().min(share);
        left -= shown[i];
    }
    shown
}

impl CallResult {
    /// `path:line in `f` [confidence: reason]`, as `--rows` lists a use.
    pub fn row(&self) -> String {
        format!("{} {}", self.place(), self.tag())
    }

    fn place(&self) -> String {
        format!("{}:{} in `{}`", self.path, self.line, self.enclosing)
    }

    fn tag(&self) -> String {
        if self.confidence == "unresolved" {
            "[unresolved receiver]".to_string()
        } else {
            format!("[{}: {}]", self.confidence, self.reason)
        }
    }
}

/// `[confidence: reason]` once over each run of rows that share it, then per row `- place` and
/// the snippet where `snippet` keeps it.
fn write_calls(out: &mut String, calls: &[CallResult], snippet: impl Fn(&CallResult) -> bool) {
    let mut last = String::new();
    for c in calls {
        let tag = c.tag();
        if tag != last {
            let _ = writeln!(out, "{tag}");
            last = tag;
        }
        let _ = writeln!(out, "- {}", c.place());
        if snippet(c) {
            let _ = writeln!(out, "  {}", c.snippet);
        }
    }
}

impl QuerySession {
    pub(super) fn suggest_similar_names(&mut self, ident: &str) -> Vec<String> {
        if ident.len() < 2 {
            return Vec::new();
        }
        let exts = all_extensions();
        let pat = format!(r"(?i-u){}", regex_escape(ident));
        let Ok(scan) = find_candidate_files(&self.root, &pat, &exts, 30) else {
            return Vec::new();
        };
        let paths = scan.files;
        self.load_files_parallel(&paths);

        let lower_q = ident.to_lowercase();
        let mut ranked: Vec<(u8, String)> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();

        for p in &paths {
            let Some(facts) = self.files.get(p) else {
                continue;
            };
            if facts.lang == LangId::Markdown {
                continue; // headings are prose, not names worth suggesting
            }
            let names = facts
                .types
                .iter()
                .map(|t| t.name.as_str())
                .chain(facts.symbols.iter().map(|s| s.name.as_str()));
            for name in names {
                if name.len() < 2 {
                    continue;
                }
                let lower_n = name.to_lowercase();
                let rank = if lower_n == lower_q {
                    0
                } else if lower_n.starts_with(&lower_q) {
                    1
                } else if lower_n.contains(&lower_q)
                    || (lower_n.len() >= 4 && lower_q.contains(&lower_n))
                {
                    2
                } else {
                    continue;
                };
                if seen.insert(name.to_string()) {
                    ranked.push((rank, name.to_string()));
                }
            }
        }

        ranked.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        if ranked.is_empty() && ident.len() >= 4 {
            let prefix_len = ident.len().min(4);
            let prefix = ident.chars().take(prefix_len).collect::<String>();
            if prefix.is_ascii() {
                let prefix_pat = format!(r"(?i-u){}", regex_escape(&prefix));
                if let Ok(mut p_scan) = find_candidate_files(&self.root, &prefix_pat, &exts, 400) {
                    // Common words (`Flyway`, `auth`) hit hundreds of files; the defining one is
                    // usually named after the word, so parse those first.
                    p_scan.files.sort_by_key(|f| {
                        let stem = f.file_stem().and_then(|s| s.to_str()).unwrap_or("");
                        !stem.to_lowercase().contains(&prefix.to_lowercase())
                    });
                    p_scan.files.truncate(60);
                    self.load_files_parallel(&p_scan.files);
                    let max_dist = if ident.len() <= 8 { 2 } else { 3 };
                    let mut fuzzy: Vec<(usize, String)> = Vec::new();
                    for p in &p_scan.files {
                        let Some(facts) = self.files.get(p) else {
                            continue;
                        };
                        if facts.lang == LangId::Markdown {
                            continue; // headings are prose, not names worth suggesting
                        }
                        let names = facts
                            .types
                            .iter()
                            .map(|t| t.name.as_str())
                            .chain(facts.symbols.iter().map(|s| s.name.as_str()));
                        for name in names {
                            if name.len() < 3 || !seen.insert(name.to_string()) {
                                continue;
                            }
                            // Distance 0 is otherwise impossible here: exact and substring
                            // matches were handled above.
                            let dist = if shares_name_token(&lower_q, name) {
                                0
                            } else {
                                levenshtein(&lower_q, &name.to_lowercase())
                            };
                            if dist <= max_dist {
                                fuzzy.push((dist, name.to_string()));
                            }
                        }
                    }
                    fuzzy.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
                    return fuzzy.into_iter().take(8).map(|(_, n)| n).collect();
                }
            }
        }
        ranked.into_iter().take(8).map(|(_, n)| n).collect()
    }

    /// `B` of Go's `type A = B`, as written.
    fn go_alias_target(&self, path: &Path, td: &TypeDef) -> Option<String> {
        if td.kind != TypeKind::TypeAlias || self.files.get(path)?.lang != LangId::Go {
            return None;
        }
        let decl = self
            .sources
            .get(path)?
            .get(td.span.start_byte..td.span.end_byte)?;
        let (_, target) = decl.split_once('=')?;
        Some(target.trim().lines().next()?.to_string())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn build_result(
        &self,
        raw_query: &str,
        symbol_label: &str,
        defs: &[MatchedDef],
        type_defs: &[(PathBuf, TypeDef)],
        calls: &[MatchedCall],
        filtered_out: usize,
        callees: &[String],
        suggestions: &[String],
        max_results: usize,
        include_source: bool,
        result_kind: ResultKind,
    ) -> ExploreResult {
        let is_type_query = result_kind == ResultKind::TypeUsages;
        let altered = (defs.iter())
            .filter(|d| is_type_query && self.is_sql_alter(d))
            .count();
        let mut total_lines = 0usize;
        let (mut defs, mut type_defs, mut calls) =
            (defs.to_vec(), type_defs.to_vec(), calls.to_vec());
        if let Some(pref) = &self.prefer_path {
            defs.sort_by_key(|d| d.path != *pref);
            type_defs.sort_by_key(|(p, _)| p != pref);
            // Past the same file, nearer directories go first (stable within a rank), so the
            // `max_results` cut and impact's per-hop expansion keep the callers nearest the hint.
            // Confidence and usage rank still come first: a near weak match must not push out
            // a far exact one.
            calls.sort_by_cached_key(|c| {
                let shared = pref
                    .components()
                    .zip(c.path.components())
                    .take_while(|(a, b)| a == b)
                    .count();
                (
                    c.reason.starts_with(UNKNOWN_RECEIVER) || is_sql_change(&c.reason),
                    c.path != *pref,
                    c.confidence,
                    c.sort_rank,
                    std::cmp::Reverse(shared),
                )
            });
        }

        let mut type_results = Vec::new();
        for (idx, (path, td)) in type_defs.iter().take(max_results).enumerate() {
            let mut source = None;
            let mut source_truncated_lines = 0usize;
            let want_type_src = include_source && (is_type_query || defs.is_empty());
            if want_type_src
                && idx < 2
                && total_lines < MAX_TOTAL_SOURCE_LINES
                && let Some(src) = self.sources.get(path)
            {
                let line_cap = if is_type_query {
                    MAX_TYPE_SOURCE_PREVIEW_LINES
                } else {
                    MAX_SOURCE_LINES_PER_DEF
                };
                let start = td.span.start_line;
                let end = td.span.end_line.min(start + line_cap - 1);
                let lines: Vec<&str> = src
                    .lines()
                    .skip(start.saturating_sub(1))
                    .take(end - start + 1)
                    .collect();
                total_lines += lines.len();
                source_truncated_lines = td.span.end_line.saturating_sub(end);
                source = Some(lines.join("\n"));
            }
            type_results.push(TypeResult {
                path: self.rel_path(path),
                name: td.name.clone(),
                kind: td.kind.as_str(),
                supertypes: if let Some(target) = self.go_alias_target(path, td) {
                    vec![target]
                } else if self.files.get(path).is_some_and(|f| f.lang == LangId::Sql) {
                    let src = self.sources.get(path).map_or("", String::as_str);
                    let def = src.get(td.span.start_byte..td.span.end_byte);
                    Scan::new(def.unwrap_or_default().as_bytes()).foreign_keys()
                } else {
                    td.supertypes.clone()
                },
                start_line: td.span.start_line,
                end_line: td.span.end_line,
                source,
                source_truncated_lines,
            });
        }

        let has_type_source = type_results.iter().any(|t| t.source.is_some());
        let mut def_results = Vec::new();
        for (idx, d) in defs.iter().take(max_results).enumerate() {
            let mut source = None;
            let mut truncated = 0usize;
            if include_source
                && !(is_type_query && has_type_source)
                && idx < 5
                && total_lines < MAX_TOTAL_SOURCE_LINES
                && let Some(src) = self.sources.get(&d.path)
            {
                let start = d.def.span.start_line;
                let end = d
                    .def
                    .span
                    .end_line
                    .min(start + MAX_SOURCE_LINES_PER_DEF - 1);
                let lines: Vec<&str> = src
                    .lines()
                    .skip(start.saturating_sub(1))
                    .take(end - start + 1)
                    .collect();
                total_lines += lines.len();
                truncated = d.def.span.end_line.saturating_sub(end);
                source = Some(lines.join("\n"));
            }
            def_results.push(DefResult {
                path: self.rel_path(&d.path),
                name: d.def.name.clone(),
                owner_type: d.def.owner_type.clone(),
                kind: d.def.kind.as_str(),
                signature: d.def.signature.clone(),
                start_line: d.def.span.start_line,
                end_line: d.def.span.end_line,
                source,
                source_truncated_lines: truncated,
            });
        }

        let at_symbol = format!("@{symbol_label}");
        let to_call_result = |c: &MatchedCall, is_test: bool| CallResult {
            path: self.rel_path(&c.path),
            line: c.line,
            enclosing: c.enclosing.clone(),
            confidence: c.confidence.label(),
            // `@PreAuthorize(..)` is read as a construction (`new`) or a direct call.
            reason: if matches!(c.reason.as_str(), "new" | "direct call")
                && c.snippet.trim_start().starts_with(&at_symbol)
            {
                "annotation".to_string()
            } else if c.reason.contains('\n') {
                // A type written over several lines (Go `interface {..}`): a row is one line.
                c.reason.split_whitespace().collect::<Vec<_>>().join(" ")
            } else {
                c.reason.clone()
            },
            snippet: c.snippet.clone(),
            is_test,
            arity: c.arity,
            asked: String::new(),
        };

        let mut prod_calls: Vec<&MatchedCall> = Vec::new();
        let mut test_only_calls: Vec<&MatchedCall> = Vec::new();
        // Each file's test functions, gathered once: thousands of calls in a file of thousands of
        // symbols cost no square.
        let mut tests: HashMap<&Path, Vec<(usize, usize)>> = HashMap::new();
        for c in &calls {
            tests.entry(c.path.as_path()).or_insert_with(|| {
                self.files.get(&c.path).map_or(Vec::new(), |f| {
                    f.symbols
                        .iter()
                        .filter(|s| s.kind == SymbolKind::Test)
                        .map(|s| (s.span.start_line, s.span.end_line))
                        .collect()
                })
            });
        }
        let in_test_fn = |c: &MatchedCall| {
            tests
                .get(c.path.as_path())
                .is_some_and(|t| t.iter().any(|&(a, b)| a <= c.line && c.line <= b))
        };
        for c in &calls {
            if is_non_prod_path(Path::new(&self.rel_path(&c.path))) || in_test_fn(c) {
                test_only_calls.push(c);
            } else {
                prod_calls.push(c);
            }
        }

        let (call_results, test_call_results, total_prod_calls, total_test_calls): (
            Vec<CallResult>,
            Vec<CallResult>,
            usize,
            usize,
        ) = if !prod_calls.is_empty() && !test_only_calls.is_empty() {
            let prod_res = prod_calls
                .iter()
                .take(max_results)
                .map(|c| to_call_result(c, false))
                .collect();
            // Rows of unknown receivers do not crowd out the tests' exact ones. Impact asks for
            // more rows than the default on its own, not on the caller's behalf.
            let test_cap = if (prod_calls.iter()).all(|c| c.reason.starts_with(UNKNOWN_RECEIVER))
                || (max_results > DEFAULT_MAX_RESULTS && !EXPLICIT_MEMBERS.get())
            {
                max_results
            } else {
                max_results.min(MAX_TEST_RESULTS)
            };
            let test_res = test_only_calls
                .iter()
                .take(test_cap)
                .map(|c| to_call_result(c, true))
                .collect();
            (prod_res, test_res, prod_calls.len(), test_only_calls.len())
        } else {
            let all_tests = prod_calls.is_empty() && !test_only_calls.is_empty();
            let main_res = calls
                .iter()
                .take(max_results)
                .map(|c| to_call_result(c, all_tests))
                .collect();
            (main_res, Vec::new(), calls.len(), 0)
        };

        let trunc_defs = if is_type_query {
            type_defs.len().saturating_sub(type_results.len())
        } else {
            (defs.len() + type_defs.len()).saturating_sub(type_results.len() + def_results.len())
        };
        let trunc_prod = total_prod_calls.saturating_sub(call_results.len());
        let trunc_test = total_test_calls.saturating_sub(test_call_results.len());
        let term_count = |n: usize| {
            if n > 0 {
                vec![(symbol_label.to_string(), n)]
            } else {
                Vec::new()
            }
        };

        ExploreResult {
            query: raw_query.to_string(),
            symbol: symbol_label.to_string(),
            total_defs: defs.len() + type_defs.len(),
            total_types: type_defs.len() + altered,
            total_calls: calls.len(),
            filtered_out,
            unresolved_out: 0,
            unresolved_at: Vec::new(),
            unresolved_in_tests: Vec::new(),
            unclassified_out: 0,
            unclassified_files: 0,
            unclassified: Vec::new(),
            notes: Vec::new(),
            missing: Vec::new(),
            truncated_files: self.truncated_files,
            scope_note: None,
            uses_note: self.resolve_budget_note(),
            types: type_results,
            defs: def_results,
            calls: call_results,
            test_calls: test_call_results,
            callees: callees.to_vec(),
            callee_defs: Vec::new(),
            domain_callees: Vec::new(),
            suggestions: suggestions.to_vec(),
            overload_misses: self
                .overload_misses
                .iter()
                .flatten()
                .map(|c| {
                    let is_test =
                        is_non_prod_path(Path::new(&self.rel_path(&c.path))) || in_test_fn(c);
                    to_call_result(c, is_test)
                })
                .collect(),
            max_results,
            include_source,
            outline: false,
            outline_file: None,
            lines: Vec::new(),
            names_only: false,
            result_kind,
            total_prod_calls,
            total_test_calls,
            filtered_terms: term_count(filtered_out),
            truncated_defs: term_count(trunc_defs),
            truncated_prod_calls: term_count(trunc_prod),
            truncated_test_calls: term_count(trunc_test),
        }
    }
}

/// A definition's lines: `12-40`, or `12` for one line.
fn lines(start: usize, end: usize) -> String {
    match start == end {
        true => start.to_string(),
        false => format!("{start}-{end}"),
    }
}

/// Per file, non-test files first, and per line, how many calls.
fn places_by_file(at: &[(String, usize)]) -> BTreeMap<(bool, &str), BTreeMap<usize, usize>> {
    let mut files: BTreeMap<(bool, &str), BTreeMap<usize, usize>> = BTreeMap::new();
    for (path, line) in at {
        let key = (is_non_prod_path(Path::new(path)), path.as_str());
        *files.entry(key).or_default().entry(*line).or_default() += 1;
    }
    files
}

/// `[{"path": .., "lines": [..]}]`, a line once however many calls it has.
pub(super) fn serialize_places<S: serde::Serializer>(
    at: &[(String, usize)],
    out: S,
) -> Result<S::Ok, S::Error> {
    #[derive(Serialize)]
    struct Places<'a> {
        path: &'a str,
        lines: Vec<usize>,
    }
    out.collect_seq(
        places_by_file(at)
            .into_iter()
            .map(|((_, path), lines)| Places {
                path,
                lines: lines.into_keys().collect(),
            }),
    )
}

/// The places of calls on a receiver of unknown type: a line per file, non-test files first.
fn write_unknown(out: &mut String, at: &[(String, usize)]) {
    // The header counts calls, so two on a line read `154 x2`.
    let files = places_by_file(at);
    out.push_str("\n## Receiver of unknown type\n");
    for ((_, path), lines) in files.iter().take(MAX_UNKNOWN_FILES) {
        let shown: Vec<String> = (lines.iter().take(MAX_UNKNOWN_LINES))
            .map(|(line, n)| match n {
                1 => line.to_string(),
                _ => format!("{line} x{n}"),
            })
            .collect();
        let _ = write!(out, "- {path}:{}", shown.join(", "));
        match lines.len().saturating_sub(MAX_UNKNOWN_LINES) {
            0 => out.push('\n'),
            more => {
                let _ = writeln!(out, " (+{more})");
            }
        }
    }
    let more = files.len().saturating_sub(MAX_UNKNOWN_FILES);
    if more > 0 {
        let _ = writeln!(out, "- ... {more} more file(s)");
    }
}

/// True when a camelCase/snake_case word of `name` (4+ chars) is a prefix of the lowercase query
/// or vice versa: `antivirus` ~ `AntivirServices`, `authentication` ~ `AuthController`.
pub(super) fn shares_name_token(lower_q: &str, name: &str) -> bool {
    let mut tokens: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut prev_lower = false;
    for c in name.chars() {
        if (!c.is_alphanumeric() || (c.is_uppercase() && prev_lower)) && !cur.is_empty() {
            tokens.push(std::mem::take(&mut cur));
        }
        if c.is_alphanumeric() {
            cur.extend(c.to_lowercase());
        }
        prev_lower = c.is_lowercase();
    }
    tokens.push(cur);
    tokens
        .iter()
        .any(|t| t.len() >= 4 && (lower_q.starts_with(t.as_str()) || t.starts_with(lower_q)))
}

pub(super) fn levenshtein(a: &str, b: &str) -> usize {
    let a_bytes = a.as_bytes();
    let b_bytes = b.as_bytes();
    let m = a_bytes.len();
    let n = b_bytes.len();
    let mut prev: Vec<usize> = (0..=n).collect();
    let mut curr = vec![0usize; n + 1];
    for i in 1..=m {
        curr[0] = i;
        for j in 1..=n {
            let cost = usize::from(a_bytes[i - 1] != b_bytes[j - 1]);
            curr[j] = (curr[j - 1] + 1).min(prev[j] + 1).min(prev[j - 1] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[n]
}
