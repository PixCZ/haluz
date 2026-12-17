use super::*;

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
        let (item_noun, item_plural, section_hdr) = match self.result_kind {
            ResultKind::Calls => ("call", "calls", "\n## Calls\n"),
            ResultKind::TypeUsages => ("usage", "usages", "\n## Usages\n"),
            ResultKind::TextMatches => ("match", "matches", "\n## Matches\n"),
        };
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
            let _ = writeln!(
                out,
                "# {} — {} def(s), {} {item_noun}(s) (filtered {} {filter_desc})",
                self.query, self.total_defs, self.total_calls, self.filtered_out
            );
        } else {
            let _ = writeln!(
                out,
                "# {} — {} def(s), {} {item_noun}(s)",
                self.query, self.total_defs, self.total_calls
            );
        }
        let is_multi_term = self.symbol.contains(' ');
        let trunc_suffix = |terms: &[(String, usize)]| -> String {
            if !is_multi_term || terms.is_empty() {
                return String::new();
            }
            match terms {
                [(sym, _)] => format!(": '{sym}'"),
                _ => {
                    let parts: Vec<String> =
                        terms.iter().map(|(s, n)| format!("{n} '{s}'")).collect();
                    format!(": {}", parts.join(", "))
                }
            }
        };
        if let Some(note) = &self.scope_note {
            let _ = writeln!(out, "> Scope: {note}");
        }
        if let Some(note) = &self.uses_note {
            let _ = writeln!(out, "> Note: {note}");
        }
        if self.truncated_files > 0 {
            let _ = writeln!(
                out,
                "> Note: {} additional matching file(s) skipped due to scan limit; narrow `path` for complete results.",
                self.truncated_files
            );
        }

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
                } else {
                    format!(" : {}", td.supertypes.join(", "))
                };
                let _ = writeln!(
                    out,
                    "- {}:{}-{} `type {}{}`",
                    td.path, td.start_line, td.end_line, td.name, sups
                );
            }
            if self.result_kind != ResultKind::TypeUsages {
                for d in &self.defs {
                    let owner_tag = d
                        .owner_type
                        .as_deref()
                        .map(|o| format!("[{o}] "))
                        .unwrap_or_default();
                    let _ = writeln!(
                        out,
                        "- {}:{}-{} {owner_tag}`{}`",
                        d.path, d.start_line, d.end_line, d.signature
                    );
                }
                let shown = self.types.len() + self.defs.len();
                if self.total_defs > shown {
                    let _ = writeln!(
                        out,
                        "- ... ({} more defs truncated by max_results={}{})",
                        self.total_defs - shown,
                        self.max_results,
                        trunc_suffix(&self.truncated_defs)
                    );
                }
            } else if self.total_types > self.types.len() {
                let _ = writeln!(
                    out,
                    "- ... ({} more defs truncated by max_results={}{})",
                    self.total_types - self.types.len(),
                    self.max_results,
                    trunc_suffix(&self.truncated_defs)
                );
            }
        }
        if self.result_kind == ResultKind::TypeUsages && !self.defs.is_empty() {
            out.push_str("\n## Members\n");
            let shown: Vec<String> = self
                .defs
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

        if !self.calls.is_empty() {
            out.push_str(section_hdr);
            write_calls(&mut out, &self.calls, !source_first);
            if self.total_prod_calls > self.calls.len() {
                let _ = writeln!(
                    out,
                    "- ... ({} more {item_plural} truncated by max_results={}{})",
                    self.total_prod_calls - self.calls.len(),
                    self.max_results,
                    trunc_suffix(&self.truncated_prod_calls)
                );
            }
        }

        if !self.test_calls.is_empty() {
            out.push_str("\n## Tests & examples\n");
            write_calls(&mut out, &self.test_calls, !source_first);
            if self.total_test_calls > self.test_calls.len() {
                let _ = writeln!(
                    out,
                    "- ... ({} more test {item_plural}{})",
                    self.total_test_calls - self.test_calls.len(),
                    trunc_suffix(&self.truncated_test_calls)
                );
            }
        }
        if snippet_lines > 0 {
            out.push_str("- (call snippets left out for the source below)\n");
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

/// `- path:line in `f` [confidence: reason]`, then the snippet unless `snippets` is off.
fn write_calls(out: &mut String, calls: &[CallResult], snippets: bool) {
    for c in calls {
        let tag = if c.confidence == "unresolved" {
            "[unresolved receiver]".to_string()
        } else {
            format!("[{}: {}]", c.confidence, c.reason)
        };
        let _ = writeln!(out, "- {}:{} in `{}` {tag}", c.path, c.line, c.enclosing);
        if snippets {
            let _ = writeln!(out, "  {}", c.snippet);
        }
    }
}
