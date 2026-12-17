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

        if !self.calls.is_empty() {
            out.push_str(section_hdr);
            for c in &self.calls {
                let tag = if c.confidence == "unresolved" {
                    "[unresolved receiver]".to_string()
                } else {
                    format!("[{}: {}]", c.confidence, c.reason)
                };
                let _ = writeln!(
                    out,
                    "- {}:{} in `{}` {tag}\n  {}",
                    c.path, c.line, c.enclosing, c.snippet
                );
            }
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
            for c in &self.test_calls {
                let tag = if c.confidence == "unresolved" {
                    "[unresolved receiver]".to_string()
                } else {
                    format!("[{}: {}]", c.confidence, c.reason)
                };
                let _ = writeln!(
                    out,
                    "- {}:{} in `{}` {tag}\n  {}",
                    c.path, c.line, c.enclosing, c.snippet
                );
            }
            if self.total_test_calls > self.test_calls.len() {
                let _ = writeln!(
                    out,
                    "- ... ({} more test {item_plural}{})",
                    self.total_test_calls - self.test_calls.len(),
                    trunc_suffix(&self.truncated_test_calls)
                );
            }
        }

        if !self.callees.is_empty() {
            out.push_str("\n## Callees\n");
            let shown: Vec<&str> = self
                .callees
                .iter()
                .take(MAX_SHOWN_CALLEES)
                .map(String::as_str)
                .collect();
            let _ = writeln!(out, "- {}", shown.join(", "));
            if self.callees.len() > MAX_SHOWN_CALLEES {
                let _ = writeln!(
                    out,
                    "- ... (+{} more callees)",
                    self.callees.len() - MAX_SHOWN_CALLEES
                );
            }
        }

        if !self.suggestions.is_empty() {
            out.push_str("\n## Did you mean\n");
            let _ = writeln!(out, "- {}", self.suggestions.join(", "));
        }

        if self.include_source && (!self.defs.is_empty() || !self.types.is_empty()) {
            let block_count = self.types.iter().filter(|t| t.source.is_some()).count()
                + self.defs.iter().filter(|d| d.source.is_some()).count();
            if block_count > 0 {
                let total_available_lines: usize = self
                    .types
                    .iter()
                    .filter_map(|t| t.source.as_deref())
                    .chain(self.defs.iter().filter_map(|d| d.source.as_deref()))
                    .map(|s| s.lines().count())
                    .sum();
                let fair_share = block_count > 1 && total_available_lines > MAX_TOTAL_SOURCE_LINES;
                let mut budget_left = MAX_TOTAL_SOURCE_LINES;
                let mut rem_blocks = block_count;
                let mut omitted: Vec<String> = Vec::new();

                out.push_str("\n## Source\n");
                for t in &self.types {
                    let Some(src) = &t.source else { continue };
                    if budget_left == 0 {
                        omitted.push(format!("{}:{}-{}", t.path, t.start_line, t.end_line));
                        continue;
                    }
                    let src_lines: Vec<&str> = src.lines().collect();
                    let take_n = if fair_share {
                        src_lines
                            .len()
                            .min((budget_left / rem_blocks.max(1)).max(20).min(budget_left))
                    } else {
                        src_lines.len()
                    };
                    let _ = writeln!(out, "### {}", t.path);
                    for (offset, line_txt) in src_lines.iter().take(take_n).enumerate() {
                        let _ = writeln!(out, "{:>4}: {line_txt}", t.start_line + offset);
                    }
                    budget_left = budget_left.saturating_sub(take_n);
                    rem_blocks = rem_blocks.saturating_sub(1);
                    let total_trunc =
                        t.source_truncated_lines + src_lines.len().saturating_sub(take_n);
                    if total_trunc > 0 {
                        let shown_end = t.end_line.saturating_sub(total_trunc);
                        let _ = writeln!(
                            out,
                            "... (lines {}-{} omitted; read this range if full body is needed)",
                            shown_end + 1,
                            t.end_line
                        );
                    }
                }
                for d in &self.defs {
                    let Some(src) = &d.source else { continue };
                    if budget_left == 0 {
                        omitted.push(format!("{}:{}-{}", d.path, d.start_line, d.end_line));
                        continue;
                    }
                    let src_lines: Vec<&str> = src.lines().collect();
                    let take_n = if fair_share {
                        src_lines
                            .len()
                            .min((budget_left / rem_blocks.max(1)).max(20).min(budget_left))
                    } else {
                        src_lines.len()
                    };
                    let _ = writeln!(out, "### {}", d.path);
                    for (offset, line_txt) in src_lines.iter().take(take_n).enumerate() {
                        let _ = writeln!(out, "{:>4}: {line_txt}", d.start_line + offset);
                    }
                    budget_left = budget_left.saturating_sub(take_n);
                    rem_blocks = rem_blocks.saturating_sub(1);
                    let total_trunc =
                        d.source_truncated_lines + src_lines.len().saturating_sub(take_n);
                    if total_trunc > 0 {
                        let _ = writeln!(out, "... ({total_trunc} more lines)");
                    }
                }
                if !omitted.is_empty() {
                    let _ = writeln!(
                        out,
                        "... (source truncated; omitted: {})",
                        omitted.join(", ")
                    );
                }
            }
        }

        out
    }
}
