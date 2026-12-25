//! What an answer leaves unsaid: the lines that name the asked symbol while no row, place or
//! count of the answer speaks for them.

use super::*;

/// The lines that hold `name` as a whole word, and those the answer accounts for.
#[derive(Debug, Clone)]
pub struct Unclassified {
    name: String,
    lines: BTreeSet<(PathBuf, usize)>,
    told: HashSet<(PathBuf, usize)>,
    /// The scan for the name stopped at its cap, or the query was cut short.
    capped: bool,
    /// The directory searched.
    root: PathBuf,
    /// Where `root` lies below the directory the answer's paths are relative to (`app/`).
    pub(super) prefix: String,
    /// Those in files haluz does not parse (`count_unparsed`).
    unparsed: BTreeSet<(PathBuf, usize)>,
}

/// Looks the names up in the files haluz does not parse, once per answer: a lookup inside
/// `impact` needs no such text.
pub(crate) fn count_unparsed<'u>(names: impl Iterator<Item = &'u mut Unclassified>) {
    let mut by_root: BTreeMap<PathBuf, Vec<&mut Unclassified>> = BTreeMap::new();
    for u in names {
        by_root.entry(u.root.clone()).or_default().push(u);
    }
    for (root, mut of_root) in by_root {
        let names: Vec<String> = of_root.iter().map(|u| u.name.clone()).collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        let lines = crate::search::unparsed_lines(&root, &names);
        for (u, lines) in of_root.iter_mut().zip(lines) {
            u.unparsed = lines;
        }
    }
}

impl Unclassified {
    pub(crate) fn account(&mut self, path: &Path, line: usize) {
        self.told.insert((path.to_path_buf(), line));
    }

    /// The row that told of `line` is not shown after all.
    pub(crate) fn restore(&mut self, path: &Path, line: usize) {
        self.told.remove(&(path.to_path_buf(), line));
    }

    /// A definition's row is its first line; under an annotation, its name comes lower.
    pub(super) fn account_def(&mut self, path: &Path, name: &str, span: &Span) {
        let at = |line| (path.to_path_buf(), line);
        let mut named = self.lines.range(at(span.start_line)..=at(span.end_line));
        if let Some((_, line)) = named.next().filter(|_| eq_ignore_case(name, &self.name)) {
            self.told.insert(at(*line));
        }
        self.account(path, span.start_line);
    }

    fn left(&self) -> impl Iterator<Item = &(PathBuf, usize)> {
        self.lines.iter().filter(|at| !self.told.contains(at))
    }

    /// How many lines are left, and in how many files.
    pub(crate) fn count(&self) -> (usize, usize) {
        let left = || self.left().chain(&self.unparsed);
        let files: BTreeSet<&PathBuf> = left().map(|(path, _)| path).collect();
        (left().count(), files.len())
    }

    /// `37 more line(s) in 12 file(s) mention {what}, unclassified; try "handler"`, and where the
    /// files haluz does not parse mention it.
    pub(crate) fn note(&self, what: &str) -> Option<String> {
        let notes: Vec<String> = (self.parsed_note(what).into_iter())
            .chain(self.unparsed_note(what))
            .collect();
        (!notes.is_empty()).then(|| notes.join("; "))
    }

    /// `2 line(s) in 1 file(s) haluz does not parse mention {what}: app/show.html.erb:3`.
    fn unparsed_note(&self, what: &str) -> Option<String> {
        const SHOWN: usize = 3;
        let mut first: BTreeMap<&Path, usize> = BTreeMap::new();
        for (path, line) in &self.unparsed {
            first.entry(path).or_insert(*line);
        }
        let at: Vec<String> = (first.iter().take(SHOWN))
            .map(|(p, line)| {
                let rel = slashed(p.strip_prefix(&self.root).unwrap_or(p));
                format!("{}{rel}:{line}", self.prefix)
            })
            .collect();
        let more = match first.len().saturating_sub(SHOWN) {
            0 => String::new(),
            n => format!(" and {n} more"),
        };
        (!at.is_empty()).then(|| {
            format!(
                "{} line(s) in {} file(s) haluz does not parse mention {what}: {}{more}",
                self.unparsed.len(),
                first.len(),
                at.join(", ")
            )
        })
    }

    fn parsed_note(&self, what: &str) -> Option<String> {
        let files: BTreeSet<&PathBuf> = self.left().map(|(path, _)| path).collect();
        let (lines, files) = (self.left().count(), files.len());
        let least = if self.capped { "at least " } else { "" };
        // A quoted text under three characters is not searched as text.
        let ask = match self.name.len() {
            0..3 => String::new(),
            _ => format!("; try \"{}\"", self.name),
        };
        (lines > 0).then(|| {
            format!(
                "{least}{lines} more line(s) in {files} file(s) mention {what}, unclassified{ask}"
            )
        })
    }
}

impl ExploreResult {
    /// Of `A.save B.save` each answer accounts for lines of the one name.
    pub(super) fn absorb_unclassified(&mut self, other: Vec<Unclassified>) {
        for o in other {
            let same = |u: &&mut Unclassified| u.name == o.name && u.root == o.root;
            match self.unclassified.iter_mut().find(same) {
                Some(u) => {
                    u.lines.extend(o.lines);
                    u.told.extend(o.told);
                    u.capped |= o.capped;
                }
                None => self.unclassified.push(o),
            }
        }
    }

    pub(super) fn unclassified_notes(&self) -> impl Iterator<Item = String> {
        (self.unclassified.iter()).filter_map(|u| u.note(&format!("`{}`", u.name)))
    }

    pub(super) fn count_unclassified(&mut self) {
        count_unparsed(self.unclassified.iter_mut());
        let names = || self.unclassified.iter();
        let files: HashSet<&PathBuf> = (names().flat_map(|u| u.left().chain(&u.unparsed)))
            .map(|(path, _)| path)
            .collect();
        self.unclassified_files = files.len();
        self.unclassified_out = names().map(|u| u.count().0).sum();
    }
}

impl QuerySession {
    /// The lines naming `name` in the files its scan found, less those of `rows`, `defs` and
    /// `types`.
    pub(super) fn unclassified(
        &self,
        name: &str,
        defs: &[MatchedDef],
        types: &[(PathBuf, TypeDef)],
        rows: &[MatchedCall],
    ) -> Unclassified {
        let (files, capped) = &self.naming;
        let loaded = |p: &Path| self.sources.get(p).map(String::as_str);
        let mut left = Unclassified {
            name: name.to_string(),
            lines: word_lines(files, name, loaded),
            told: HashSet::new(),
            capped: *capped || crate::search::cancelled(),
            root: self.root.clone(),
            prefix: String::new(),
            unparsed: BTreeSet::new(),
        };
        for d in defs {
            left.account_def(&d.path, &d.def.name, &d.def.span);
        }
        for (path, t) in types {
            left.account_def(path, &t.name, &t.span);
        }
        for c in rows {
            left.account(&c.path, c.line);
        }
        left
    }

    /// Takes out the calls of `symbol` the answer lists or counts as another's (`filtered N`):
    /// every one in a file that was judged.
    pub(super) fn account_judged_calls(
        &self,
        left: &mut Unclassified,
        symbol: &str,
        candidates: &[PathBuf],
        defs: &[MatchedDef],
    ) {
        let (langs, headers) = self.rules_scope(defs);
        let judged: HashSet<&PathBuf> = candidates.iter().collect();
        for (path, f) in &self.files {
            if !judged.contains(path) && !rules::decided(&langs, headers, f) {
                continue;
            }
            let ci = f.lang.is_case_insensitive();
            for c in f
                .calls
                .iter()
                .filter(|c| eq_name(&c.callee_name, symbol, ci))
            {
                left.account(path, c.line);
            }
            // A same-named member of another type is that type's own, not a use left unsaid.
            let fields = f.types.iter().flat_map(|t| &t.fields);
            let spans = (f.symbols.iter().map(|s| (&s.name, &s.span)))
                .chain(fields.map(|fd| (&fd.name, &fd.span)));
            for (name, span) in spans.filter(|(n, _)| eq_name(n, symbol, ci)) {
                left.account_def(path, name, span);
            }
        }
    }
}

/// `rel` as an answer writes it, under `root`: joined by component, as a verbatim Windows path
/// takes no `/`.
pub(crate) fn path_under(root: &Path, rel: &str) -> PathBuf {
    root.join(rel.split('/').collect::<PathBuf>())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_note_admits_a_capped_scan_and_offers_only_what_text_search_takes() {
        let mut left = Unclassified {
            name: "run".to_string(),
            lines: BTreeSet::from([1, 4].map(|line| (PathBuf::from("a.rs"), line))),
            told: HashSet::new(),
            capped: true,
            root: PathBuf::new(),
            prefix: String::new(),
            unparsed: BTreeSet::new(),
        };
        let note = "at least 2 more line(s) in 1 file(s) mention `run`, unclassified; try \"run\"";
        assert_eq!(left.note("`run`").as_deref(), Some(note));
        left.name = "Fn".to_string();
        assert!(
            left.note("`Fn`")
                .is_some_and(|n| n.ends_with("unclassified"))
        );
        left.account(Path::new("a.rs"), 1);
        left.account(Path::new("a.rs"), 4);
        assert_eq!(left.note("`Fn`"), None);
    }
}
