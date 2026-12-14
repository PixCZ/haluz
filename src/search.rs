use std::fs::File;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use grep_regex::RegexMatcherBuilder;
use grep_searcher::{BinaryDetection, Searcher, SearcherBuilder, Sink, SinkMatch};
use ignore::{WalkBuilder, WalkState};

/// Set by the MCP reader thread when the client cancels the running request: walks and parses
/// stop early, and the (partial) answer is dropped.
pub static CANCELLED: AtomicBool = AtomicBool::new(false);

pub fn cancelled() -> bool {
    CANCELLED.load(Ordering::Relaxed)
}

pub const MAX_FILE_BYTES: u64 = 2 * 1024 * 1024;
pub const MAX_WORKER_THREADS: usize = 8;

/// Returns a bounded worker thread count so massive CPUs never spawn runaway thread pools.
pub fn worker_threads() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .clamp(1, MAX_WORKER_THREADS)
}

struct FirstMatchSink {
    found: bool,
}

impl Sink for FirstMatchSink {
    type Error = std::io::Error;

    fn matched(
        &mut self,
        _searcher: &grep_searcher::Searcher,
        _mat: &SinkMatch<'_>,
    ) -> Result<bool, Self::Error> {
        self.found = true;
        Ok(false)
    }
}

pub struct CandidateScan {
    pub files: Vec<PathBuf>,
    pub total_matched: usize,
}

pub struct TwoPhaseScan {
    pub owner_and_symbol: Vec<PathBuf>,
    pub owner_only: Vec<PathBuf>,
    pub symbol_only: Vec<PathBuf>,
    /// Every supported source file seen, matching or not, for lookups by file name.
    pub source_files: Vec<PathBuf>,
    pub truncated_files: usize,
}

/// Escapes regex metacharacters so an identifier can be interpolated into a pattern.
pub fn regex_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' | '.' | '+' | '*' | '?' | '(' | ')' | '|' | '[' | ']' | '{' | '}' | '^' | '$' => {
                out.push('\\');
                out.push(ch);
            }
            _ => out.push(ch),
        }
    }
    out
}

/// Scans `root` in parallel using ripgrep's `ignore` and `grep-searcher` crates
/// and returns up to `max_files` deterministically sorted candidate paths matching `pattern`.
pub fn find_candidate_files(
    root: &Path,
    pattern: &str,
    extensions: &[&str],
    max_files: usize,
) -> Result<CandidateScan, String> {
    find_candidate_files_in(root, pattern, extensions, max_files, false)
}

/// Like [`find_candidate_files`], and with `hidden` also dotfiles and dot-directories
/// (`.gitlab-ci.yml`, `.github/workflows/`) except `.git` itself.
pub fn find_candidate_files_in(
    root: &Path,
    pattern: &str,
    extensions: &[&str],
    max_files: usize,
    hidden: bool,
) -> Result<CandidateScan, String> {
    let matcher = RegexMatcherBuilder::new()
        .build(pattern)
        .map_err(|e| format!("invalid search pattern `{pattern}`: {e}"))?;

    if crate::vfs::is_broker_active() {
        let candidates = crate::vfs::walk_files_to_read(root, hidden, extensions);
        let mut files = filter_paths_matching_matcher(&candidates, &matcher);
        sort_paths_prod_first(&mut files);
        let total_matched = files.len();
        files.truncate(max_files);
        return Ok(CandidateScan {
            files,
            total_matched,
        });
    }

    let results: Arc<Mutex<Vec<PathBuf>>> = Arc::new(Mutex::new(Vec::new()));

    let walker = WalkBuilder::new(root)
        .threads(worker_threads())
        .hidden(!hidden)
        .git_ignore(true)
        .git_global(true)
        .git_exclude(true)
        .filter_entry(|e| e.file_name() != ".git")
        .build_parallel();

    walker.run(|| {
        let matcher = matcher.clone();
        let results = Arc::clone(&results);
        let mut searcher = SearcherBuilder::new()
            .binary_detection(BinaryDetection::quit(b'\x00'))
            .heap_limit(Some(MAX_FILE_BYTES as usize))
            .build();

        Box::new(move |entry| {
            if cancelled() {
                return WalkState::Quit;
            }
            let Ok(entry) = entry else {
                return WalkState::Continue;
            };
            if !is_supported_source_file(&entry, extensions) {
                return WalkState::Continue;
            }
            let path = entry.path();

            let mut sink = FirstMatchSink { found: false };
            if searcher.search_path(&matcher, path, &mut sink).is_ok()
                && sink.found
                && let Ok(mut guard) = results.lock()
            {
                guard.push(path.to_path_buf());
            }
            WalkState::Continue
        })
    });

    let mut files = results
        .lock()
        .map_err(|_| "search results lock poisoned".to_string())?
        .clone();
    sort_paths_prod_first(&mut files);
    let total_matched = files.len();
    files.truncate(max_files);
    Ok(CandidateScan {
        files,
        total_matched,
    })
}

/// Performs ONE single parallel ripgrep walk over `root`, partitioning matching files into
/// `owner_and_symbol`, `owner_only`, and `symbol_only` in a single pass.
pub fn scan_owner_and_symbol(
    root: &Path,
    owner_pat: &str,
    symbol_pat: &str,
    combined_pat: &str,
    extensions: &[&str],
    max_owner: usize,
    max_symbol_only: usize,
) -> Result<TwoPhaseScan, String> {
    let m_combined = RegexMatcherBuilder::new()
        .build(combined_pat)
        .map_err(|e| format!("invalid search pattern `{combined_pat}`: {e}"))?;
    let m_owner = RegexMatcherBuilder::new()
        .build(owner_pat)
        .map_err(|e| format!("invalid search pattern `{owner_pat}`: {e}"))?;
    let m_symbol = RegexMatcherBuilder::new()
        .build(symbol_pat)
        .map_err(|e| format!("invalid search pattern `{symbol_pat}`: {e}"))?;

    if crate::vfs::is_broker_active() {
        return scan_owner_and_symbol_broker(
            root,
            &m_combined,
            &m_owner,
            &m_symbol,
            extensions,
            max_owner,
            max_symbol_only,
        );
    }

    let owner_and_symbol = Arc::new(Mutex::new(Vec::new()));
    let owner_only = Arc::new(Mutex::new(Vec::new()));
    let symbol_only = Arc::new(Mutex::new(Vec::new()));
    let source_files = Arc::new(Mutex::new(Vec::new()));

    let walker = WalkBuilder::new(root)
        .threads(worker_threads())
        .hidden(true)
        .git_ignore(true)
        .git_global(true)
        .git_exclude(true)
        .build_parallel();

    walker.run(|| {
        let m_combined = m_combined.clone();
        let m_owner = m_owner.clone();
        let m_symbol = m_symbol.clone();
        let owner_and_symbol = Arc::clone(&owner_and_symbol);
        let owner_only = Arc::clone(&owner_only);
        let symbol_only = Arc::clone(&symbol_only);
        let source_files = Arc::clone(&source_files);
        let mut searcher = SearcherBuilder::new()
            .binary_detection(BinaryDetection::quit(b'\x00'))
            .heap_limit(Some(MAX_FILE_BYTES as usize))
            .build();
        let mut buf: Vec<u8> = Vec::new();

        Box::new(move |entry| {
            if cancelled() {
                return WalkState::Quit;
            }
            let Ok(entry) = entry else {
                return WalkState::Continue;
            };
            if !is_supported_source_file(&entry, extensions) {
                return WalkState::Continue;
            }
            let path = entry.path();
            if let Ok(mut g) = source_files.lock() {
                g.push(path.to_path_buf());
            }

            let mut sink = FirstMatchSink { found: false };
            if searcher.search_path(&m_combined, path, &mut sink).is_err() || !sink.found {
                return WalkState::Continue;
            }

            // Read matched file once in memory for the owner/symbol split.
            buf.clear();
            let Ok(file) = File::open(path) else {
                return WalkState::Continue;
            };
            if file.take(MAX_FILE_BYTES + 1).read_to_end(&mut buf).is_err()
                || buf.len() as u64 > MAX_FILE_BYTES
            {
                return WalkState::Continue;
            }

            let mut s_owner = FirstMatchSink { found: false };
            let has_owner =
                searcher.search_slice(&m_owner, &buf, &mut s_owner).is_ok() && s_owner.found;

            let mut s_sym = FirstMatchSink { found: false };
            let has_sym = searcher.search_slice(&m_symbol, &buf, &mut s_sym).is_ok() && s_sym.found;

            match (has_owner, has_sym) {
                (true, true) => {
                    if let Ok(mut g) = owner_and_symbol.lock() {
                        g.push(path.to_path_buf());
                    }
                }
                (true, false) => {
                    if let Ok(mut g) = owner_only.lock() {
                        g.push(path.to_path_buf());
                    }
                }
                (false, true) => {
                    if let Ok(mut g) = symbol_only.lock() {
                        g.push(path.to_path_buf());
                    }
                }
                (false, false) => {}
            }
            WalkState::Continue
        })
    });

    let mut oas = owner_and_symbol
        .lock()
        .map_err(|_| "search lock poisoned".to_string())?
        .clone();
    let mut oo = owner_only
        .lock()
        .map_err(|_| "search lock poisoned".to_string())?
        .clone();
    let mut so = symbol_only
        .lock()
        .map_err(|_| "search lock poisoned".to_string())?
        .clone();

    sort_paths_prod_first(&mut oas);
    sort_paths_prod_first(&mut oo);
    sort_paths_prod_first(&mut so);
    // Owner-only overflow is not counted: callers parse only a small prefix of that list anyway.
    let truncated_files =
        oas.len().saturating_sub(max_owner) + so.len().saturating_sub(max_symbol_only);
    oas.truncate(max_owner);
    oo.truncate(max_owner);
    so.truncate(max_symbol_only);

    Ok(TwoPhaseScan {
        owner_and_symbol: oas,
        owner_only: oo,
        symbol_only: so,
        source_files: source_files
            .lock()
            .map_err(|_| "search lock poisoned".to_string())?
            .clone(),
        truncated_files,
    })
}

/// Filters an already-discovered list of paths in parallel using `pattern` (zero directory traversal).
pub fn filter_paths_matching(
    paths: &[PathBuf],
    pattern: &str,
    max_files: usize,
) -> Result<Vec<PathBuf>, String> {
    if paths.is_empty() {
        return Ok(Vec::new());
    }
    let matcher = RegexMatcherBuilder::new()
        .build(pattern)
        .map_err(|e| format!("invalid search pattern `{pattern}`: {e}"))?;

    let mut out = if crate::vfs::is_broker_active() {
        filter_paths_matching_matcher(paths, &matcher)
    } else {
        let n_threads = worker_threads().min(paths.len());
        let chunk_size = paths.len().div_ceil(n_threads);

        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(n_threads);
            for chunk in paths.chunks(chunk_size) {
                let matcher = matcher.clone();
                handles.push(scope.spawn(move || {
                    let mut searcher = SearcherBuilder::new()
                        .binary_detection(BinaryDetection::quit(b'\x00'))
                        .heap_limit(Some(MAX_FILE_BYTES as usize))
                        .build();
                    let mut matched = Vec::new();
                    for path in chunk {
                        let mut sink = FirstMatchSink { found: false };
                        if searcher.search_path(&matcher, path, &mut sink).is_ok() && sink.found {
                            matched.push(path.clone());
                        }
                    }
                    matched
                }));
            }
            let mut all = Vec::new();
            for h in handles {
                if let Ok(part) = h.join() {
                    all.extend(part);
                }
            }
            all
        })
    };

    sort_paths_prod_first(&mut out);
    out.truncate(max_files);
    Ok(out)
}

/// Broker mode: reads `paths` in batches on all worker threads and keeps what `classify` returns
/// for each file's bytes, in the order of `paths`.
fn broker_scan<T: Send>(
    paths: &[PathBuf],
    classify: impl Fn(&mut Searcher, &[u8]) -> Option<T> + Sync,
) -> Vec<(usize, T)> {
    const BATCH: usize = 256;
    let n_batches = paths.len().div_ceil(BATCH);
    let next = AtomicUsize::new(0);
    let threads = worker_threads().min(n_batches).max(1);
    let mut out: Vec<(usize, T)> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                scope.spawn(|| {
                    let mut searcher = SearcherBuilder::new()
                        .binary_detection(BinaryDetection::quit(b'\x00'))
                        .heap_limit(Some(MAX_FILE_BYTES as usize))
                        .build();
                    let mut found = Vec::new();
                    loop {
                        let b = next.fetch_add(1, Ordering::Relaxed);
                        if b >= n_batches || cancelled() {
                            break;
                        }
                        let start = b * BATCH;
                        let chunk = &paths[start..(start + BATCH).min(paths.len())];
                        let contents = crate::vfs::read_files_batch(chunk, MAX_FILE_BYTES);
                        for (i, bytes) in contents.into_iter().enumerate() {
                            if let Some(bytes) = bytes
                                && let Some(t) = classify(&mut searcher, &bytes)
                            {
                                found.push((start + i, t));
                            }
                        }
                    }
                    found
                })
            })
            .collect();
        handles
            .into_iter()
            .filter_map(|h| h.join().ok())
            .flatten()
            .collect()
    });
    out.sort_unstable_by_key(|(i, _)| *i);
    out
}

fn has_match(searcher: &mut Searcher, matcher: &grep_regex::RegexMatcher, buf: &[u8]) -> bool {
    let mut sink = FirstMatchSink { found: false };
    searcher.search_slice(matcher, buf, &mut sink).is_ok() && sink.found
}

fn filter_paths_matching_matcher(
    paths: &[PathBuf],
    matcher: &grep_regex::RegexMatcher,
) -> Vec<PathBuf> {
    broker_scan(paths, |s, buf| has_match(s, matcher, buf).then_some(()))
        .into_iter()
        .map(|(i, ())| paths[i].clone())
        .collect()
}

fn scan_owner_and_symbol_broker(
    root: &Path,
    m_combined: &grep_regex::RegexMatcher,
    m_owner: &grep_regex::RegexMatcher,
    m_symbol: &grep_regex::RegexMatcher,
    extensions: &[&str],
    max_owner: usize,
    max_symbol_only: usize,
) -> Result<TwoPhaseScan, String> {
    let source_files = crate::vfs::walk_files_to_read(root, false, extensions);
    let mut oas = Vec::new();
    let mut oo = Vec::new();
    let mut so = Vec::new();

    let hits = broker_scan(&source_files, |s, buf| {
        has_match(s, m_combined, buf)
            .then(|| (has_match(s, m_owner, buf), has_match(s, m_symbol, buf)))
    });
    for (i, kind) in hits {
        let path = source_files[i].clone();
        match kind {
            (true, true) => oas.push(path),
            (true, false) => oo.push(path),
            (false, true) => so.push(path),
            (false, false) => {}
        }
    }

    sort_paths_prod_first(&mut oas);
    sort_paths_prod_first(&mut oo);
    sort_paths_prod_first(&mut so);
    let truncated_files =
        oas.len().saturating_sub(max_owner) + so.len().saturating_sub(max_symbol_only);
    oas.truncate(max_owner);
    oo.truncate(max_owner);
    so.truncate(max_symbol_only);

    Ok(TwoPhaseScan {
        owner_and_symbol: oas,
        owner_only: oo,
        symbol_only: so,
        source_files,
        truncated_files,
    })
}

fn is_supported_source_file(entry: &ignore::DirEntry, extensions: &[&str]) -> bool {
    if !entry.file_type().is_some_and(|ft| ft.is_file()) {
        return false;
    }
    if let Some(name) = entry.path().file_name().and_then(|n| n.to_str())
        && (ends_with_ci(name, ".min.css")
            || ends_with_ci(name, ".min.js")
            || ends_with_ci(name, ".min.html"))
    {
        return false;
    }
    let Some(ext) = entry.path().extension().and_then(|e| e.to_str()) else {
        return false;
    };
    extensions
        .iter()
        .any(|allowed| allowed.eq_ignore_ascii_case(ext))
}

fn ends_with_ci(s: &str, suffix: &str) -> bool {
    s.len() >= suffix.len()
        && s.get(s.len() - suffix.len()..)
            .is_some_and(|tail| tail.eq_ignore_ascii_case(suffix))
}

fn sort_paths_prod_first(paths: &mut [PathBuf]) {
    paths.sort_by(|a, b| {
        let a_test = is_non_prod_path(a);
        let b_test = is_non_prod_path(b);
        a_test.cmp(&b_test).then_with(|| a.cmp(b))
    });
}

/// Test, example and benchmark code, by the directory and file-name conventions of each
/// ecosystem. Whole path segments are compared, so `src/testimonials/` stays production.
pub fn is_non_prod_path(path: &Path) -> bool {
    const DIRS: &[&str] = &[
        "test",
        "tests",
        "spec",
        "specs",
        "__tests__",
        "__mocks__",
        "testing",
        "testutil",
        "testutils",
        "testdata",
        "e2e",
        "cypress",
        "playwright",
        "examples",
        "example",
        "benchmarks",
        "benches",
        "bench",
    ];
    let raw = path.to_string_lossy().replace('\\', "/");
    let mut segs: Vec<&str> = raw.split('/').filter(|s| !s.is_empty()).collect();
    let Some(file) = segs.pop() else {
        return false;
    };
    let dir_hit = segs.iter().any(|d| {
        let lower = d.to_ascii_lowercase();
        // C# test projects: `MyApp.Tests`, `MyApp.UnitTests`, `MyApp.IntegrationTests`.
        DIRS.contains(&lower.as_str()) || lower.ends_with(".tests") || lower.ends_with("unittests")
    });
    let stem = file.split('.').next().unwrap_or(file);
    dir_hit
        || file.starts_with("test_")
        || ["_test.", "_spec.", ".test.", ".spec.", ".e2e.", ".cy."]
            .iter()
            .any(|m| file.contains(m))
        // `StorageTest.java`, `StorageTests.swift`, `StorageSpec.scala`: a capitalized suffix,
        // so `Latest.java` / `Manifest.java` stay production.
        || ["Test", "Tests", "Spec"]
            .iter()
            .any(|suffix| stem.len() > suffix.len() && stem.ends_with(suffix))
}
