use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs::File;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::ThreadId;

use grep_regex::RegexMatcherBuilder;
use grep_searcher::{BinaryDetection, Searcher, SearcherBuilder, Sink, SinkMatch, sinks::UTF8};
use ignore::WalkState;

use crate::lang::{for_path, read_source_utf8_or_cp1250};
use crate::text::{is_comment, word_hits};

/// Set by the MCP reader thread when the client cancels the running request: walks and parses
/// stop early, and the (partial) answer is dropped.
pub static CANCELLED: AtomicBool = AtomicBool::new(false);

pub fn cancelled() -> bool {
    CANCELLED.load(Ordering::Relaxed)
}

pub const MAX_FILE_BYTES: u64 = 2 * 1024 * 1024;
pub const MAX_WORKER_THREADS: usize = 8;
const MAX_CACHE_BYTES: usize = 128 * 1024 * 1024;

/// Returns a bounded worker thread count so massive CPUs never spawn runaway thread pools.
pub fn worker_threads() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .clamp(1, MAX_WORKER_THREADS)
}

/// `f` of each item on the worker threads, in order; `None` where a worker panicked.
pub(crate) fn par_map<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<Option<R>> {
    let next = AtomicUsize::new(0);
    let mut out: Vec<Option<R>> = items.iter().map(|_| None).collect();
    let work = || {
        let mut done = Vec::new();
        while let Some((i, item)) = Some(next.fetch_add(1, Ordering::Relaxed))
            .and_then(|i| items.get(i).map(|item| (i, item)))
        {
            done.push((i, f(item)));
        }
        done
    };
    std::thread::scope(|scope| {
        let threads = worker_threads().min(items.len());
        let handles: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        for (i, r) in handles.into_iter().filter_map(|h| h.join().ok()).flatten() {
            out[i] = Some(r);
        }
    });
    out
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

/// Escapes regex metacharacters so an identifier can be interpolated into a pattern. Files are
/// scanned as raw bytes and decoded later, so a non-ASCII letter also matches its Windows-1250
/// byte and, for the case-insensitive languages and `(?i)`, which fold ASCII only in byte mode,
/// its other case: the scan may over-match, never miss.
pub fn regex_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' | '.' | '+' | '*' | '?' | '(' | ')' | '|' | '[' | ']' | '{' | '}' | '^' | '$' => {
                out.push('\\');
                out.push(ch);
            }
            _ if !ch.is_ascii() => {
                let mut forms = vec![ch];
                for f in ch.to_lowercase().chain(ch.to_uppercase()) {
                    if !forms.contains(&f) {
                        forms.push(f);
                    }
                }
                out.push_str("(?:");
                for (i, f) in forms.iter().enumerate() {
                    if i > 0 {
                        out.push('|');
                    }
                    out.push(*f);
                    if let Some(b) = crate::lang::encode_cp1250(*f) {
                        out.push_str(&format!("|(?-u:\\x{b:02X})"));
                    }
                }
                out.push(')');
            }
            _ => out.push(ch),
        }
    }
    out
}

/// `ident` as a whole word. `(?-u)\b` holds only next to an ASCII word character, so a
/// non-ASCII letter at either end gets no boundary (over-matching a longer name, which the
/// parsed names then reject); other characters (`$x`, `@x`) need a non-word neighbour.
pub fn word_pattern(ident: &str) -> String {
    let edge = |c: Option<char>, start: bool| match c {
        Some(c) if c.is_ascii_alphanumeric() || c == '_' => r"\b",
        Some(c) if !c.is_ascii() => "",
        _ if start => r"(?:^|[^A-Za-z0-9_])",
        _ => r"(?:$|[^A-Za-z0-9_])",
    };
    format!(
        r"(?-u){}{}{}",
        edge(ident.chars().next(), true),
        regex_escape(ident),
        edge(ident.chars().last(), false)
    )
}

/// `\b` before and after `ident` where `(?-u)\b` can hold: next to an ASCII word character
/// (`$x` has none before its `$`).
pub fn word_edges(ident: &str) -> (&'static str, &'static str) {
    let b = |c: Option<char>| match c {
        Some(c) if c.is_ascii_alphanumeric() || c == '_' => r"\b",
        _ => "",
    };
    (b(ident.chars().next()), b(ident.chars().last()))
}

#[derive(Clone, Copy)]
enum CachedFile {
    InMem { chunk: u16, start: u32, end: u32 },
    Skip,
    OnDisk,
}

struct CachedCorpus {
    files: Vec<(PathBuf, CachedFile)>,
    chunks: Vec<Vec<u8>>,
}

struct ScanCache {
    root: PathBuf,
    extensions: Vec<String>,
    corpus: Option<Arc<CachedCorpus>>,
    hits: HashMap<(String, String), Vec<PathBuf>>,
}

static SCAN_CACHE: Mutex<Option<HashMap<ThreadId, ScanCache>>> = Mutex::new(None);

/// Ends a thread's scan cache, putting back the one it nested in (an impact run's, around a
/// lookup's own).
pub struct ScanCacheGuard(ThreadId, Option<ScanCache>);

impl Drop for ScanCacheGuard {
    fn drop(&mut self) {
        if let Ok(mut guard) = SCAN_CACHE.lock()
            && let Some(map) = guard.as_mut()
        {
            match self.1.take() {
                Some(outer) => {
                    map.insert(self.0, outer);
                }
                None => {
                    map.remove(&self.0);
                }
            }
            if map.is_empty() {
                *guard = None;
            }
        }
    }
}

fn normalize_exts(extensions: &[&str]) -> Vec<String> {
    let mut norm: Vec<String> = extensions.iter().map(|e| e.to_ascii_lowercase()).collect();
    norm.sort();
    norm.dedup();
    norm
}

fn cache_ext_key(cache_exts: &[String], req_exts: &[String]) -> Option<String> {
    if req_exts.is_empty() || !req_exts.iter().all(|e| cache_exts.binary_search(e).is_ok()) {
        return None;
    }
    if req_exts == cache_exts {
        Some(String::new())
    } else {
        Some(req_exts.join(","))
    }
}

/// Installs an ephemeral per-thread scan cache for `root` across all lookups inside `f`.
pub fn with_scan_cache<R>(root: &Path, extensions: &[&str], f: impl FnOnce() -> R) -> R {
    let _drop_guard = open_scan_cache(root, extensions);
    f()
}

/// [`with_scan_cache`] until the guard is dropped, on this thread.
pub fn open_scan_cache(root: &Path, extensions: &[&str]) -> ScanCacheGuard {
    let tid = std::thread::current().id();
    let norm = normalize_exts(extensions);
    let mut outer = None;
    if let Ok(mut guard) = SCAN_CACHE.lock() {
        outer = guard.get_or_insert_with(HashMap::new).insert(
            tid,
            ScanCache {
                root: root.to_path_buf(),
                extensions: norm,
                corpus: None,
                hits: HashMap::new(),
            },
        );
    }
    ScanCacheGuard(tid, outer)
}

/// Whether this thread's scan cache serves files of `extensions` under `root`.
pub fn scan_cached(root: &Path, extensions: &[&str]) -> bool {
    cache_snapshot_for(root, extensions).is_some()
}

struct CacheStateSnapshot {
    cache_exts: Vec<String>,
    ext_key: String,
    corpus: Option<Arc<CachedCorpus>>,
    known_keys: HashSet<String>,
}

fn cache_snapshot_for(root: &Path, extensions: &[&str]) -> Option<CacheStateSnapshot> {
    let tid = std::thread::current().id();
    let req_norm = normalize_exts(extensions);
    let guard = SCAN_CACHE.lock().ok()?;
    let cache = guard.as_ref()?.get(&tid)?;
    if cache.root != root {
        return None;
    }
    let ext_key = cache_ext_key(&cache.extensions, &req_norm)?;
    let known_keys = cache
        .hits
        .keys()
        .filter(|(_, ek)| ek.is_empty() || ek == &ext_key)
        .map(|(pat, _)| pat.clone())
        .collect();
    Some(CacheStateSnapshot {
        cache_exts: cache.extensions.clone(),
        ext_key,
        corpus: cache.corpus.clone(),
        known_keys,
    })
}

fn cache_get_hit(root: &Path, extensions: &[&str], pattern: &str) -> Option<Vec<PathBuf>> {
    let tid = std::thread::current().id();
    let req_norm = normalize_exts(extensions);
    let guard = SCAN_CACHE.lock().ok()?;
    let cache = guard.as_ref()?.get(&tid)?;
    if cache.root != root {
        return None;
    }
    let ext_key = cache_ext_key(&cache.extensions, &req_norm)?;
    if !ext_key.is_empty()
        && let Some(full_hits) = cache.hits.get(&(pattern.to_string(), String::new()))
    {
        return Some(
            full_hits
                .iter()
                .filter(|p| path_has_ext(p, extensions))
                .cloned()
                .collect(),
        );
    }
    cache.hits.get(&(pattern.to_string(), ext_key)).cloned()
}

fn cache_current_corpus() -> Option<Arc<CachedCorpus>> {
    let tid = std::thread::current().id();
    let guard = SCAN_CACHE.lock().ok()?;
    guard.as_ref()?.get(&tid)?.corpus.clone()
}

fn cache_store_corpus(root: &Path, corpus: Arc<CachedCorpus>) -> Arc<CachedCorpus> {
    let tid = std::thread::current().id();
    if let Ok(mut guard) = SCAN_CACHE.lock()
        && let Some(cache) = guard.as_mut().and_then(|m| m.get_mut(&tid))
        && cache.root == root
    {
        return cache.corpus.get_or_insert(corpus).clone();
    }
    corpus
}

fn cache_store_hits(root: &Path, extensions: &[&str], entries: Vec<(String, Vec<PathBuf>)>) {
    let tid = std::thread::current().id();
    let req_norm = normalize_exts(extensions);
    if let Ok(mut guard) = SCAN_CACHE.lock()
        && let Some(cache) = guard.as_mut().and_then(|m| m.get_mut(&tid))
        && cache.root == root
        && let Some(ext_key) = cache_ext_key(&cache.extensions, &req_norm)
    {
        for (pat, paths) in entries {
            cache.hits.entry((pat, ext_key.clone())).or_insert(paths);
        }
    }
}

fn cache_ensure_corpus(root: &Path, snapshot: &CacheStateSnapshot) -> Arc<CachedCorpus> {
    if let Some(ref corpus) = snapshot.corpus {
        return corpus.clone();
    }
    let ext_refs: Vec<&str> = snapshot.cache_exts.iter().map(String::as_str).collect();
    let loaded = load_corpus(root, &ext_refs);
    cache_store_corpus(root, loaded)
}

fn collect_source_files(root: &Path, extensions: &[&str]) -> Vec<PathBuf> {
    let mut files = if crate::vfs::is_broker_active() {
        crate::vfs::walk_files_to_read(root, false, extensions)
    } else {
        let collected: Arc<Mutex<Vec<PathBuf>>> = Arc::new(Mutex::new(Vec::new()));
        let walker = crate::vfs::walk_builder(root, false)
            .threads(worker_threads())
            .build_parallel();

        walker.run(|| {
            let collected = Arc::clone(&collected);
            Box::new(move |entry| {
                if cancelled() {
                    return WalkState::Quit;
                }
                let Ok(entry) = entry else {
                    return WalkState::Continue;
                };
                if is_supported_source_file(&entry, extensions)
                    && let Ok(mut g) = collected.lock()
                {
                    g.push(entry.path().to_path_buf());
                }
                WalkState::Continue
            })
        });
        collected
            .lock()
            .map(|mut v| std::mem::take(&mut *v))
            .unwrap_or_default()
    };
    files.sort();
    files
}

fn reserve_cache_budget(budget_used: &AtomicUsize, len: usize) -> bool {
    budget_used
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |cur| {
            cur.checked_add(len).filter(|&next| next <= MAX_CACHE_BYTES)
        })
        .is_ok()
}

fn append_cached_bytes(
    local_bytes: &mut Vec<u8>,
    chunk_idx: usize,
    bytes: &[u8],
    budget_used: &AtomicUsize,
) -> CachedFile {
    if bytes.len() as u64 > MAX_FILE_BYTES {
        return CachedFile::Skip;
    }
    let start = local_bytes.len();
    let Some(end) = start.checked_add(bytes.len()) else {
        return CachedFile::OnDisk;
    };
    let (Ok(chunk_u16), Ok(start_u32), Ok(end_u32)) = (
        u16::try_from(chunk_idx),
        u32::try_from(start),
        u32::try_from(end),
    ) else {
        return CachedFile::OnDisk;
    };
    if !reserve_cache_budget(budget_used, bytes.len()) {
        return CachedFile::OnDisk;
    }
    local_bytes.extend_from_slice(bytes);
    CachedFile::InMem {
        chunk: chunk_u16,
        start: start_u32,
        end: end_u32,
    }
}

fn load_corpus(root: &Path, extensions: &[&str]) -> Arc<CachedCorpus> {
    let paths = collect_source_files(root, extensions);
    if paths.is_empty() {
        return Arc::new(CachedCorpus {
            files: Vec::new(),
            chunks: Vec::new(),
        });
    }

    let budget_used = AtomicUsize::new(0);
    if crate::vfs::is_broker_active() {
        const BATCH: usize = 256;
        let n_batches = paths.len().div_ceil(BATCH);
        let threads = worker_threads().min(n_batches).max(1);
        let next = AtomicUsize::new(0);
        let worker_outputs = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for chunk_idx in 0..threads {
                let paths_ref = &paths;
                let budget_ref = &budget_used;
                let next_ref = &next;
                handles.push(scope.spawn(move || {
                    let mut local_bytes: Vec<u8> = Vec::new();
                    let mut local_entries: Vec<(usize, CachedFile)> = Vec::new();
                    loop {
                        let b = next_ref.fetch_add(1, Ordering::Relaxed);
                        if b >= n_batches {
                            break;
                        }
                        let start = b * BATCH;
                        let batch_paths = &paths_ref[start..(start + BATCH).min(paths_ref.len())];
                        if cancelled() {
                            for i in 0..batch_paths.len() {
                                local_entries.push((start + i, CachedFile::OnDisk));
                            }
                            continue;
                        }
                        let contents = crate::vfs::read_files_batch(batch_paths, MAX_FILE_BYTES);
                        for (i, bytes_opt) in contents.into_iter().enumerate() {
                            let state = match bytes_opt {
                                Some(bytes) => append_cached_bytes(
                                    &mut local_bytes,
                                    chunk_idx,
                                    &bytes,
                                    budget_ref,
                                ),
                                None => CachedFile::Skip,
                            };
                            local_entries.push((start + i, state));
                        }
                    }
                    (local_bytes, local_entries)
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().unwrap_or_default())
                .collect::<Vec<_>>()
        });

        let mut chunks: Vec<Vec<u8>> = Vec::with_capacity(threads);
        let mut states = vec![CachedFile::OnDisk; paths.len()];
        for (local_bytes, local_entries) in worker_outputs {
            chunks.push(local_bytes);
            for (idx, state) in local_entries {
                if let Some(slot) = states.get_mut(idx) {
                    *slot = state;
                }
            }
        }
        let files = paths.into_iter().zip(states).collect();
        return Arc::new(CachedCorpus { files, chunks });
    }

    let n_threads = worker_threads().min(paths.len()).max(1);
    let chunk_size = paths.len().div_ceil(n_threads);
    let worker_outputs = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n_threads);
        for (chunk_idx, path_chunk) in paths.chunks(chunk_size).enumerate() {
            let budget_ref = &budget_used;
            handles.push(scope.spawn(move || {
                let mut local_bytes: Vec<u8> = Vec::new();
                let mut local_files: Vec<(PathBuf, CachedFile)> =
                    Vec::with_capacity(path_chunk.len());
                let mut buf: Vec<u8> = Vec::new();
                for path in path_chunk {
                    if cancelled() {
                        local_files.push((path.clone(), CachedFile::OnDisk));
                        continue;
                    }
                    buf.clear();
                    let state = match File::open(path) {
                        Ok(file) => {
                            if file.take(MAX_FILE_BYTES + 1).read_to_end(&mut buf).is_err() {
                                CachedFile::Skip
                            } else {
                                append_cached_bytes(&mut local_bytes, chunk_idx, &buf, budget_ref)
                            }
                        }
                        Err(_) => CachedFile::Skip,
                    };
                    local_files.push((path.clone(), state));
                }
                (local_bytes, local_files)
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_default())
            .collect::<Vec<_>>()
    });

    let mut chunks = Vec::with_capacity(n_threads);
    let mut files = Vec::with_capacity(paths.len());
    for (local_bytes, local_files) in worker_outputs {
        chunks.push(local_bytes);
        files.extend(local_files);
    }
    Arc::new(CachedCorpus { files, chunks })
}

/// A search pattern. VB, Pascal and SQL name things in any case, so their files are matched
/// ignoring case (`regex_escape` gives non-ASCII letters both cases); that matcher is built on
/// the first such file.
#[derive(Clone)]
struct Matcher {
    exact: grep_regex::RegexMatcher,
    pattern: Arc<str>,
    folded: Arc<OnceLock<Option<grep_regex::RegexMatcher>>>,
}

impl Matcher {
    fn new(pattern: &str) -> Result<Self, String> {
        Ok(Self {
            exact: RegexMatcherBuilder::new()
                .build(pattern)
                .map_err(|e| format!("invalid search pattern `{pattern}`: {e}"))?,
            pattern: pattern.into(),
            folded: Arc::default(),
        })
    }

    fn at(&self, path: &Path) -> &grep_regex::RegexMatcher {
        static CI_EXTS: OnceLock<Vec<&'static str>> = OnceLock::new();
        let ci_exts = CI_EXTS.get_or_init(|| {
            crate::lang::all_languages()
                .iter()
                .filter(|l| l.id().is_case_insensitive())
                .flat_map(|l| l.extensions().iter().copied())
                .collect()
        });
        if !path_has_ext(path, ci_exts) {
            return &self.exact;
        }
        self.folded
            .get_or_init(|| {
                let mut b = RegexMatcherBuilder::new();
                b.case_insensitive(true).build(&self.pattern).ok()
            })
            .as_ref()
            .unwrap_or(&self.exact)
    }
}

type PatternGroup = (Option<Matcher>, Vec<(usize, Matcher)>);

/// The patterns of `groups` that match `slice`.
fn match_slice_groups(
    searcher: &mut Searcher,
    slice: &[u8],
    groups: &[PatternGroup],
    path: &Path,
) -> Vec<usize> {
    let mut matched = Vec::new();
    for (combined_opt, matchers) in groups {
        if let Some(combined) = combined_opt
            && !has_match(searcher, combined, path, slice)
        {
            continue;
        }
        for (pat_idx, m) in matchers {
            if has_match(searcher, m, path, slice) {
                matched.push(*pat_idx);
            }
        }
    }
    matched
}

fn scan_corpus_groups(
    corpus: &CachedCorpus,
    ext_filter: Option<&[&str]>,
    groups: &[PatternGroup],
    total_pats: usize,
) -> Vec<Vec<PathBuf>> {
    let mut merged: Vec<Vec<PathBuf>> = vec![Vec::new(); total_pats];
    if total_pats == 0 {
        return merged;
    }
    let found = scan_corpus(corpus, ext_filter, |searcher, path, slice| {
        let idxs = match_slice_groups(searcher, slice, groups, path);
        (!idxs.is_empty()).then_some(idxs)
    });
    for (path, idxs) in found {
        for i in idxs {
            if let Some(slot) = merged.get_mut(i) {
                slot.push(path.clone());
            }
        }
    }
    merged
}

/// Runs `classify` over the bytes of every corpus file `ext_filter` admits, on all worker
/// threads, and keeps what it returns, in corpus order (broker-read files last).
fn scan_corpus<T: Send>(
    corpus: &CachedCorpus,
    ext_filter: Option<&[&str]>,
    classify: impl Fn(&mut Searcher, &Path, &[u8]) -> Option<T> + Sync,
) -> Vec<(PathBuf, T)> {
    if corpus.files.is_empty() {
        return Vec::new();
    }
    let broker_active = crate::vfs::is_broker_active();
    let n_threads = worker_threads().min(corpus.files.len()).max(1);
    let chunk_size = corpus.files.len().div_ceil(n_threads);
    let classify = &classify;

    let (mut found, on_disk_broker) = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n_threads);
        for chunk in corpus.files.chunks(chunk_size) {
            handles.push(scope.spawn(move || {
                let mut searcher = SearcherBuilder::new()
                    .binary_detection(BinaryDetection::quit(b'\x00'))
                    .heap_limit(Some(MAX_FILE_BYTES as usize))
                    .build();
                let mut buf: Vec<u8> = Vec::new();
                let mut local: Vec<(PathBuf, T)> = Vec::new();
                let mut local_on_disk: Vec<PathBuf> = Vec::new();
                for (path, state) in chunk {
                    if cancelled() {
                        break;
                    }
                    if let Some(exts) = ext_filter
                        && !path_has_ext(path, exts)
                    {
                        continue;
                    }
                    let slice = match state {
                        CachedFile::Skip => continue,
                        CachedFile::InMem { chunk, start, end } => {
                            let Some(slice) = corpus
                                .chunks
                                .get(*chunk as usize)
                                .and_then(|c| c.get(*start as usize..*end as usize))
                            else {
                                continue;
                            };
                            slice
                        }
                        CachedFile::OnDisk if broker_active => {
                            local_on_disk.push(path.clone());
                            continue;
                        }
                        CachedFile::OnDisk => {
                            buf.clear();
                            let Ok(file) = File::open(path) else {
                                continue;
                            };
                            if file.take(MAX_FILE_BYTES + 1).read_to_end(&mut buf).is_err()
                                || buf.len() as u64 > MAX_FILE_BYTES
                            {
                                continue;
                            }
                            &buf[..]
                        }
                    };
                    if let Some(t) = classify(&mut searcher, path, slice) {
                        local.push((path.clone(), t));
                    }
                }
                (local, local_on_disk)
            }));
        }
        let mut found: Vec<(PathBuf, T)> = Vec::new();
        let mut on_disk_all: Vec<PathBuf> = Vec::new();
        for h in handles {
            if let Ok((part, part_disk)) = h.join() {
                found.extend(part);
                on_disk_all.extend(part_disk);
            }
        }
        (found, on_disk_all)
    });

    if broker_active && !on_disk_broker.is_empty() && !cancelled() {
        for (file_idx, t) in broker_scan(&on_disk_broker, classify) {
            if let Some(path) = on_disk_broker.get(file_idx) {
                found.push((path.clone(), t));
            }
        }
    }
    found
}

/// Of `words`, those some file of the active `with_scan_cache` corpus has as a whole word, in any
/// case; `None` outside one. One pass over the corpus however many words are asked for.
/// `words` must be ASCII-lowercased and made of ASCII letters, digits and `_` only. Any other
/// byte ends a word, as `(?-u)\b` does in the patterns that look the words up.
pub fn mentioned_words<'w>(
    root: &Path,
    extensions: &[&str],
    words: &'w HashSet<String>,
) -> Option<HashSet<&'w str>> {
    let snapshot = cache_snapshot_for(root, extensions)?;
    let corpus = cache_ensure_corpus(root, &snapshot);
    let ext_filter = (!snapshot.ext_key.is_empty()).then_some(extensions);
    let longest = words.iter().map(String::len).max().unwrap_or(0);
    let found = scan_corpus(&corpus, ext_filter, |_, _, slice| {
        let mut here: HashSet<&'w str> = HashSet::new();
        let mut token = String::new();
        for w in slice.split(|b| !(b.is_ascii_alphanumeric() || *b == b'_')) {
            if w.is_empty() || w.len() > longest {
                continue;
            }
            token.clear();
            token.extend(w.iter().map(|b| char::from(b.to_ascii_lowercase())));
            if let Some(k) = words.get(&token) {
                here.insert(k.as_str());
            }
        }
        (!here.is_empty()).then_some(here)
    });
    Some(found.into_iter().flat_map(|(_, h)| h).collect())
}

/// Source files of the active `with_scan_cache` corpus, walked once per cache; `None` outside one.
pub fn cached_source_files(root: &Path, extensions: &[&str]) -> Option<Vec<PathBuf>> {
    let snapshot = cache_snapshot_for(root, extensions)?;
    let corpus = cache_ensure_corpus(root, &snapshot);
    Some(corpus.files.iter().map(|(p, _)| p.clone()).collect())
}

/// Discovers source files (once per cache) and scans any uncached regex patterns in batched
/// parallel passes so repeated queries in `with_scan_cache` perform zero extra directory walks.
pub fn prescan_patterns(
    root: &Path,
    patterns: &[String],
    extensions: &[&str],
) -> Result<(), String> {
    let Some(snapshot) = cache_snapshot_for(root, extensions) else {
        return Ok(());
    };

    let mut pending: Vec<String> = Vec::new();
    let mut seen_pending: HashSet<&str> = HashSet::new();
    for p in patterns {
        if !snapshot.known_keys.contains(p.as_str()) && seen_pending.insert(p.as_str()) {
            pending.push(p.clone());
        }
    }
    if pending.is_empty() && snapshot.corpus.is_some() {
        return Ok(());
    }

    let corpus = cache_ensure_corpus(root, &snapshot);
    if pending.is_empty() {
        return Ok(());
    }

    let mut groups: Vec<PatternGroup> = Vec::new();
    let mut flat_pats: Vec<String> = Vec::new();
    for chunk in pending.chunks(16) {
        let mut matchers: Vec<(usize, Matcher)> = Vec::with_capacity(chunk.len());
        let mut valid_pats: Vec<String> = Vec::with_capacity(chunk.len());
        for pat in chunk {
            if let Ok(m) = Matcher::new(pat) {
                let idx = flat_pats.len();
                flat_pats.push(pat.clone());
                valid_pats.push(pat.clone());
                matchers.push((idx, m));
            }
        }
        if matchers.is_empty() {
            continue;
        }
        let combined_matcher = if valid_pats.len() > 1 {
            let combined = valid_pats
                .iter()
                .map(|p| format!("(?:{p})"))
                .collect::<Vec<_>>()
                .join("|");
            Matcher::new(&combined).ok()
        } else {
            None
        };
        groups.push((combined_matcher, matchers));
    }

    if flat_pats.is_empty() {
        return Ok(());
    }

    let ext_filter = (!snapshot.ext_key.is_empty()).then_some(extensions);
    let per_pat_hits = scan_corpus_groups(&corpus, ext_filter, &groups, flat_pats.len());
    let mut stored: Vec<(String, Vec<PathBuf>)> = Vec::with_capacity(flat_pats.len());
    for (pat, mut paths) in flat_pats.into_iter().zip(per_pat_hits) {
        sort_paths_prod_first(&mut paths);
        stored.push((pat, paths));
    }

    cache_store_hits(root, extensions, stored);
    Ok(())
}

thread_local! {
    /// The file a `src/a.rs helper` query names: searched even when `--exclude`, an ignore
    /// file or the hidden-file rule keeps it out of the walk.
    static PINNED_FILE: Cell<Option<PathBuf>> = const { Cell::new(None) };
}

/// Runs `f` with `file` pinned: the candidate searches inside it list `file` when it matches,
/// one `--exclude` hides only when `vfs::name_file` took it.
pub fn with_pinned_file<R>(file: &Path, f: impl FnOnce() -> R) -> R {
    let prev = PINNED_FILE.replace(Some(file.to_path_buf()));
    let res = f();
    PINNED_FILE.set(prev);
    res
}

/// Why a file a query names is missing from the answer, if it is: the reader skips files over
/// `MAX_FILE_BYTES`, unreadable, binary or UTF-16 ones (NUL bytes) and too deeply nested ones
/// without a word, which would pass for an empty file.
pub fn unread_file_note(file: &Path) -> Option<String> {
    let why = match crate::vfs::read_file_capped(file, MAX_FILE_BYTES) {
        None => format!("unreadable or over {} MB", MAX_FILE_BYTES >> 20),
        Some(bytes) if bytes.contains(&0) => "binary or UTF-16".to_string(),
        Some(_) if crate::vfs::was_too_deep(file) => "nested too deep".to_string(),
        Some(_) => return None,
    };
    let name = file
        .file_name()
        .unwrap_or(file.as_os_str())
        .to_string_lossy();
    Some(format!("`{name}` not read: {why}"))
}

/// The pinned file and its bytes when it sits below `root`, has one of `extensions` and is not
/// `walked` already.
fn pinned_unwalked(
    root: &Path,
    extensions: &[&str],
    walked: impl Fn(&Path) -> bool,
) -> Option<(PathBuf, Vec<u8>)> {
    let file = PINNED_FILE.with(|p| {
        let file = p.take();
        p.set(file.clone());
        file
    })?;
    if !file.starts_with(root) || !path_has_ext(&file, extensions) || walked(&file) {
        return None;
    }
    let bytes = crate::vfs::read_file_capped(&file, MAX_FILE_BYTES)?;
    Some((file, bytes))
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
    let mut files = all_candidate_files(root, pattern, extensions, hidden)?;
    if let Some((file, bytes)) = pinned_unwalked(root, extensions, |f| files.iter().any(|p| p == f))
        && let Ok(matcher) = Matcher::new(pattern)
        && has_match(&mut SearcherBuilder::new().build(), &matcher, &file, &bytes)
    {
        files.insert(0, file);
    }
    let total_matched = files.len();
    files.truncate(max_files);
    Ok(CandidateScan {
        files,
        total_matched,
    })
}

/// Every walked file of `extensions` matching `pattern`, production code first.
fn all_candidate_files(
    root: &Path,
    pattern: &str,
    extensions: &[&str],
    hidden: bool,
) -> Result<Vec<PathBuf>, String> {
    if !hidden && let Some(files) = cache_get_hit(root, extensions, pattern) {
        return Ok(files);
    }

    let matcher = Matcher::new(pattern)?;

    if !hidden && let Some(snapshot) = cache_snapshot_for(root, extensions) {
        let corpus = cache_ensure_corpus(root, &snapshot);
        let ext_filter = (!snapshot.ext_key.is_empty()).then_some(extensions);
        let groups = vec![(None, vec![(0, matcher)])];
        let mut files = scan_corpus_groups(&corpus, ext_filter, &groups, 1)
            .into_iter()
            .next()
            .unwrap_or_default();
        sort_paths_prod_first(&mut files);
        cache_store_hits(root, extensions, vec![(pattern.to_string(), files.clone())]);
        return Ok(files);
    }

    if crate::vfs::is_broker_active() {
        let candidates = crate::vfs::walk_files_to_read(root, hidden, extensions);
        let mut files = filter_paths_matching_matcher(&candidates, &matcher);
        sort_paths_prod_first(&mut files);
        return Ok(files);
    }

    let results: Arc<Mutex<Vec<PathBuf>>> = Arc::new(Mutex::new(Vec::new()));

    let walker = crate::vfs::walk_builder(root, hidden)
        .threads(worker_threads())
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

            if path_match(&mut searcher, &matcher, path)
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
    Ok(files)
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
    let mut scan = scan_owner_and_symbol_walk(
        root,
        owner_pat,
        symbol_pat,
        combined_pat,
        extensions,
        max_owner,
        max_symbol_only,
    )?;
    if let Some((file, bytes)) = pinned_unwalked(root, extensions, |f| {
        scan.source_files.iter().any(|p| p == f)
    }) && let (Ok(m_owner), Ok(m_symbol)) = (Matcher::new(owner_pat), Matcher::new(symbol_pat))
    {
        let mut searcher = SearcherBuilder::new().build();
        let list = match (
            has_match(&mut searcher, &m_owner, &file, &bytes),
            has_match(&mut searcher, &m_symbol, &file, &bytes),
        ) {
            (true, true) => Some(&mut scan.owner_and_symbol),
            (true, false) => Some(&mut scan.owner_only),
            (false, true) => Some(&mut scan.symbol_only),
            (false, false) => None,
        };
        if let Some(list) = list {
            list.insert(0, file.clone());
        }
        scan.source_files.push(file);
    }
    Ok(scan)
}

fn scan_owner_and_symbol_walk(
    root: &Path,
    owner_pat: &str,
    symbol_pat: &str,
    combined_pat: &str,
    extensions: &[&str],
    max_owner: usize,
    max_symbol_only: usize,
) -> Result<TwoPhaseScan, String> {
    if let Some(snapshot) = cache_snapshot_for(root, extensions) {
        let pats = [owner_pat.to_string(), symbol_pat.to_string()];
        prescan_patterns(root, &pats, extensions)?;
        if let (Some(owner_hits), Some(sym_hits)) = (
            cache_get_hit(root, extensions, owner_pat),
            cache_get_hit(root, extensions, symbol_pat),
        ) {
            let corpus = cache_current_corpus();
            let is_full = snapshot.ext_key.is_empty();
            let source_files = corpus
                .as_ref()
                .map(|c| {
                    c.files
                        .iter()
                        .filter(|(p, _)| is_full || path_has_ext(p, extensions))
                        .map(|(p, _)| p.clone())
                        .collect()
                })
                .unwrap_or_default();
            let sym_set: HashSet<&PathBuf> = sym_hits.iter().collect();
            let owner_set: HashSet<&PathBuf> = owner_hits.iter().collect();
            let mut oas = Vec::new();
            let mut oo = Vec::new();
            let mut so = Vec::new();
            for p in &owner_hits {
                if sym_set.contains(p) {
                    oas.push(p.clone());
                } else {
                    oo.push(p.clone());
                }
            }
            for p in &sym_hits {
                if !owner_set.contains(p) {
                    so.push(p.clone());
                }
            }
            let truncated_files =
                oas.len().saturating_sub(max_owner) + so.len().saturating_sub(max_symbol_only);
            oas.truncate(max_owner);
            oo.truncate(max_owner);
            so.truncate(max_symbol_only);
            return Ok(TwoPhaseScan {
                owner_and_symbol: oas,
                owner_only: oo,
                symbol_only: so,
                source_files,
                truncated_files,
            });
        }
    }

    let m_combined = Matcher::new(combined_pat)?;
    let m_owner = Matcher::new(owner_pat)?;
    let m_symbol = Matcher::new(symbol_pat)?;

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

    let walker = crate::vfs::walk_builder(root, false)
        .threads(worker_threads())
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

            if !path_match(&mut searcher, &m_combined, path) {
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

            let has_owner = has_match(&mut searcher, &m_owner, path, &buf);
            let has_sym = has_match(&mut searcher, &m_symbol, path, &buf);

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

    let mut source_files = source_files
        .lock()
        .map_err(|_| "search lock poisoned".to_string())?
        .clone();
    source_files.sort();

    Ok(TwoPhaseScan {
        owner_and_symbol: oas,
        owner_only: oo,
        symbol_only: so,
        source_files,
        truncated_files,
    })
}

/// The 1-based lines of `files` that hold `name` as a whole word (in any case where the
/// language ignores it), whole-line comments left out. `loaded` has the sources already read.
pub fn word_lines<'s>(
    files: &[PathBuf],
    name: &str,
    loaded: impl Fn(&Path) -> Option<&'s str>,
) -> BTreeSet<(PathBuf, usize)> {
    let mut lines = BTreeSet::new();
    let Ok(matcher) = Matcher::new(&word_pattern(name)) else {
        return lines;
    };
    let mut searcher = SearcherBuilder::new().build();
    for path in files.iter().take_while(|_| !cancelled()) {
        let Some(lang) = for_path(path).map(|l| l.id()) else {
            continue;
        };
        let src = loaded(path).map(Cow::Borrowed);
        let src = src.or_else(|| read_source_utf8_or_cp1250(path).map(Cow::Owned));
        let sink = UTF8(|n, row| {
            let mut hits = word_hits(row, name, false, lang.is_case_insensitive());
            if hits.next().is_some() && !is_comment(row.trim(), lang) {
                lines.insert((path.clone(), n as usize));
            }
            Ok(true)
        });
        let _ = searcher.search_slice(matcher.at(path), src.unwrap_or_default().as_bytes(), sink);
    }
    lines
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
    let matcher = Matcher::new(pattern)?;

    let mut out = if let Some(corpus) = cache_current_corpus() {
        filter_paths_matching_corpus(paths, &corpus, &matcher)
    } else if crate::vfs::is_broker_active() {
        filter_paths_matching_matcher(paths, &matcher)
    } else {
        filter_paths_matching_local(paths, &matcher)
    };

    sort_paths_prod_first(&mut out);
    out.truncate(max_files);
    Ok(out)
}

fn filter_paths_matching_corpus(
    paths: &[PathBuf],
    corpus: &CachedCorpus,
    matcher: &Matcher,
) -> Vec<PathBuf> {
    let broker_active = crate::vfs::is_broker_active();
    let n_threads = worker_threads().min(paths.len()).max(1);
    let chunk_size = paths.len().div_ceil(n_threads);

    let (mut matched, broker_fallback) = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n_threads);
        for chunk in paths.chunks(chunk_size) {
            let matcher = matcher.clone();
            handles.push(scope.spawn(move || {
                let mut searcher = SearcherBuilder::new()
                    .binary_detection(BinaryDetection::quit(b'\x00'))
                    .heap_limit(Some(MAX_FILE_BYTES as usize))
                    .build();
                let mut matched = Vec::new();
                let mut fallback = Vec::new();
                for path in chunk {
                    if cancelled() {
                        break;
                    }
                    match corpus
                        .files
                        .binary_search_by(|(p, _)| p.as_path().cmp(path.as_path()))
                    {
                        Ok(idx) => match corpus.files.get(idx).map(|(_, s)| s) {
                            Some(CachedFile::Skip) => {}
                            Some(CachedFile::InMem { chunk, start, end }) => {
                                if let Some(slice) = corpus
                                    .chunks
                                    .get(*chunk as usize)
                                    .and_then(|c| c.get(*start as usize..*end as usize))
                                    && has_match(&mut searcher, &matcher, path, slice)
                                {
                                    matched.push(path.clone());
                                }
                            }
                            Some(CachedFile::OnDisk) | None => {
                                if broker_active {
                                    fallback.push(path.clone());
                                } else if path_match(&mut searcher, &matcher, path) {
                                    matched.push(path.clone());
                                }
                            }
                        },
                        Err(_) => {
                            if broker_active {
                                fallback.push(path.clone());
                            } else if path_match(&mut searcher, &matcher, path) {
                                matched.push(path.clone());
                            }
                        }
                    }
                }
                (matched, fallback)
            }));
        }
        let mut all = Vec::new();
        let mut all_fallback = Vec::new();
        for h in handles {
            if let Ok((part, fb)) = h.join() {
                all.extend(part);
                all_fallback.extend(fb);
            }
        }
        (all, all_fallback)
    });

    if broker_active && !broker_fallback.is_empty() && !cancelled() {
        matched.extend(filter_paths_matching_matcher(&broker_fallback, matcher));
    }
    matched
}

fn filter_paths_matching_local(paths: &[PathBuf], matcher: &Matcher) -> Vec<PathBuf> {
    if paths.is_empty() {
        return Vec::new();
    }
    let n_threads = worker_threads().min(paths.len()).max(1);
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
                    if cancelled() {
                        break;
                    }
                    if path_match(&mut searcher, &matcher, path) {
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
}

/// Broker mode: reads `paths` in batches on all worker threads and keeps what `classify` returns
/// for each file's bytes, in the order of `paths`.
fn broker_scan<T: Send>(
    paths: &[PathBuf],
    classify: impl Fn(&mut Searcher, &Path, &[u8]) -> Option<T> + Sync,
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
                                && let Some(path) = chunk.get(i)
                                && let Some(t) = classify(&mut searcher, path, &bytes)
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

fn has_match(searcher: &mut Searcher, matcher: &Matcher, path: &Path, buf: &[u8]) -> bool {
    let mut sink = FirstMatchSink { found: false };
    searcher
        .search_slice(matcher.at(path), buf, &mut sink)
        .is_ok()
        && sink.found
}

fn path_match(searcher: &mut Searcher, matcher: &Matcher, path: &Path) -> bool {
    let mut sink = FirstMatchSink { found: false };
    searcher
        .search_path(matcher.at(path), path, &mut sink)
        .is_ok()
        && sink.found
}

fn filter_paths_matching_matcher(paths: &[PathBuf], matcher: &Matcher) -> Vec<PathBuf> {
    broker_scan(paths, |s, path, buf| {
        has_match(s, matcher, path, buf).then_some(())
    })
    .into_iter()
    .map(|(i, ())| paths[i].clone())
    .collect()
}

fn scan_owner_and_symbol_broker(
    root: &Path,
    m_combined: &Matcher,
    m_owner: &Matcher,
    m_symbol: &Matcher,
    extensions: &[&str],
    max_owner: usize,
    max_symbol_only: usize,
) -> Result<TwoPhaseScan, String> {
    let mut source_files = crate::vfs::walk_files_to_read(root, false, extensions);
    source_files.sort();
    let mut oas = Vec::new();
    let mut oo = Vec::new();
    let mut so = Vec::new();

    let hits = broker_scan(&source_files, |s, path, buf| {
        has_match(s, m_combined, path, buf).then(|| {
            (
                has_match(s, m_owner, path, buf),
                has_match(s, m_symbol, path, buf),
            )
        })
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

fn path_has_ext(path: &Path, extensions: &[&str]) -> bool {
    let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
        return false;
    };
    extensions
        .iter()
        .any(|allowed| allowed.eq_ignore_ascii_case(ext))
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
    path_has_ext(entry.path(), extensions)
}

fn ends_with_ci(s: &str, suffix: &str) -> bool {
    s.len() >= suffix.len()
        && s.get(s.len() - suffix.len()..)
            .is_some_and(|tail| tail.eq_ignore_ascii_case(suffix))
}

fn sort_paths_prod_first(paths: &mut [PathBuf]) {
    // By path, then (stable) production first: the test check runs once per path.
    paths.sort();
    paths.sort_by_cached_key(|p| is_non_prod_path(p));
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn word_edges_need_a_word_character_at_the_edge() {
        // `\b$fetch` would need a word character before the `$`.
        assert_eq!(word_edges("$fetch"), ("", r"\b"));
        assert_eq!(word_edges("fetch"), (r"\b", r"\b"));
        assert_eq!(word_edges("x->"), (r"\b", ""));
    }

    #[test]
    fn scan_cache_serves_subset_extensions_and_filter_paths() -> Result<(), String> {
        let dir =
            std::env::temp_dir().join(format!("haluz-search-cache-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).map_err(|e| e.to_string())?;
        let java_a = dir.join("src/Alpha.java");
        let java_b = dir.join("src/Beta.java");
        let rs_c = dir.join("src/gamma.rs");
        std::fs::write(&java_a, "class Alpha { void targetSym() {} }")
            .map_err(|e| e.to_string())?;
        std::fs::write(&java_b, "class Beta { void other() {} }").map_err(|e| e.to_string())?;
        std::fs::write(&rs_c, "fn targetSym() {}").map_err(|e| e.to_string())?;

        let all_exts = ["java", "rs", "xml"];
        let out = with_scan_cache(&dir, &all_exts, || -> Result<(), String> {
            prescan_patterns(&dir, &["targetSym".to_string()], &all_exts)?;

            let java_only = find_candidate_files(&dir, "targetSym", &["java"], 10)?;
            assert_eq!(java_only.files, vec![java_a.clone()]);

            let alpha_subset = find_candidate_files(&dir, "Alpha", &["java"], 10)?;
            assert_eq!(alpha_subset.files, vec![java_a.clone()]);

            let filtered = filter_paths_matching(
                &[java_a.clone(), java_b.clone(), rs_c.clone()],
                "targetSym",
                10,
            )?;
            assert_eq!(filtered, vec![java_a.clone(), rs_c.clone()]);
            Ok(())
        });

        let _ = std::fs::remove_dir_all(&dir);
        out
    }
}
