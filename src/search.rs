use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::ThreadId;

use grep_regex::RegexMatcherBuilder;
use grep_searcher::{
    BinaryDetection, Searcher, SearcherBuilder, Sink, SinkMatch,
    sinks::{Lossy, UTF8},
};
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

#[derive(Default)]
struct CachedCorpus {
    files: Vec<(PathBuf, CachedFile)>,
    chunks: Vec<Vec<u8>>,
}

struct ScanCache {
    root: PathBuf,
    extensions: Vec<String>,
    corpus: Option<Arc<CachedCorpus>>,
    hits: HashMap<(String, String), Vec<PathBuf>>,
    /// Corpora of files `corpus` lacks (dotfiles, text no layer reads), by extensions and
    /// whether hidden files count; `None` for one searched once so far.
    others: HashMap<(Vec<String>, bool), Option<Arc<CachedCorpus>>>,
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
                others: HashMap::new(),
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

impl CacheStateSnapshot {
    /// What to filter the corpus by: nothing when all of it was asked for.
    fn ext_filter<'e>(&self, extensions: &'e [&'e str]) -> Option<&'e [&'e str]> {
        (!self.ext_key.is_empty()).then_some(extensions)
    }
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
    let loaded = load_corpus(root, &ext_refs, false, 0);
    cache_store_corpus(root, loaded)
}

fn collect_source_files(root: &Path, extensions: &[&str], hidden: bool) -> Vec<PathBuf> {
    collect_files(root, hidden, extensions, |p| path_has_ext(p, extensions))
}

/// The walked files `wanted` takes, sorted; the Windows broker walks for `extensions` (all files
/// when empty).
fn collect_files(
    root: &Path,
    hidden: bool,
    extensions: &[&str],
    wanted: impl Fn(&Path) -> bool + Sync,
) -> Vec<PathBuf> {
    let mut files = if crate::vfs::is_broker_active() {
        let mut files = match extensions {
            [] => crate::vfs::walk_files(root, hidden, &[]),
            _ => crate::vfs::walk_files_to_read(root, hidden, extensions),
        };
        files.retain(|p| wanted(p));
        files
    } else {
        let collected: Mutex<Vec<PathBuf>> = Mutex::default();
        let walker = crate::vfs::walk_builder(root, hidden)
            .threads(worker_threads())
            .build_parallel();

        walker.run(|| {
            Box::new(|entry| {
                if cancelled() {
                    return WalkState::Quit;
                }
                let Ok(entry) = entry else {
                    return WalkState::Continue;
                };
                if is_unminified_file(&entry)
                    && wanted(entry.path())
                    && let Ok(mut g) = collected.lock()
                {
                    g.push(entry.path().to_path_buf());
                }
                WalkState::Continue
            })
        });
        collected.into_inner().unwrap_or_default()
    };
    files.sort();
    files
}
/// How many files a worker takes at once: over the Windows broker each read is a round trip.
fn batch_len() -> usize {
    if crate::vfs::is_broker_active() {
        256
    } else {
        16
    }
}

fn searcher() -> Searcher {
    SearcherBuilder::new()
        .binary_detection(BinaryDetection::quit(b'\x00'))
        .heap_limit(Some(MAX_FILE_BYTES as usize))
        .build()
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

/// The bytes of `paths`; a source file that cannot be read is noted for the answer.
fn read_batch(paths: &[PathBuf]) -> Vec<Option<Vec<u8>>> {
    let read = crate::vfs::read_files_batch(paths, MAX_FILE_BYTES);
    for (path, bytes) in paths.iter().zip(&read) {
        if bytes.as_ref().is_none_or(|b| b.contains(&0)) && for_path(path).is_some() {
            crate::vfs::note_unread(path);
        }
    }
    read
}

/// The files the scan cache's own corpus does not cover. The first search reads them from disk,
/// as most queries make only one; the next keeps them in memory: an impact run looks up dozens
/// of config keys, each once walked and opened the whole tree.
fn other_corpus(root: &Path, extensions: &[&str], hidden: bool) -> Arc<CachedCorpus> {
    let tid = std::thread::current().id();
    let key = (normalize_exts(extensions), hidden);
    let mut again = false;
    let mut held = 0;
    if let Ok(mut guard) = SCAN_CACHE.lock()
        && let Some(cache) = guard.as_mut().and_then(|m| m.get_mut(&tid))
        && cache.root == root
    {
        match cache.others.get(&key) {
            Some(Some(corpus)) => return corpus.clone(),
            Some(None) => {
                again = true;
                held = (cache.others.values().flatten().chain(&cache.corpus))
                    .flat_map(|c| &c.chunks)
                    .map(Vec::len)
                    .sum();
            }
            None => {
                cache.others.insert(key.clone(), None);
            }
        }
    }
    if !again {
        let walked = collect_source_files(root, extensions, hidden).into_iter();
        return Arc::new(CachedCorpus {
            files: walked.map(|p| (p, CachedFile::OnDisk)).collect(),
            chunks: Vec::new(),
        });
    }
    let corpus = load_corpus(root, extensions, hidden, held);
    if let Ok(mut guard) = SCAN_CACHE.lock()
        && let Some(cache) = guard.as_mut().and_then(|m| m.get_mut(&tid))
    {
        cache.others.insert(key, Some(corpus.clone()));
    }
    corpus
}

/// Reads the files into memory while they and the `held` bytes already there fit
/// `MAX_CACHE_BYTES`.
fn load_corpus(root: &Path, extensions: &[&str], hidden: bool, held: usize) -> Arc<CachedCorpus> {
    let paths = collect_source_files(root, extensions, hidden);
    let budget_used = AtomicUsize::new(held);
    let batches: Vec<(usize, &[PathBuf])> = paths.chunks(batch_len()).enumerate().collect();
    let read = par_map(&batches, |(chunk_idx, batch)| {
        let mut bytes = Vec::new();
        let mut states = vec![CachedFile::OnDisk; batch.len()];
        if !cancelled() {
            let contents = read_batch(batch);
            for (state, file) in states.iter_mut().zip(contents) {
                *state = file.map_or(CachedFile::Skip, |f| {
                    append_cached_bytes(&mut bytes, *chunk_idx, &f, &budget_used)
                });
            }
        }
        (bytes, states)
    });
    let mut corpus = CachedCorpus::default();
    for ((_, batch), out) in batches.iter().zip(read) {
        let (bytes, states) =
            out.unwrap_or_else(|| (Vec::new(), vec![CachedFile::OnDisk; batch.len()]));
        corpus.chunks.push(bytes);
        corpus.files.extend(batch.iter().cloned().zip(states));
    }
    Arc::new(corpus)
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
                .filter(|l| l.id.is_case_insensitive())
                .flat_map(|l| l.extensions.iter().copied())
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

/// For each of the patterns of `groups`, the files that match it, production code first.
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
    for paths in &mut merged {
        sort_paths_prod_first(paths);
    }
    merged
}

/// [`scan_files`] over every corpus file `ext_filter` admits.
fn scan_corpus<T: Send>(
    corpus: &CachedCorpus,
    ext_filter: Option<&[&str]>,
    classify: impl Fn(&mut Searcher, &Path, &[u8]) -> Option<T> + Sync,
) -> Vec<(PathBuf, T)> {
    let files: Vec<(&Path, CachedFile)> = (corpus.files.iter())
        .filter(|(p, _)| ext_filter.is_none_or(|exts| path_has_ext(p, exts)))
        .map(|(p, state)| (p.as_path(), *state))
        .collect();
    scan_files(&files, &corpus.chunks, classify)
}

/// Runs `classify` over the bytes of `files` on all worker threads and keeps what it returns, in
/// the order of `files`.
fn scan_files<T: Send>(
    files: &[(&Path, CachedFile)],
    chunks: &[Vec<u8>],
    classify: impl Fn(&mut Searcher, &Path, &[u8]) -> Option<T> + Sync,
) -> Vec<(PathBuf, T)> {
    let batches: Vec<_> = files.chunks(batch_len()).collect();
    let found = par_map(&batches, |batch| {
        let mut found = Vec::new();
        if cancelled() {
            return found;
        }
        let mut searcher = searcher();
        let on_disk: Vec<PathBuf> = (batch.iter())
            .filter(|(_, state)| matches!(state, CachedFile::OnDisk))
            .map(|(p, _)| p.to_path_buf())
            .collect();
        let mut read = read_batch(&on_disk).into_iter();
        for (path, state) in *batch {
            let from_disk;
            let bytes = match state {
                CachedFile::Skip => None,
                CachedFile::InMem { chunk, start, end } => (chunks.get(*chunk as usize))
                    .and_then(|c| c.get(*start as usize..*end as usize)),
                CachedFile::OnDisk => {
                    from_disk = read.next().flatten();
                    from_disk.as_deref()
                }
            };
            if let Some(t) = bytes.and_then(|b| classify(&mut searcher, path, b)) {
                found.push((path.to_path_buf(), t));
            }
        }
        found
    });
    found.into_iter().flatten().flatten().collect()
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
    let longest = words.iter().map(String::len).max().unwrap_or(0);
    let found = scan_corpus(&corpus, snapshot.ext_filter(extensions), |_, _, slice| {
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
/// Also those of other extensions than asked for: a TypeScript import may name a `.vue` file.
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
        let first = flat_pats.len();
        let mut matchers: Vec<(usize, Matcher)> = Vec::with_capacity(chunk.len());
        for pat in chunk {
            if let Ok(m) = Matcher::new(pat) {
                matchers.push((flat_pats.len(), m));
                flat_pats.push(pat.clone());
            }
        }
        let any_of = format!("(?:{})", flat_pats[first..].join(")|(?:"));
        let combined = (matchers.len() > 1).then(|| Matcher::new(&any_of).ok());
        groups.push((combined.flatten(), matchers));
    }

    let ext_filter = snapshot.ext_filter(extensions);
    let per_pat_hits = scan_corpus_groups(&corpus, ext_filter, &groups, flat_pats.len());
    let stored = flat_pats.into_iter().zip(per_pat_hits).collect();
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
    let groups = [(None, vec![(0, Matcher::new(pattern)?)])];
    let snapshot = (!hidden).then(|| cache_snapshot_for(root, extensions));
    let mut hits = if let Some(snapshot) = snapshot.flatten() {
        let corpus = cache_ensure_corpus(root, &snapshot);
        scan_corpus_groups(&corpus, snapshot.ext_filter(extensions), &groups, 1)
    } else {
        let corpus = other_corpus(root, extensions, hidden);
        scan_corpus_groups(&corpus, None, &groups, 1)
    };
    let files = hits.pop().unwrap_or_default();
    if !hidden {
        cache_store_hits(root, extensions, vec![(pattern.to_string(), files.clone())]);
    }
    Ok(files)
}

/// The files that match `owner_pat`, `symbol_pat` or both, from one walk over `root`.
pub fn scan_owner_and_symbol(
    root: &Path,
    owner_pat: &str,
    symbol_pat: &str,
    extensions: &[&str],
    max_owner: usize,
    max_symbol_only: usize,
) -> Result<TwoPhaseScan, String> {
    let _cache = (!scan_cached(root, extensions)).then(|| open_scan_cache(root, extensions));
    let pats = [owner_pat.to_string(), symbol_pat.to_string()];
    prescan_patterns(root, &pats, extensions)?;
    let owner = find_candidate_files(root, owner_pat, extensions, usize::MAX)?.files;
    let mut symbol_only = find_candidate_files(root, symbol_pat, extensions, usize::MAX)?.files;
    let mut source_files = cached_source_files(root, extensions).unwrap_or_default();
    source_files.retain(|p| path_has_ext(p, extensions));
    if let Some((file, _)) =
        pinned_unwalked(root, extensions, |f| source_files.iter().any(|p| p == f))
    {
        source_files.push(file);
    }

    let named: HashSet<&PathBuf> = symbol_only.iter().collect();
    let (mut owner_and_symbol, mut owner_only): (Vec<_>, Vec<_>) =
        owner.iter().cloned().partition(|p| named.contains(p));
    let owners: HashSet<&PathBuf> = owner.iter().collect();
    symbol_only.retain(|p| !owners.contains(p));
    // Owner-only overflow is not counted: callers parse only a small prefix of that list anyway.
    let truncated_files = owner_and_symbol.len().saturating_sub(max_owner)
        + symbol_only.len().saturating_sub(max_symbol_only);
    owner_and_symbol.truncate(max_owner);
    owner_only.truncate(max_owner);
    symbol_only.truncate(max_symbol_only);
    Ok(TwoPhaseScan {
        owner_and_symbol,
        owner_only,
        symbol_only,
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
        let Some(lang) = for_path(path).map(|l| l.id) else {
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

/// Extensions of files haluz does not parse whose text is no code either: media, archives,
/// binaries, prose and data, and keys, which an answer must not point into. Any other counts as
/// code, so an unknown one is not passed over.
const NOT_CODE_EXTENSIONS: &[&str] = &[
    "7z", "a", "adoc", "asc", "avif", "bin", "bmp", "bz2", "cer", "class", "crt", "csv", "dat",
    "db", "diff", "dll", "dylib", "env", "eot", "exe", "gif", "gpg", "gz", "heic", "icns", "ico",
    "jar", "jks", "jpeg", "jpg", "key", "keystore", "lib", "lock", "log", "map", "mov", "mp3",
    "mp4", "o", "obj", "ogg", "otf", "p12", "patch", "pdf", "pem", "pfx", "png", "po", "pot",
    "psd", "pub", "pyc", "rar", "rst", "snap", "so", "sqlite", "svg", "tar", "tgz", "tif", "tiff",
    "tsv", "ttf", "txt", "war", "wasm", "wav", "webm", "webp", "woff", "woff2", "xz", "zip", "zst",
];

/// The same for files without an extension; a `Makefile` or a script in `bin/` counts.
const NOT_CODE_NAMES: &[&str] = &[
    "authors",
    "changelog",
    "changes",
    "contributors",
    "copying",
    "copyright",
    "id_dsa",
    "id_ecdsa",
    "id_ed25519",
    "id_rsa",
    "licence",
    "license",
    "news",
    "notice",
    "readme",
    "todo",
    "version",
];

fn is_unparsed_code(path: &Path) -> bool {
    let named = |n: &std::ffi::OsStr| NOT_CODE_NAMES.iter().any(|x| n.eq_ignore_ascii_case(x));
    for_path(path).is_none()
        && !path_has_ext(path, NOT_CODE_EXTENSIONS)
        && !path.file_name().is_some_and(named)
}

/// For each of `names`, the lines holding it as a whole word in the files under `root` that haluz
/// does not parse (`.erb`, `.cshtml`, `.twig`).
pub fn unparsed_lines(root: &Path, names: &[&str]) -> Vec<BTreeSet<(PathBuf, usize)>> {
    let mut lines = vec![BTreeSet::new(); names.len()];
    let matchers: Vec<(usize, Matcher)> = (names.iter().enumerate())
        .filter_map(|(i, name)| Some((i, Matcher::new(&word_pattern(name)).ok()?)))
        .collect();
    // A `path` naming such a file does not open it.
    if crate::vfs::is_file(root) {
        return lines;
    }
    let paths = collect_files(root, false, &[], is_unparsed_code);
    let files: Vec<_> = (paths.iter())
        .map(|p| (p.as_path(), CachedFile::OnDisk))
        .collect();
    let found = scan_files(&files, &[], |searcher, path, buf| {
        let mut hits = Vec::new();
        for (i, matcher) in matchers.iter().filter(|_| !buf.contains(&0)) {
            let sink = Lossy(|n, row| {
                if word_hits(row, names[*i], false, false).next().is_some() {
                    hits.push((*i, n as usize));
                }
                Ok(true)
            });
            let _ = searcher.search_slice(matcher.at(path), buf, sink);
        }
        (!hits.is_empty()).then_some(hits)
    });
    for (path, hits) in found {
        for (i, line) in hits {
            lines[i].insert((path.clone(), line));
        }
    }
    lines
}

/// Those of `paths` that match `pattern`, production code first, `max_files` at most.
pub fn filter_paths_matching(
    paths: &[PathBuf],
    pattern: &str,
    max_files: usize,
) -> Result<Vec<PathBuf>, String> {
    if paths.is_empty() {
        return Ok(Vec::new());
    }
    let matcher = Matcher::new(pattern)?;
    let corpus = cache_current_corpus().unwrap_or_default();
    let state = |path: &PathBuf| {
        let at = corpus.files.binary_search_by(|(p, _)| p.cmp(path));
        at.map_or(CachedFile::OnDisk, |i| corpus.files[i].1)
    };
    let files: Vec<_> = paths.iter().map(|p| (p.as_path(), state(p))).collect();
    let found = scan_files(&files, &corpus.chunks, |s, path, buf| {
        has_match(s, &matcher, path, buf).then_some(())
    });
    let mut out: Vec<PathBuf> = found.into_iter().map(|(p, ())| p).collect();
    sort_paths_prod_first(&mut out);
    out.truncate(max_files);
    Ok(out)
}

fn has_match(searcher: &mut Searcher, matcher: &Matcher, path: &Path, buf: &[u8]) -> bool {
    let mut sink = FirstMatchSink { found: false };
    searcher
        .search_slice(matcher.at(path), buf, &mut sink)
        .is_ok()
        && sink.found
}

fn path_has_ext(path: &Path, extensions: &[&str]) -> bool {
    let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
        return false;
    };
    extensions
        .iter()
        .any(|allowed| allowed.eq_ignore_ascii_case(ext))
}

fn is_unminified_file(entry: &ignore::DirEntry) -> bool {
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
    true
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

    /// An impact run on a translation file read the whole tree from disk for each of its keys.
    #[test]
    fn scan_cache_keeps_hidden_files_from_the_second_search_on() -> Result<(), String> {
        let dir = std::env::temp_dir().join(format!("haluz-hidden-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let file = dir.join(".conf.json");
        std::fs::write(&file, r#"{"alpha": 1, "beta": 2, "gamma": 3}"#)
            .map_err(|e| e.to_string())?;
        with_scan_cache(&dir, &["json"], || -> Result<(), String> {
            let find = |key| find_candidate_files_in(&dir, key, &["json"], 10, true);
            assert_eq!(find("alpha")?.files, vec![file.clone()]);
            assert_eq!(find("beta")?.files, vec![file.clone()]);
            std::fs::remove_dir_all(&dir).map_err(|e| e.to_string())?;
            assert_eq!(find("gamma")?.files, vec![file.clone()]);
            assert!(find("delta")?.files.is_empty());
            Ok(())
        })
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
