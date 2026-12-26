use ignore::gitignore::Gitignore;
use std::collections::{BTreeSet, HashMap};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

#[cfg(target_os = "windows")]
mod win {
    use std::fs::{self, File};
    use std::io::{self, BufReader, BufWriter, Read, Write};
    use std::os::windows::ffi::{OsStrExt, OsStringExt};
    use std::path::{Path, PathBuf};
    use std::sync::{Arc, Mutex, OnceLock};

    use super::{MAX_WALK_EXTS, OpenFn, walk_files_pure_std};

    const OP_STAT: u8 = 1;
    const OP_WALK_FILES: u8 = 3;
    const WALK_HIDDEN: u8 = 1;
    /// The walk also opens each file found and replies with a handle after its path.
    const WALK_OPEN: u8 = 2;
    /// Replies with read-only file handles duplicated into the worker (op 2 and 4 retired).
    const OP_OPEN_BATCH: u8 = 5;

    const MAX_WIRE_PATH_UNITS: usize = 65_536;
    const MAX_WIRE_BATCH: usize = 100_000;

    struct PipeClient {
        rd: BufReader<File>,
        wr: BufWriter<File>,
    }

    static CLIENT: OnceLock<Mutex<PipeClient>> = OnceLock::new();

    pub(crate) fn init_pipe_client(rd: File, wr: File) {
        let _ = CLIENT.set(Mutex::new(PipeClient {
            rd: BufReader::new(rd),
            wr: BufWriter::new(wr),
        }));
    }

    pub(super) fn is_broker_active() -> bool {
        CLIENT.get().is_some()
    }

    pub(super) fn current_dir() -> PathBuf {
        if is_broker_active()
            && let Some(orig) = std::env::var_os("HALUZ_ORIG_CWD")
            && !orig.is_empty()
        {
            return PathBuf::from(orig);
        }
        std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
    }

    fn write_wide_path(w: &mut impl Write, path: &Path) -> io::Result<()> {
        let units: Vec<u16> = path.as_os_str().encode_wide().collect();
        let len = u32::try_from(units.len()).map_err(|_| io::ErrorKind::InvalidInput)?;
        w.write_all(&len.to_le_bytes())?;
        for u in units {
            w.write_all(&u.to_le_bytes())?;
        }
        Ok(())
    }

    fn read_wide_path(r: &mut impl Read) -> io::Result<PathBuf> {
        let mut len_buf = [0u8; 4];
        r.read_exact(&mut len_buf)?;
        let len = u32::from_le_bytes(len_buf) as usize;
        if len > MAX_WIRE_PATH_UNITS {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "wire path too long",
            ));
        }
        let mut raw = vec![0u8; len * 2];
        r.read_exact(&mut raw)?;
        let mut units = Vec::with_capacity(len);
        for &[lo, hi] in raw.as_chunks::<2>().0 {
            units.push(u16::from_le_bytes([lo, hi]));
        }
        Ok(PathBuf::from(std::ffi::OsString::from_wide(&units)))
    }

    fn write_utf8_str(w: &mut impl Write, s: &str) -> io::Result<()> {
        let bytes = s.as_bytes();
        let len = u32::try_from(bytes.len()).map_err(|_| io::ErrorKind::InvalidInput)?;
        w.write_all(&len.to_le_bytes())?;
        w.write_all(bytes)
    }

    fn read_utf8_str(r: &mut impl Read) -> io::Result<String> {
        let mut len_buf = [0u8; 4];
        r.read_exact(&mut len_buf)?;
        let len = u32::from_le_bytes(len_buf) as usize;
        if len > MAX_WIRE_PATH_UNITS {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "wire string too long",
            ));
        }
        let mut raw = vec![0u8; len];
        r.read_exact(&mut raw)?;
        String::from_utf8(raw).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
    }

    fn read_u8(r: &mut impl Read) -> io::Result<u8> {
        let mut b = [0u8; 1];
        r.read_exact(&mut b)?;
        Ok(b[0])
    }

    fn read_u32(r: &mut impl Read) -> io::Result<u32> {
        let mut b = [0u8; 4];
        r.read_exact(&mut b)?;
        Ok(u32::from_le_bytes(b))
    }

    fn read_u64(r: &mut impl Read) -> io::Result<u64> {
        let mut b = [0u8; 8];
        r.read_exact(&mut b)?;
        Ok(u64::from_le_bytes(b))
    }

    fn rpc_stat(path: &Path) -> Option<(u8, Option<PathBuf>)> {
        if super::is_unc_or_device_path(path) {
            return None;
        }
        let lock = CLIENT.get()?;
        let mut client = lock.lock().ok()?;
        let PipeClient { rd, wr } = &mut *client;
        wr.write_all(&[OP_STAT]).ok()?;
        write_wide_path(wr, path).ok()?;
        wr.flush().ok()?;
        let kind = read_u8(rd).ok()?;
        let canon = read_wide_path(rd).ok()?;
        let canon_opt = (!canon.as_os_str().is_empty()).then_some(canon);
        Some((kind, canon_opt))
    }

    pub(super) fn canonicalize(path: &Path) -> io::Result<PathBuf> {
        if super::is_unc_or_device_path(path) {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "network/UNC paths are not allowed",
            ));
        }
        if CLIENT.get().is_none() {
            return super::local_canonicalize(path);
        }
        match rpc_stat(path) {
            Some((_, Some(canon))) => Ok(canon),
            Some((0, None)) => Err(io::Error::new(
                io::ErrorKind::NotFound,
                format!("path not found: {}", path.display()),
            )),
            _ => Err(io::Error::other(format!(
                "failed to canonicalize `{}` via broker",
                path.display()
            ))),
        }
    }

    pub(super) fn exists(path: &Path) -> bool {
        if super::is_unc_or_device_path(path) {
            return false;
        }
        if CLIENT.get().is_none() {
            return super::local_exists(path);
        }
        matches!(rpc_stat(path), Some((1..=3, _)))
    }

    pub(super) fn is_file(path: &Path) -> bool {
        if super::is_unc_or_device_path(path) {
            return false;
        }
        if CLIENT.get().is_none() {
            return super::local_is_file(path);
        }
        matches!(rpc_stat(path), Some((1, _)))
    }

    pub(super) fn is_dir(path: &Path) -> bool {
        if super::is_unc_or_device_path(path) {
            return false;
        }
        if CLIENT.get().is_none() {
            return super::local_is_dir(path);
        }
        matches!(rpc_stat(path), Some((2, _)))
    }

    pub(super) fn read_file_capped(path: &Path, max_bytes: u64) -> Option<Vec<u8>> {
        if super::is_unc_or_device_path(path) {
            return None;
        }
        if CLIENT.get().is_none() {
            return super::local_read_file_capped(path, max_bytes);
        }
        read_files_batch(std::slice::from_ref(&path.to_path_buf()), max_bytes)
            .pop()
            .flatten()
    }

    pub(super) fn read_files_batch(paths: &[PathBuf], max_bytes: u64) -> Vec<Option<Vec<u8>>> {
        let Some(lock) = CLIENT.get() else {
            return paths
                .iter()
                .map(|p| super::local_read_file_capped(p, max_bytes))
                .collect();
        };
        if paths.is_empty() {
            return Vec::new();
        }
        let mut files: Vec<Option<Arc<File>>> =
            paths.iter().map(|p| super::cached_file(p)).collect();
        let missing: Vec<usize> = (0..paths.len()).filter(|&i| files[i].is_none()).collect();
        // Only handle values cross the pipe; the lock is released before any file is read.
        if !missing.is_empty()
            && let Ok(mut client) = lock.lock()
        {
            let PipeClient { rd, wr } = &mut *client;
            let sent = wr.write_all(&[OP_OPEN_BATCH]).is_ok()
                && wr.write_all(&max_bytes.to_le_bytes()).is_ok()
                && wr
                    .write_all(&(u32::try_from(missing.len()).unwrap_or(u32::MAX)).to_le_bytes())
                    .is_ok()
                && missing
                    .iter()
                    .all(|&i| write_wide_path(wr, &paths[i]).is_ok())
                && wr.flush().is_ok();
            if sent && let Ok(count) = read_u32(rd) {
                // Take every value the broker sent, even past `missing.len()`, so none leaks.
                for k in 0..count as usize {
                    let Ok(raw) = read_u64(rd) else { break };
                    if raw == 0 {
                        continue;
                    }
                    let file = Arc::new(crate::sandbox::file_from_broker(raw as usize));
                    if let Some(&i) = missing.get(k) {
                        super::cache_file(&paths[i], &file);
                        files[i] = Some(file);
                    }
                }
            }
        }
        files
            .into_iter()
            .map(|f| read_whole(f.as_deref()?, max_bytes))
            .collect()
    }

    /// Reads from offset 0, so a handle kept for the query can be read again (and by any thread).
    fn read_whole(file: &File, max_bytes: u64) -> Option<Vec<u8>> {
        use std::os::windows::fs::FileExt;
        let len = file.metadata().ok()?.len();
        if len > max_bytes {
            return None;
        }
        // One spare byte notices a file that grew since; it then grows the buffer.
        let mut buf = vec![0u8; len as usize + 1];
        let mut off = 0;
        loop {
            let n = file.seek_read(&mut buf[off..], off as u64).ok()?;
            if n == 0 {
                break;
            }
            off += n;
            if off as u64 > max_bytes {
                return None;
            }
            if off == buf.len() {
                buf.resize(off * 2, 0);
            }
        }
        buf.truncate(off);
        Some(buf)
    }

    /// With `open`, the broker also opens every file it finds and the handles go into the
    /// query cache, so a scan of the walked files needs no further round trips.
    pub(super) fn walk_files(
        root: &Path,
        include_hidden: bool,
        extensions: &[&str],
        open: bool,
    ) -> Vec<PathBuf> {
        if super::is_unc_or_device_path(root) {
            return Vec::new();
        }
        let Some(lock) = CLIENT.get() else {
            return super::local_walk_files(root, include_hidden, extensions);
        };
        let Ok(mut client) = lock.lock() else {
            return Vec::new();
        };
        let PipeClient { rd, wr } = &mut *client;
        let flags = if include_hidden { WALK_HIDDEN } else { 0 } | if open { WALK_OPEN } else { 0 };
        if wr.write_all(&[OP_WALK_FILES, flags]).is_err()
            || (open
                && wr
                    .write_all(&crate::search::MAX_FILE_BYTES.to_le_bytes())
                    .is_err())
            || wr
                .write_all(&(u32::try_from(extensions.len()).unwrap_or(0)).to_le_bytes())
                .is_err()
        {
            return Vec::new();
        }
        for ext in extensions {
            if write_utf8_str(wr, ext).is_err() {
                return Vec::new();
            }
        }
        if write_wide_path(wr, root).is_err() || wr.flush().is_err() {
            return Vec::new();
        }
        let Ok(count) = read_u32(rd) else {
            return Vec::new();
        };
        let n = (count as usize).min(MAX_WIRE_BATCH);
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let Ok(p) = read_wide_path(rd) else { break };
            if open {
                let Ok(raw) = read_u64(rd) else { break };
                if raw != 0 {
                    super::cache_file(
                        &p,
                        &Arc::new(crate::sandbox::file_from_broker(raw as usize)),
                    );
                }
            }
            out.push(p);
        }
        out
    }

    enum BrokerCeiling {
        Unlocked,
        Locked(PathBuf),
        DenyAll,
    }

    fn resolve_within_ceiling(path: &Path, ceiling: &BrokerCeiling) -> Option<PathBuf> {
        if super::is_unc_or_device_path(path) || super::has_unc_reparse_target(path) {
            return None;
        }
        resolve_prechecked(path, ceiling)
    }

    /// Caller has already rejected UNC/device paths and UNC reparse targets for `path`.
    fn resolve_prechecked(path: &Path, ceiling: &BrokerCeiling) -> Option<PathBuf> {
        let canon = fs::canonicalize(path).ok()?;
        if super::is_unc_or_device_path(&canon) {
            return None;
        }
        match ceiling {
            BrokerCeiling::Unlocked => Some(canon),
            BrokerCeiling::Locked(ceil) => canon.starts_with(ceil).then_some(canon),
            BrokerCeiling::DenyAll => None,
        }
    }

    /// Largest file the worker may ask the broker to open. Only a handle crosses the pipe, and each
    /// caller still reads with its own cap (sources 2 MB, an `impact --diff` file 64 MB).
    const MAX_BROKER_OPEN_BYTES: u64 = 64 * 1024 * 1024;

    /// Opens `path` (ancestors already checked) read-only and duplicates the handle into the
    /// worker; 0 = refused. The leaf is opened without following links, so a plain file costs a
    /// single open; a link is followed only after `has_unc_reparse_target` clears it. With
    /// `check_final`, the ceiling and UNC are checked on the opened file's final path; a walk
    /// under an already resolved, unlocked root follows no links and skips that lookup.
    fn broker_open_prechecked(
        path: &Path,
        max_bytes: u64,
        ceiling: &BrokerCeiling,
        worker: usize,
        check_final: bool,
    ) -> u64 {
        use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
        const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
        const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
        let open = || {
            let mut file = fs::OpenOptions::new()
                .read(true)
                .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
                .open(path)
                .ok()?;
            let mut meta = file.metadata().ok()?;
            if meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
                if super::has_unc_reparse_target(path) {
                    return None;
                }
                file = File::open(path).ok()?;
                meta = file.metadata().ok()?;
            }
            if !meta.is_file() || meta.len() > max_bytes {
                return None;
            }
            if check_final {
                let canon = crate::sandbox::final_path(&file)?;
                let inside = match ceiling {
                    BrokerCeiling::Unlocked => true,
                    BrokerCeiling::Locked(ceil) => canon.starts_with(ceil),
                    BrokerCeiling::DenyAll => false,
                };
                if !inside || super::is_unc_or_device_path(&canon) {
                    return None;
                }
            }
            crate::sandbox::duplicate_file_into(&file, worker)
        };
        open().map_or(0, |h| h as u64)
    }

    /// Runs `open` over `paths` in parallel; each thread gets its own ancestor cache.
    fn open_parallel(
        paths: &[PathBuf],
        open: impl Fn(&Path, &mut std::collections::HashSet<PathBuf>) -> u64 + Sync,
    ) -> Vec<u64> {
        let threads = super::OPEN_THREADS.min(paths.len()).max(1);
        let chunk_size = paths.len().div_ceil(threads).max(1);
        let mut out = vec![0u64; paths.len()];
        let open = &open;
        std::thread::scope(|scope| {
            for (chunk, out_chunk) in paths.chunks(chunk_size).zip(out.chunks_mut(chunk_size)) {
                scope.spawn(move || {
                    let mut safe = std::collections::HashSet::new();
                    for (p, slot) in chunk.iter().zip(out_chunk.iter_mut()) {
                        *slot = open(p, &mut safe);
                    }
                });
            }
        });
        out
    }

    pub(crate) fn serve_broker_pipe(
        rd: File,
        wr: File,
        locked_root: Option<PathBuf>,
        worker: usize,
    ) {
        let ceiling = match locked_root {
            None => BrokerCeiling::Unlocked,
            Some(r) => match super::local_canonicalize(&r) {
                Ok(c) => BrokerCeiling::Locked(c),
                Err(_) => BrokerCeiling::DenyAll,
            },
        };
        let mut rd = BufReader::new(rd);
        let mut wr = BufWriter::new(wr);

        while let Ok(op) = read_u8(&mut rd) {
            match op {
                OP_STAT => {
                    let Ok(path) = read_wide_path(&mut rd) else {
                        break;
                    };
                    let (kind, canon) = match resolve_within_ceiling(&path, &ceiling) {
                        Some(canon) => {
                            let kind = match fs::metadata(&canon) {
                                Ok(m) if m.is_file() => 1u8,
                                Ok(m) if m.is_dir() => 2u8,
                                Ok(_) => 3u8,
                                Err(_) => 0u8,
                            };
                            (kind, canon)
                        }
                        None => (0u8, PathBuf::new()),
                    };
                    if wr.write_all(&[kind]).is_err()
                        || write_wide_path(&mut wr, &canon).is_err()
                        || wr.flush().is_err()
                    {
                        break;
                    }
                }
                OP_WALK_FILES => {
                    let Ok(flags) = read_u8(&mut rd) else {
                        break;
                    };
                    let open_max = if flags & WALK_OPEN != 0 {
                        let Ok(m) = read_u64(&mut rd) else { break };
                        Some(m.min(crate::search::MAX_FILE_BYTES))
                    } else {
                        None
                    };
                    let Ok(ext_count) = read_u32(&mut rd) else {
                        break;
                    };
                    let ext_n = (ext_count as usize).min(MAX_WALK_EXTS);
                    let mut exts = Vec::with_capacity(ext_n);
                    let mut bad = false;
                    for _ in 0..ext_n {
                        if let Ok(s) = read_utf8_str(&mut rd) {
                            exts.push(s);
                        } else {
                            bad = true;
                            break;
                        }
                    }
                    if bad {
                        break;
                    }
                    let Ok(root) = read_wide_path(&mut rd) else {
                        break;
                    };
                    // The walk follows no links under the resolved root (so each file comes
                    // once), and only a locked ceiling needs the final-path check.
                    let check_final = !matches!(ceiling, BrokerCeiling::Unlocked);
                    let ceiling_ref = &ceiling;
                    let opener = open_max.map(|max| {
                        move |p: &Path| {
                            broker_open_prechecked(p, max, ceiling_ref, worker, check_final)
                        }
                    });
                    let mut files = match resolve_within_ceiling(&root, &ceiling) {
                        Some(canon_root) => {
                            let ext_refs: Vec<&str> = exts.iter().map(String::as_str).collect();
                            walk_files_pure_std(
                                &canon_root,
                                flags & WALK_HIDDEN != 0,
                                &ext_refs,
                                opener.as_ref().map(|o| o as &OpenFn<'_>),
                            )
                        }
                        None => Vec::new(),
                    };
                    // Past the batch limit nothing is sent: close what the walk opened there.
                    for (_, h) in files.drain(files.len().min(MAX_WIRE_BATCH)..) {
                        if h != 0 {
                            crate::sandbox::close_in_worker(worker, h as usize);
                        }
                    }
                    let count = u32::try_from(files.len()).unwrap_or(u32::MAX);
                    if wr.write_all(&count.to_le_bytes()).is_err() {
                        break;
                    }
                    let mut err = false;
                    for (p, h) in &files {
                        if write_wide_path(&mut wr, p).is_err()
                            || (opener.is_some() && wr.write_all(&h.to_le_bytes()).is_err())
                        {
                            err = true;
                            break;
                        }
                    }
                    if err || wr.flush().is_err() {
                        break;
                    }
                }
                OP_OPEN_BATCH => {
                    let Ok(max_bytes) = read_u64(&mut rd) else {
                        break;
                    };
                    let Ok(count) = read_u32(&mut rd) else {
                        break;
                    };
                    let n = (count as usize).min(MAX_WIRE_BATCH);
                    let mut paths = Vec::with_capacity(n);
                    let mut bad = false;
                    for _ in 0..n {
                        if let Ok(p) = read_wide_path(&mut rd) {
                            paths.push(p);
                        } else {
                            bad = true;
                            break;
                        }
                    }
                    if bad {
                        break;
                    }
                    let limit = max_bytes.min(MAX_BROKER_OPEN_BYTES);
                    let ceiling_ref = &ceiling;
                    // Files in one chunk share most ancestors: each dir is checked once.
                    let handles_out = open_parallel(&paths, |p, safe| {
                        let parent_ok = p
                            .parent()
                            .is_none_or(|d| !super::has_unc_reparse_target_cached(d, safe));
                        if parent_ok && !super::is_unc_or_device_path(p) {
                            broker_open_prechecked(p, limit, ceiling_ref, worker, true)
                        } else {
                            0
                        }
                    });
                    let resp_count = u32::try_from(handles_out.len()).unwrap_or(u32::MAX);
                    if wr.write_all(&resp_count.to_le_bytes()).is_err()
                        || handles_out
                            .iter()
                            .any(|h| wr.write_all(&h.to_le_bytes()).is_err())
                        || wr.flush().is_err()
                    {
                        break;
                    }
                }
                _ => break,
            }
        }
    }
}

#[cfg(target_os = "windows")]
pub(crate) use win::{init_pipe_client, serve_broker_pipe};

#[cfg(target_os = "windows")]
const MAX_WALK_EXTS: usize = 256;

/// POSIX has no UNC: `//usr/src` is an ordinary local path.
#[cfg(not(target_os = "windows"))]
pub fn is_unc_or_device_path(_path: &Path) -> bool {
    false
}

/// Returns `true` if `path` uses a Windows UNC, network share, or non-disk device namespace.
#[cfg(target_os = "windows")]
pub fn is_unc_or_device_path(path: &Path) -> bool {
    use std::path::{Component, Prefix};
    if let Some(Component::Prefix(prefix)) = path.components().next()
        && !matches!(prefix.kind(), Prefix::Disk(_) | Prefix::VerbatimDisk(_))
    {
        return true;
    }
    let s = path.to_string_lossy();
    let b = s.as_bytes();
    let slash = |c: u8| c == b'\\' || c == b'/';
    if b.len() >= 2 && slash(b[0]) && slash(b[1]) {
        // Allow ONLY local drive verbatim paths `\\?\C:\...`.
        let is_verbatim_disk = b.len() >= 7
            && b[2] == b'?'
            && slash(b[3])
            && b[4].is_ascii_alphabetic()
            && b[5] == b':'
            && slash(b[6]);
        return !is_verbatim_disk;
    }
    if b.len() >= 4 && slash(b[0]) && b[1] == b'?' && b[2] == b'?' && slash(b[3]) {
        let is_nt_disk = b.len() >= 7 && b[4].is_ascii_alphabetic() && b[5] == b':' && slash(b[6]);
        return !is_nt_disk;
    }
    false
}

#[cfg(target_os = "windows")]
fn has_unc_reparse_target(path: &Path) -> bool {
    has_unc_reparse_target_cached(path, &mut std::collections::HashSet::new())
}

/// `safe` holds ancestors already checked in this request: each `read_link` is a file open, and
/// files in one batch share most of their ancestors.
#[cfg(target_os = "windows")]
fn has_unc_reparse_target_cached(
    path: &Path,
    safe: &mut std::collections::HashSet<PathBuf>,
) -> bool {
    let mut checked = Vec::new();
    for anc in path.ancestors() {
        if anc.as_os_str().is_empty() {
            continue;
        }
        if safe.contains(anc) {
            break;
        }
        if let Ok(target) = std::fs::read_link(anc)
            && is_unc_or_device_path(&target)
        {
            return true;
        }
        checked.push(anc.to_path_buf());
    }
    safe.extend(checked);
    false
}

#[cfg(not(target_os = "windows"))]
fn has_unc_reparse_target(_path: &Path) -> bool {
    false
}

fn local_canonicalize(path: &Path) -> io::Result<PathBuf> {
    if is_unc_or_device_path(path) || has_unc_reparse_target(path) {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "network/UNC paths are not allowed",
        ));
    }
    let canon = std::fs::canonicalize(path)?;
    if is_unc_or_device_path(&canon) {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "network/UNC paths are not allowed",
        ));
    }
    Ok(canon)
}

fn local_exists(path: &Path) -> bool {
    !is_unc_or_device_path(path) && !has_unc_reparse_target(path) && path.exists()
}

fn local_is_file(path: &Path) -> bool {
    !is_unc_or_device_path(path) && !has_unc_reparse_target(path) && path.is_file()
}

fn local_is_dir(path: &Path) -> bool {
    !is_unc_or_device_path(path) && !has_unc_reparse_target(path) && path.is_dir()
}

fn local_read_file_capped(path: &Path, max_bytes: u64) -> Option<Vec<u8>> {
    if is_unc_or_device_path(path) || has_unc_reparse_target(path) {
        return None;
    }
    read_file_capped_resolved(path, max_bytes)
}

/// `path` must already be checked or canonical (no reparse points left to follow).
/// One open: metadata comes from the handle.
fn read_file_capped_resolved(path: &Path, max_bytes: u64) -> Option<Vec<u8>> {
    use std::io::Read as _;
    let file = std::fs::File::open(path).ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() || meta.len() > max_bytes {
        return None;
    }
    let mut buf = Vec::with_capacity(meta.len() as usize);
    file.take(max_bytes + 1).read_to_end(&mut buf).ok()?;
    if buf.len() as u64 > max_bytes {
        return None;
    }
    Some(buf)
}

#[cfg(not(target_os = "windows"))]
pub fn is_broker_active() -> bool {
    false
}

#[cfg(target_os = "windows")]
pub fn is_broker_active() -> bool {
    win::is_broker_active()
}

#[cfg(not(target_os = "windows"))]
pub fn current_dir() -> PathBuf {
    std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

#[cfg(target_os = "windows")]
pub fn current_dir() -> PathBuf {
    win::current_dir()
}

#[cfg(not(target_os = "windows"))]
pub fn canonicalize(path: &Path) -> io::Result<PathBuf> {
    local_canonicalize(path)
}

#[cfg(target_os = "windows")]
pub fn canonicalize(path: &Path) -> io::Result<PathBuf> {
    win::canonicalize(path)
}

#[cfg(not(target_os = "windows"))]
pub fn exists(path: &Path) -> bool {
    local_exists(path)
}

#[cfg(target_os = "windows")]
pub fn exists(path: &Path) -> bool {
    win::exists(path)
}

#[cfg(not(target_os = "windows"))]
pub fn is_file(path: &Path) -> bool {
    local_is_file(path)
}

#[cfg(target_os = "windows")]
pub fn is_file(path: &Path) -> bool {
    win::is_file(path)
}

#[cfg(not(target_os = "windows"))]
pub fn is_dir(path: &Path) -> bool {
    local_is_dir(path)
}

#[cfg(target_os = "windows")]
pub fn is_dir(path: &Path) -> bool {
    win::is_dir(path)
}

/// Every read of a file by its path; `None` also for one `--exclude` hides from the running query,
/// however the query came to it. (Scans open only what a walk listed, already without those.)
pub fn read_file_capped(path: &Path, max_bytes: u64) -> Option<Vec<u8>> {
    if hidden_by_exclude(path) {
        return None;
    }
    #[cfg(not(target_os = "windows"))]
    return local_read_file_capped(path, max_bytes);
    #[cfg(target_os = "windows")]
    return win::read_file_capped(path, max_bytes);
}

#[cfg(not(target_os = "windows"))]
pub fn read_files_batch(paths: &[PathBuf], max_bytes: u64) -> Vec<Option<Vec<u8>>> {
    paths
        .iter()
        .map(|p| read_file_capped(p, max_bytes))
        .collect()
}

#[cfg(target_os = "windows")]
pub fn read_files_batch(paths: &[PathBuf], max_bytes: u64) -> Vec<Option<Vec<u8>>> {
    let mut read = win::read_files_batch(paths, max_bytes);
    for (path, bytes) in paths.iter().zip(&mut read) {
        *bytes = bytes.take().filter(|_| !hidden_by_exclude(path));
    }
    read
}

/// `--exclude` globs, set once at startup; gitignore syntax relative to each base of
/// `exclude_prefixes`.
static EXCLUDES: std::sync::OnceLock<ignore::gitignore::Gitignore> = std::sync::OnceLock::new();
/// The locked root (`haluz mcp <ROOT>`), when there is one: the base of every `--exclude`.
static EXCLUDE_BASE: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();

pub fn set_excludes(globs: &[String]) -> Result<(), String> {
    if globs.is_empty() {
        return Ok(());
    }
    let mut builder = ignore::gitignore::GitignoreBuilder::new("");
    for g in globs {
        let glob = exclude_glob(g, cfg!(target_os = "windows"));
        if glob.is_empty() {
            return Err(format!(
                "--exclude `{g}` matches nothing: give a glob such as `gen/`"
            ));
        }
        if is_absolute_exclude(&glob, cfg!(target_os = "windows")) {
            return Err(format!(
                "--exclude `{g}` is an absolute path: give it relative to the repository root (or the locked root)"
            ));
        }
        builder
            .add_line(None, &glob)
            .map_err(|e| format!("invalid --exclude `{g}`: {e}"))?;
    }
    let excludes = builder
        .build()
        .map_err(|e| format!("invalid --exclude: {e}"))?;
    let _ = EXCLUDES.set(excludes);
    Ok(())
}

/// An `--exclude` glob as gitignore syntax needs it: on Windows `\` separates the path (gitignore
/// reads it as an escape), and a leading `./` only restates the base.
fn exclude_glob(raw: &str, windows: bool) -> String {
    let glob = raw.trim();
    let glob = if windows {
        glob.replace('\\', "/")
    } else {
        glob.to_string()
    };
    let mut rest = glob.as_str();
    while let Some(r) = rest.strip_prefix("./") {
        rest = r;
    }
    rest.to_string()
}

/// Whether `glob` is an absolute path, which cannot match as globs are relative to the base.
/// `/bin` stays an anchored pattern although `/bin` exists; deeper ones need no leading `/` to
/// anchor. A Windows drive (`C:/x`, `C:x`) never starts a pattern.
fn is_absolute_exclude(glob: &str, windows: bool) -> bool {
    if windows && matches!(glob.as_bytes(), [d, b':', ..] if d.is_ascii_alphabetic()) {
        return true;
    }
    let path = Path::new(glob);
    path.is_absolute() && path.parent().and_then(Path::parent).is_some() && path.exists()
}

pub fn has_excludes() -> bool {
    EXCLUDES.get().is_some()
}

pub fn set_exclude_base(root: &Path) {
    let _ = EXCLUDE_BASE.set(root.to_path_buf());
}

/// Whether `dir` is the root of a git repository; a worktree or submodule has a `.git` file.
pub fn is_git_root(dir: &Path) -> bool {
    exists(&dir.join(".git"))
}

/// Whether `dir` looks like a Mercurial or Subversion checkout. A git commit can add such entries:
/// they must not decide where git's repository starts.
pub fn is_hg_or_svn_root(dir: &Path) -> bool {
    is_dir(&dir.join(".hg")) || is_dir(&dir.join(".svn"))
}

/// Where the walk root `abs_root` (canonical) sits below each `--exclude` base: the locked root,
/// else every repository holding `abs_root` (a marker added below the root a glob was written for
/// must not switch it off, so all of them count), else `abs_root` itself (an empty prefix). None
/// without `--exclude`.
fn exclude_prefixes(abs_root: &Path) -> Vec<PathBuf> {
    if EXCLUDES.get().is_none() {
        return Vec::new();
    }
    let bases = if let Some(b) = EXCLUDE_BASE.get() {
        vec![b.as_path()]
    } else {
        (abs_root.ancestors())
            .filter(|d| is_git_root(d) || is_hg_or_svn_root(d))
            .collect()
    };
    let mut prefixes: Vec<_> = (bases.iter())
        .filter_map(|b| abs_root.strip_prefix(b).ok().map(Path::to_path_buf))
        .collect();
    if prefixes.is_empty() {
        prefixes.push(PathBuf::new());
    }
    prefixes
}

/// The `--exclude` base of a walk root that sits at `prefix` below it.
fn exclude_base<'a>(abs_root: &'a Path, prefix: &Path) -> &'a Path {
    (abs_root.ancestors().nth(prefix.components().count())).unwrap_or(abs_root)
}

/// Whether an `--exclude` glob matches `rel`, a path below the exclude base, by itself.
fn is_excluded(rel: &Path, is_dir: bool) -> bool {
    EXCLUDES
        .get()
        .is_some_and(|ex| !rel.as_os_str().is_empty() && ex.matched(rel, is_dir).is_ignore())
}

/// The topmost part of `rel`, a path below the exclude base, that `--exclude` matches: where a
/// walk from the base stops.
fn topmost_excluded(rel: &Path, is_dir: bool) -> Option<&Path> {
    (rel.ancestors().enumerate())
        .filter(|(i, a)| is_excluded(a, is_dir || *i > 0))
        .last()
        .map(|(_, a)| a)
}

/// The topmost directory, `abs_root` or above it, that `--exclude` matches, and its name there.
fn excluded_root(abs_root: &Path, prefixes: &[PathBuf]) -> Option<(PathBuf, PathBuf)> {
    (prefixes.iter())
        .filter_map(|prefix| {
            let top = topmost_excluded(prefix, true)?;
            Some((exclude_base(abs_root, prefix).join(top), top.to_path_buf()))
        })
        .min()
}

/// The directory the running query searches: `--exclude` applies from it to a file read without a
/// walk (an import's target) as it does to walked ones.
pub fn set_query_root(root: &Path) {
    if EXCLUDES.get().is_some()
        && let Ok(mut s) = QUERY_SKIPS.lock()
        && s.root.as_ref().is_none_or(|(r, _)| r != root)
    {
        let prefixes = exclude_prefixes(root);
        if let Some((top, name)) = excluded_root(root, &prefixes)
            && is_dir(root)
        {
            s.excluded.insert(top);
            s.hidden_root = Some(name);
        }
        s.root = Some((root.to_path_buf(), prefixes));
    }
}

/// The request itself names `file` (canonical, searched from `root`) as `asked`: it is read
/// although `--exclude` matches it.
pub fn name_file(asked: &Path, file: &Path, root: &Path) -> Result<(), String> {
    if check_named(asked, file, root)?
        && let Ok(mut s) = QUERY_SKIPS.lock()
    {
        s.named.insert(file.to_path_buf());
    }
    Ok(())
}

/// Whether `--exclude` matches `file`, which a request names as `asked`. An error when a link
/// leads there: whoever may add a link to the tree must not open a hidden file with it.
pub fn check_named(asked: &Path, file: &Path, root: &Path) -> Result<bool, String> {
    if EXCLUDES.get().is_none() {
        return Ok(false);
    }
    let mut excluded = false;
    // Without a repository the searched directory is the base: for a link, the one it is in.
    let dir = current_dir().join(asked);
    let dir = dir.parent().and_then(|d| canonicalize(d).ok());
    for root in [Some(root), dir.as_deref()].into_iter().flatten() {
        for prefix in exclude_prefixes(root) {
            let base = exclude_base(root, &prefix);
            let hidden = |rel| topmost_excluded(rel, false).is_some();
            if !file.strip_prefix(base).is_ok_and(hidden) {
                continue;
            }
            if !reached_without_link(asked, base) {
                let asked = asked.strip_prefix(root).unwrap_or(asked);
                return Err(format!(
                    "`{}` links to a file `--exclude` hides",
                    asked.display()
                ));
            }
            excluded = true;
        }
    }
    Ok(excluded)
}

/// Whether `asked` leads into `base` (canonical) and no part of it below `base` is a link; how
/// the user reaches `base` itself (`/tmp` on macOS) does not matter.
fn reached_without_link(asked: &Path, base: &Path) -> bool {
    let asked = current_dir().join(asked);
    for p in asked.ancestors() {
        let dir = p.parent().and_then(|d| canonicalize(d).ok());
        if !dir.is_some_and(|d| d.starts_with(base)) {
            return canonicalize(p).is_ok_and(|p| p == base);
        }
        if is_link(p) {
            return false;
        }
    }
    false
}

#[cfg(not(target_os = "windows"))]
fn is_link(path: &Path) -> bool {
    std::fs::symlink_metadata(path).map_or(true, |m| m.is_symlink())
}

/// The broker tells no link from a file, but resolves both: a link has another directory or name.
#[cfg(target_os = "windows")]
fn is_link(path: &Path) -> bool {
    let (Some(dir), Some(name)) = (path.parent(), path.file_name()) else {
        return false;
    };
    let (Ok(real), Ok(dir)) = (canonicalize(path), canonicalize(dir)) else {
        return true;
    };
    let lower = |n: &std::ffi::OsStr| n.to_string_lossy().to_lowercase();
    real.parent() != Some(dir.as_path()) || real.file_name().map(lower) != Some(lower(name))
}

/// Whether `--exclude` hides `path` from the running query. Outside a query nothing is hidden: a
/// diff file is read before one starts.
fn hidden_by_exclude(path: &Path) -> bool {
    if EXCLUDES.get().is_none() {
        return false;
    }
    // A link or `a/../b` reaches a file by another name: neither name may be excluded.
    let real = canonicalize(path);
    let Ok(mut s) = QUERY_SKIPS.lock() else {
        return true;
    };
    let Some((root, prefixes)) = &s.root else {
        return false;
    };
    // A guess at a file that does not exist: nothing to read, and no path the note should count.
    let Ok(real) = real else {
        return true;
    };
    if s.named.contains(path) || s.named.contains(&real) {
        return false;
    }
    let top = [path, &real].into_iter().find_map(|p| {
        let tops = prefixes.iter().filter_map(|prefix| {
            // Outside the base too: the globs apply below the directory the two share.
            let mut shared = exclude_base(root, prefix).ancestors();
            let at = shared.find(|a| p.starts_with(a))?;
            topmost_excluded(p.strip_prefix(at).ok()?, false).map(|t| at.join(t))
        });
        tops.min()
    });
    let hidden = top.is_some();
    s.excluded.extend(top);
    hidden
}

/// Every local walk: `.gitignore` applies even without a `.git` directory (SVN checkouts,
/// exported trees, Docker copies), and `.git` and `--exclude` matches are never entered.
pub fn walk_builder(root: &Path, include_hidden: bool) -> ignore::WalkBuilder {
    let mut builder = ignore::WalkBuilder::new(root);
    let base = root.to_path_buf();
    // The `ignore` crate's defaults already do what git does inside repositories, nested ones
    // and worktrees included (`.gitignore` up to the repository root, `info/exclude`, global
    // excludes), and `.ignore` files at every level. `PlainIgnores` adds `.gitignore` outside
    // any repository; the crate's `require_git(false)` would also read parent `.gitignore` files
    // up to `/` (a `*` in a dotfiles `~/.gitignore` hides the project), carry global excludes
    // out of repositories and let an outer `.gitignore` into a nested one.
    // An unreadable parent (sandbox) just counts as no repository.
    let abs = std::fs::canonicalize(root).unwrap_or_else(|_| base.clone());
    let plain = (!abs.ancestors().any(|a| a.join(".git").exists())).then(|| PlainIgnores {
        top: EXCLUDE_BASE
            .get()
            .filter(|b| abs.starts_with(b))
            .unwrap_or(&abs)
            .to_path_buf(),
        dirs: Mutex::default(),
    });
    let prefixes = exclude_prefixes(&abs);
    // A root inside an excluded directory: nothing below it is walked.
    let hidden_root = excluded_root(&abs, &prefixes).map(|(top, _)| top);
    builder.hidden(!include_hidden).filter_entry(move |e| {
        if e.file_name() == ".git" {
            return false;
        }
        let Ok(rel) = e.path().strip_prefix(&base) else {
            return true;
        };
        let is_dir = e.file_type().is_some_and(|t| t.is_dir());
        let below = !rel.as_os_str().is_empty();
        let hidden = |prefix: &PathBuf| is_excluded(&prefix.join(rel), is_dir);
        if below && (hidden_root.is_some() || prefixes.iter().any(hidden)) {
            note_excluded(hidden_root.as_deref().unwrap_or(e.path()));
            return false;
        }
        !plain
            .as_ref()
            .is_some_and(|p| below && p.ignored(&abs.join(rel), is_dir))
    });
    builder
}

/// `.gitignore` and `.ignore` rules of one directory outside any repository, then its parent's.
struct PlainDir {
    parent: Option<Arc<PlainDir>>,
    gitignore: Gitignore,
    ignore: Gitignore,
}

/// `.gitignore` files outside any repository, read from `top` (the locked root, else the walk
/// root) down: above it they may belong to the user's home rather than to the project.
struct PlainIgnores {
    top: PathBuf,
    /// Per absolute directory; `None` inside a repository, where the `ignore` crate decides.
    dirs: Mutex<HashMap<PathBuf, Option<Arc<PlainDir>>>>,
}

impl PlainIgnores {
    fn dir(&self, dir: &Path) -> Option<Arc<PlainDir>> {
        if let Some(known) = self.dirs.lock().ok().and_then(|d| d.get(dir).cloned()) {
            return known;
        }
        let read = |name: &str| Gitignore::new(dir.join(name)).0;
        let node = match dir.parent().map(|p| self.dir(p)) {
            Some(None) => None,
            parent => (!dir.join(".git").exists()).then(|| {
                Arc::new(PlainDir {
                    parent: parent.flatten(),
                    gitignore: if dir.starts_with(&self.top) {
                        read(".gitignore")
                    } else {
                        Gitignore::empty()
                    },
                    ignore: read(".ignore"),
                })
            }),
        };
        if let Ok(mut d) = self.dirs.lock() {
            d.insert(dir.to_path_buf(), node.clone());
        }
        node
    }

    /// Whether `.gitignore` drops `path`, nearest file first; a nested repository's directory
    /// entry is its parent's to drop, what lies below it the repository's. `.ignore` outranks
    /// `.gitignore` as in the crate, which has already dropped `.ignore` matches, so only its
    /// whitelists (`!keep`) are left to honour here.
    fn ignored(&self, path: &Path, is_dir: bool) -> bool {
        let Some(dir) = path.parent().and_then(|p| self.dir(p)) else {
            return false;
        };
        let nearest = |pick: fn(&PlainDir) -> &Gitignore| {
            let mut node = Some(&*dir);
            while let Some(n) = node {
                let m = pick(n).matched(path, is_dir);
                if !m.is_none() {
                    return Some(m.is_ignore());
                }
                node = n.parent.as_deref();
            }
            None
        };
        nearest(|n| &n.ignore).is_none() && nearest(|n| &n.gitignore) == Some(true)
    }
}

fn local_walk_files(root: &Path, include_hidden: bool, extensions: &[&str]) -> Vec<PathBuf> {
    if is_unc_or_device_path(root) || has_unc_reparse_target(root) {
        return Vec::new();
    }
    let mut out = Vec::new();
    let walker = walk_builder(root, include_hidden).build();
    for entry in walker.flatten() {
        if !entry.file_type().is_some_and(|t| t.is_file()) {
            continue;
        }
        let p = entry.path();
        if is_supported_walk_file(p, extensions) {
            out.push(p.to_path_buf());
        }
    }
    out
}

#[cfg(not(target_os = "windows"))]
pub fn walk_files(root: &Path, include_hidden: bool, extensions: &[&str]) -> Vec<PathBuf> {
    local_walk_files(root, include_hidden, extensions)
}

/// `walk_files` for callers that read every file found: on Windows the broker opens them
/// during the walk.
#[cfg(not(target_os = "windows"))]
pub fn walk_files_to_read(root: &Path, include_hidden: bool, extensions: &[&str]) -> Vec<PathBuf> {
    local_walk_files(root, include_hidden, extensions)
}

/// What queries reuse over the broker: each walk is a full directory traversal and each
/// file open a broker round trip (and an antivirus scan), and a query walks the same tree and
/// reads the same files more than once. Queries that overlap (a client's burst) share it; it is
/// dropped when the last one ends, because an open handle makes a save by rename over the file
/// (`MoveFileEx`, as git and many editors do) fail with access denied.
#[cfg(target_os = "windows")]
#[derive(Default)]
struct QueryCache {
    active: usize,
    walks: std::collections::HashMap<(PathBuf, bool, Vec<String>), Vec<PathBuf>>,
    files: std::collections::HashMap<PathBuf, std::sync::Arc<std::fs::File>>,
}

#[cfg(target_os = "windows")]
static QUERY_CACHE: std::sync::Mutex<Option<QueryCache>> = std::sync::Mutex::new(None);

/// What the running queries left out without a word otherwise: paths `--exclude` dropped from
/// their walks (a pruned directory once; an agent cannot see globs its client's config passes)
/// and files nested too deep to extract. Kept as long as `QUERY_CACHE`, so a cached walk counts.
struct QuerySkips {
    active: usize,
    /// The directory searched and where it sits below each `--exclude` base.
    root: Option<(PathBuf, Vec<PathBuf>)>,
    /// Files the request names, read although excluded.
    named: BTreeSet<PathBuf>,
    /// The excluded directory a searched one is or lies in, below the `--exclude` base.
    hidden_root: Option<PathBuf>,
    excluded: BTreeSet<PathBuf>,
    too_deep: BTreeSet<PathBuf>,
    /// Source files a scan could not read: over the size cap, binary or UTF-16, no access.
    unread: BTreeSet<PathBuf>,
    /// Unread files the request names: the answer may tell why on its own.
    unread_named: BTreeSet<PathBuf>,
}

static QUERY_SKIPS: Mutex<QuerySkips> = Mutex::new(QuerySkips {
    active: 0,
    root: None,
    named: BTreeSet::new(),
    hidden_root: None,
    excluded: BTreeSet::new(),
    too_deep: BTreeSet::new(),
    unread: BTreeSet::new(),
    unread_named: BTreeSet::new(),
});

fn note_skip(path: &Path, set: impl FnOnce(&mut QuerySkips) -> &mut BTreeSet<PathBuf>) {
    if let Ok(mut s) = QUERY_SKIPS.lock()
        && s.active > 0
    {
        set(&mut s).insert(path.to_path_buf());
    }
}

fn note_excluded(path: &Path) {
    note_skip(path, |s| &mut s.excluded);
}

/// Records a file whose tree is too deep to extract, for `was_too_deep`.
pub fn note_too_deep(path: &Path) {
    note_skip(path, |s| &mut s.too_deep);
}

/// Records a source file a scan could not read. One `--exclude` hides is not named.
pub fn note_unread(path: &Path) {
    if !hidden_by_exclude(path) {
        note_skip(path, |s| &mut s.unread);
    }
}

pub fn note_unread_named(path: &Path) {
    note_skip(path, |s| &mut s.unread_named);
}

/// The answer's note of the source files its scans could not read, relative to `base`; a file the
/// request names is left out when `told` has the reason.
pub fn unread_note(base: &Path, told: Option<&str>) -> Option<String> {
    const SHOWN: usize = 3;
    let s = QUERY_SKIPS.lock().ok()?;
    let is_told = |p: &PathBuf| {
        let name = p.file_name().unwrap_or(p.as_os_str()).to_string_lossy();
        s.unread_named.contains(p)
            && told.is_some_and(|t| t.contains(&format!("`{name}` not read")))
    };
    let names: Vec<String> = (s.unread.iter().filter(|p| !is_told(p)))
        .map(|p| {
            format!(
                "`{}`",
                crate::resolve::slashed(p.strip_prefix(base).unwrap_or(p))
            )
        })
        .collect();
    let more = match names.len().checked_sub(SHOWN) {
        None | Some(0) => String::new(),
        Some(n) => format!(" and {n} more"),
    };
    let shown = names.get(..SHOWN).unwrap_or(&names).join(", ");
    (!names.is_empty()).then(|| {
        let mb = crate::search::MAX_FILE_BYTES >> 20;
        format!("not read (over {mb} MB, binary or no access): {shown}{more}")
    })
}

pub fn was_too_deep(path: &Path) -> bool {
    QUERY_SKIPS.lock().is_ok_and(|s| s.too_deep.contains(path))
}

/// The answer's note that `--exclude` hid something from this query's walks.
pub fn exclude_note() -> Option<String> {
    let s = QUERY_SKIPS.lock().ok()?;
    let n = s.excluded.len();
    let hid = (n > 0).then(|| format!("`--exclude` hid {n} path(s)"))?;
    Some(match &s.hidden_root {
        Some(dir) => format!("{hid}, among them `{}`, where `path` points", dir.display()),
        None => hid,
    })
}

pub fn with_query_cache<R>(query: impl FnOnce() -> R) -> R {
    if let Ok(mut s) = QUERY_SKIPS.lock() {
        s.active += 1;
    }
    #[cfg(target_os = "windows")]
    if let Ok(mut c) = QUERY_CACHE.lock() {
        c.get_or_insert_default().active += 1;
    }
    let res = query();
    if let Ok(mut s) = QUERY_SKIPS.lock() {
        s.active = s.active.saturating_sub(1);
        if s.active == 0 {
            s.root = None;
            s.named.clear();
            s.hidden_root = None;
            s.excluded.clear();
            s.too_deep.clear();
            s.unread.clear();
            s.unread_named.clear();
        }
    }
    #[cfg(target_os = "windows")]
    if let Some(cache) = QUERY_CACHE.lock().ok().and_then(|mut c| {
        let q = c.as_mut()?;
        q.active = q.active.saturating_sub(1);
        if q.active == 0 { c.take() } else { None }
    }) {
        // Closing tens of thousands of handles takes hundreds of ms: do it after the answer.
        let close = std::thread::Builder::new().spawn(move || drop(cache));
        drop(close);
    }
    res
}

#[cfg(target_os = "windows")]
fn cached_file(path: &Path) -> Option<std::sync::Arc<std::fs::File>> {
    let file = {
        let c = QUERY_CACHE.lock().ok()?;
        c.as_ref()?.files.get(path).cloned()?
    };
    if crate::sandbox::file_unlinked(&file) {
        if let Ok(mut c) = QUERY_CACHE.lock()
            && let Some(q) = c.as_mut()
        {
            q.files.remove(path);
        }
        return None;
    }
    Some(file)
}

#[cfg(target_os = "windows")]
fn cache_file(path: &Path, file: &std::sync::Arc<std::fs::File>) {
    if let Ok(mut c) = QUERY_CACHE.lock()
        && let Some(q) = c.as_mut()
    {
        q.files
            .insert(path.to_path_buf(), std::sync::Arc::clone(file));
    }
}

#[cfg(target_os = "windows")]
pub fn walk_files(root: &Path, include_hidden: bool, extensions: &[&str]) -> Vec<PathBuf> {
    walk_files_cached(root, include_hidden, extensions, false)
}

/// `walk_files` for callers that read every file found: the broker opens them during the walk.
#[cfg(target_os = "windows")]
pub fn walk_files_to_read(root: &Path, include_hidden: bool, extensions: &[&str]) -> Vec<PathBuf> {
    walk_files_cached(root, include_hidden, extensions, true)
}

#[cfg(target_os = "windows")]
fn walk_files_cached(
    root: &Path,
    include_hidden: bool,
    extensions: &[&str],
    open: bool,
) -> Vec<PathBuf> {
    // Open only inside a query (outside one the handles would have nowhere to be kept), and
    // only a tree not opened yet: a warm one reuses its handles and opens just new files.
    let open = open
        && QUERY_CACHE.lock().is_ok_and(|c| {
            c.as_ref()
                .is_some_and(|q| !q.files.keys().any(|k| k.starts_with(root)))
        });
    let key = (
        root.to_path_buf(),
        include_hidden,
        extensions
            .iter()
            .map(|e| (*e).to_string())
            .collect::<Vec<_>>(),
    );
    if let Ok(c) = QUERY_CACHE.lock()
        && let Some(hit) = c.as_ref().and_then(|q| q.walks.get(&key))
    {
        return hit.clone();
    }
    let mut files = win::walk_files(root, include_hidden, extensions, open);
    // The broker walks without `--exclude` (only this worker applies it): drop what falls under it.
    // shortcut: it still walks excluded subtrees and opens their files, if it ever costs, send
    // the globs to the broker.
    let abs = canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let prefixes = exclude_prefixes(&abs);
    let mut dropped = Vec::new();
    files.retain(|p| {
        let Some(rel) = p
            .strip_prefix(root)
            .ok()
            .filter(|r| !r.as_os_str().is_empty())
        else {
            return true;
        };
        // The topmost excluded directory counts once, as the local walk prunes it there.
        let tops = prefixes.iter().filter_map(|prefix| {
            let rel = prefix.join(rel);
            topmost_excluded(&rel, false).map(|top| exclude_base(&abs, prefix).join(top))
        });
        let Some(top) = tops.min() else {
            return true;
        };
        note_excluded(&top);
        dropped.push(p.clone());
        false
    });
    if let Ok(mut c) = QUERY_CACHE.lock()
        && let Some(q) = c.as_mut()
    {
        // Their handles would stay open until the query ends, blocking saves over them.
        for p in &dropped {
            q.files.remove(p);
        }
        q.walks.insert(key, files.clone());
    }
    files
}

fn ends_with_ci(s: &str, suffix: &str) -> bool {
    s.len() >= suffix.len()
        && s.get(s.len() - suffix.len()..)
            .is_some_and(|tail| tail.eq_ignore_ascii_case(suffix))
}

fn is_supported_walk_file(path: &Path, extensions: &[&str]) -> bool {
    if let Some(name) = path.file_name().and_then(|n| n.to_str())
        && (ends_with_ci(name, ".min.css")
            || ends_with_ci(name, ".min.js")
            || ends_with_ci(name, ".min.html"))
    {
        return false;
    }
    if extensions.is_empty() {
        return true;
    }
    let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
        return false;
    };
    extensions
        .iter()
        .any(|allowed| allowed.eq_ignore_ascii_case(ext))
}

#[cfg(any(target_os = "windows", test))]
#[derive(Clone, Debug)]
struct GitignoreRule {
    pattern: String,
    negated: bool,
    dir_only: bool,
    anchored: bool,
}

#[cfg(any(target_os = "windows", test))]
fn parse_gitignore_rules(content: &str) -> Vec<GitignoreRule> {
    let mut rules = Vec::new();
    for raw in content.lines() {
        let mut line = raw.strip_suffix('\r').unwrap_or(raw);
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let negated = if let Some(rest) = line.strip_prefix('!') {
            line = rest;
            true
        } else {
            false
        };
        if let Some(rest) = line
            .strip_prefix("\\#")
            .or_else(|| line.strip_prefix("\\!"))
        {
            let _ = rest;
            line = &line[1..];
        }
        let dir_only = if let Some(rest) = line.strip_suffix('/') {
            line = rest;
            true
        } else {
            false
        };
        let mut anchored = false;
        if let Some(rest) = line.strip_prefix('/') {
            line = rest;
            anchored = true;
        }
        if line.contains('/') {
            anchored = true;
        }
        if !line.is_empty() {
            rules.push(GitignoreRule {
                pattern: line.to_string(),
                negated,
                dir_only,
                anchored,
            });
        }
    }
    rules
}

#[cfg(any(target_os = "windows", test))]
fn glob_match(pat: &str, text: &str) -> bool {
    let p = pat.as_bytes();
    let t = text.as_bytes();
    let mut pi = 0usize;
    let mut ti = 0usize;
    let mut star_pi: Option<usize> = None;
    let mut star_ti = 0usize;

    while ti < t.len() {
        if pi < p.len() && (p[pi] == b'?' || p[pi] == t[ti]) {
            pi += 1;
            ti += 1;
        } else if pi < p.len() && p[pi] == b'*' {
            while pi < p.len() && p[pi] == b'*' {
                pi += 1;
            }
            star_pi = Some(pi);
            star_ti = ti;
        } else if let Some(sp) = star_pi {
            star_ti += 1;
            ti = star_ti;
            pi = sp;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == b'*' {
        pi += 1;
    }
    pi == p.len()
}

#[cfg(any(target_os = "windows", test))]
fn is_ignored_by_scopes(
    scopes: &[(PathBuf, Vec<GitignoreRule>)],
    rel_from_root: &Path,
    file_name: &str,
    is_dir: bool,
) -> bool {
    let mut ignored = false;
    for (scope_base, rules) in scopes {
        let Ok(rel_to_scope) = rel_from_root.strip_prefix(scope_base) else {
            continue;
        };
        let rel_norm = rel_to_scope.to_string_lossy().replace('\\', "/");
        for rule in rules {
            if rule.dir_only && !is_dir {
                continue;
            }
            let matched = if rule.anchored {
                glob_match(&rule.pattern, &rel_norm)
            } else {
                glob_match(&rule.pattern, file_name)
            };
            if matched {
                ignored = !rule.negated;
            }
        }
    }
    ignored
}

/// The Windows broker's walk. Unlike `walk_builder` it reads ignore files from `root` down only
/// (no parent `.gitignore` or `.ignore`, no global git excludes, no `info/exclude` of worktrees
/// and submodules), an outer `.gitignore` also applies inside a nested repository, and the last
/// matching rule wins rather than `.ignore` before `.gitignore`.
#[cfg(any(target_os = "windows", test))]
fn walk_files_pure_std(
    root: &Path,
    include_hidden: bool,
    extensions: &[&str],
    open: Option<&OpenFn<'_>>,
) -> Vec<(PathBuf, u64)> {
    if std::fs::metadata(root).is_ok_and(|m| m.is_file()) {
        return if is_supported_walk_file(root, extensions) {
            vec![(root.to_path_buf(), open.map_or(0, |f| f(root)))]
        } else {
            Vec::new()
        };
    }

    let mut scopes: Vec<(PathBuf, Vec<GitignoreRule>)> = Vec::new();

    let mut out = Vec::new();
    let mut walk = |open: Option<&OpenFn<'_>>| {
        let opts = WalkOpts {
            include_hidden,
            extensions,
            open,
        };
        walk_dir_rec(root, Path::new(""), &opts, &mut scopes, &mut out, true);
    };
    let Some(open) = open else {
        walk(None);
        return out;
    };

    // The walk only queues files (its "handle" is the queue index); `OPEN_THREADS` open them
    // while it goes on, so a large directory is not opened one file at a time.
    let (tx, rx) = std::sync::mpsc::channel::<(usize, PathBuf)>();
    let rx = std::sync::Mutex::new(rx);
    let queued = std::sync::atomic::AtomicUsize::new(0);
    let mut handles = std::thread::scope(|scope| {
        let openers: Vec<_> = (0..OPEN_THREADS)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    // The lock is dropped at the end of this statement, before the open.
                    while let Some((i, path)) = rx.lock().ok().and_then(|rx| rx.recv().ok()) {
                        done.push((i, open(&path)));
                    }
                    done
                })
            })
            .collect();
        walk(Some(&|path: &Path| {
            let i = queued.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let _ = tx.send((i, path.to_path_buf()));
            i as u64
        }));
        drop(tx);
        let mut handles = vec![0u64; queued.into_inner()];
        for opener in openers {
            for (i, handle) in opener.join().unwrap_or_default() {
                handles[i] = handle;
            }
        }
        handles
    });
    for (_, slot) in &mut out {
        *slot = handles.get_mut(*slot as usize).map_or(0, std::mem::take);
    }
    out
}

/// Opening a file the first time waits on the antivirus scan (ms each), not on a core.
#[cfg(any(target_os = "windows", test))]
const OPEN_THREADS: usize = 32;

#[cfg(any(target_os = "windows", test))]
struct WalkOpts<'a> {
    include_hidden: bool,
    extensions: &'a [&'a str],
    open: Option<&'a OpenFn<'a>>,
}

/// Opens a walked file for the worker (returns its handle there, 0 if refused).
#[cfg(any(target_os = "windows", test))]
type OpenFn<'a> = dyn Fn(&Path) -> u64 + Sync + 'a;

#[cfg(any(target_os = "windows", test))]
fn walk_dir_rec(
    dir: &Path,
    rel_dir: &Path,
    opts: &WalkOpts<'_>,
    scopes: &mut Vec<(PathBuf, Vec<GitignoreRule>)>,
    out: &mut Vec<(PathBuf, u64)>,
    par: bool,
) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut items: Vec<_> = entries.flatten().collect();
    items.sort_by_key(|e| e.file_name());

    // Read ignore files only when the listing has one: a failed open per directory is costly.
    // A repository's `info/exclude` ranks below its `.gitignore`, and `.ignore` goes last so it
    // wins over both, as in the `ignore` crate's walker.
    let mut pushed_scopes = 0;
    for name in [".git", ".gitignore", ".ignore"] {
        let file = items
            .iter()
            .find(|e| e.file_name().eq_ignore_ascii_case(name));
        let path = file.map(|e| match name {
            ".git" => e.path().join("info").join("exclude"),
            _ => e.path(),
        });
        if let Some(txt) = path.and_then(|p| std::fs::read_to_string(p).ok()) {
            let rules = parse_gitignore_rules(&txt);
            if !rules.is_empty() {
                scopes.push((rel_dir.to_path_buf(), rules));
                pushed_scopes += 1;
            }
        }
    }

    // `None` = a subdirectory, filled in below in its sorted place.
    let mut kept: Vec<(Option<PathBuf>, PathBuf, PathBuf)> = Vec::new();
    for entry in items {
        let name_os = entry.file_name();
        let name = name_os.to_string_lossy();
        if name == ".git" {
            continue;
        }
        if !opts.include_hidden && name.starts_with('.') {
            continue;
        }
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        let is_dir = ft.is_dir();
        let is_file = ft.is_file();
        if !is_dir && !is_file {
            continue;
        }
        let rel_child = rel_dir.join(&name_os);
        if is_ignored_by_scopes(scopes, &rel_child, &name, is_dir) {
            continue;
        }
        let full = entry.path();
        if is_dir {
            kept.push((None, full, rel_child));
        } else if is_supported_walk_file(&full, opts.extensions) {
            kept.push((Some(full.clone()), full, rel_child));
        }
    }

    let dirs: Vec<(&PathBuf, &PathBuf)> = kept
        .iter()
        .filter(|(file, ..)| file.is_none())
        .map(|(_, full, rel)| (full, rel))
        .collect();
    // Walk the first level with several subdirectories in parallel: one thread per subtree,
    // each with its own copy of the ignore scopes; results keep the sequential order.
    let mut parts: Vec<Vec<(PathBuf, u64)>> = vec![Vec::new(); dirs.len()];
    let parallel = par && dirs.len() >= 2;
    if parallel {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let base: &Vec<(PathBuf, Vec<GitignoreRule>)> = scopes;
        let threads = crate::search::worker_threads().min(dirs.len());
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..threads)
                .map(|_| {
                    scope.spawn(|| {
                        let mut done = Vec::new();
                        loop {
                            let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(&(full, rel)) = dirs.get(i) else {
                                break;
                            };
                            let mut sc = base.clone();
                            let mut o = Vec::new();
                            walk_dir_rec(full, rel, opts, &mut sc, &mut o, false);
                            done.push((i, o));
                        }
                        done
                    })
                })
                .collect();
            for h in handles {
                for (i, o) in h.join().unwrap_or_default() {
                    parts[i] = o;
                }
            }
        });
    }
    let mut parts = parts.into_iter();
    let single = dirs.len() == 1;
    for (file, full, rel) in &kept {
        match file {
            Some(f) => out.push((f.clone(), opts.open.map_or(0, |o| o(f)))),
            None if parallel => out.extend(parts.next().unwrap_or_default()),
            None => walk_dir_rec(full, rel, opts, scopes, out, par && single),
        }
    }

    scopes.truncate(scopes.len().saturating_sub(pushed_scopes));
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEST_ID: AtomicU64 = AtomicU64::new(1);

    #[test]
    fn pure_std_walker_pairs_each_file_with_its_own_handle() {
        let id = TEST_ID.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("haluz_vfs_{}_{}", std::process::id(), id));
        let _ = std::fs::remove_dir_all(&root);
        for dir in ["a", "b"] {
            std::fs::create_dir_all(root.join(dir)).unwrap();
            for n in 0..100 {
                std::fs::write(root.join(dir).join(format!("f{n}.rs")), "").unwrap();
            }
        }
        let name_id = |p: &Path| {
            let rel = p.strip_prefix(&root).unwrap().to_string_lossy();
            rel.bytes()
                .fold(1u64, |h, b| h.wrapping_mul(31) + u64::from(b))
        };
        let files = walk_files_pure_std(&root, false, &["rs"], Some(&name_id));
        assert_eq!(files.len(), 200);
        assert!(files.iter().all(|(p, h)| *h == name_id(p)));
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn pure_std_walker_respects_gitignore_and_hidden_rules() {
        let id = TEST_ID.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("haluz_vfs_{}_{}", std::process::id(), id));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(root.join("target/debug")).unwrap();
        std::fs::create_dir_all(root.join(".hidden")).unwrap();
        std::fs::create_dir_all(root.join(".git")).unwrap();

        std::fs::write(
            root.join(".gitignore"),
            "# comment\ntarget/\n*.log\n!keep.log\n/root_only.rs\n",
        )
        .unwrap();
        std::fs::write(root.join("src/main.rs"), "fn main() {}\n").unwrap();
        std::fs::write(root.join("src/root_only.rs"), "fn ok() {}\n").unwrap();
        std::fs::write(root.join("root_only.rs"), "fn ignored() {}\n").unwrap();
        std::fs::write(root.join("target/debug/out.rs"), "fn ignored() {}\n").unwrap();
        std::fs::write(root.join("app.log"), "ignored\n").unwrap();
        std::fs::write(root.join("keep.log"), "kept\n").unwrap();
        std::fs::write(root.join(".hidden/ci.rs"), "fn hidden() {}\n").unwrap();
        std::fs::write(root.join(".git/config.rs"), "fn git_internal() {}\n").unwrap();

        let rs_no_hidden = walk_files_pure_std(&root, false, &["rs"], None);
        let rels: Vec<String> = rs_no_hidden
            .iter()
            .map(|p| {
                p.0.strip_prefix(&root)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/")
            })
            .collect();
        assert_eq!(rels, vec!["src/main.rs", "src/root_only.rs"]);

        let rs_with_hidden = walk_files_pure_std(&root, true, &["rs"], None);
        let rels_hidden: Vec<String> = rs_with_hidden
            .iter()
            .map(|p| {
                p.0.strip_prefix(&root)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/")
            })
            .collect();
        assert_eq!(
            rels_hidden,
            vec![".hidden/ci.rs", "src/main.rs", "src/root_only.rs"]
        );

        let logs = walk_files_pure_std(&root, false, &["log"], None);
        let log_rels: Vec<String> = logs
            .iter()
            .map(|p| {
                p.0.strip_prefix(&root)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/")
            })
            .collect();
        assert_eq!(log_rels, vec!["keep.log"]);

        let _ = std::fs::remove_dir_all(&root);
    }

    /// Ignore files above the walked root follow git: a parent `.gitignore` applies only within
    /// the same repository (`.git` dir or worktree file), a parent `.ignore` always, anchored at
    /// its own directory; repositories nested in a plain directory keep their own `.gitignore`
    /// and `info/exclude`, and an outer plain `.gitignore` stays out of them.
    #[test]
    fn walk_scopes_parent_ignore_files_like_git() {
        let id = TEST_ID.fetch_add(1, Ordering::Relaxed);
        let x = std::env::temp_dir().join(format!("haluz_vfs_{}_{}", std::process::id(), id));
        let _ = std::fs::remove_dir_all(&x);
        for (path, text) in [
            (".gitignore", "*\n"),
            (".ignore", "Skip.java\n/plain/sub/\n"),
            ("repo/.git/HEAD", ""),
            ("repo/.gitignore", "gen/\n"),
            ("repo/A.java", ""),
            ("repo/Skip.java", ""),
            ("repo/gen/G.java", ""),
            ("repo/sub/B.java", ""),
            ("repo/sub/gen/G.java", ""),
            ("wt/.git", "gitdir: /nowhere\n"),
            ("wt/A.java", ""),
            ("plain/A.java", ""),
            ("plain/Skip.java", ""),
            ("plain/sub/S.java", ""),
            ("multi/.gitignore", "out/\noldrepo/\n"),
            ("multi/oldrepo/.git/HEAD", ""),
            ("multi/oldrepo/A.java", ""),
            ("multi/out/O.java", ""),
            ("multi/r1/.git/HEAD", ""),
            ("multi/r1/.git/info/exclude", "excl/\n"),
            ("multi/r1/excl/E.java", ""),
            ("multi/r1/out/O.java", ""),
            ("multi/wtgit/worktrees/w/commondir", "../..\n"),
            ("multi/wtgit/info/exclude", "wex/\n"),
            ("multi/w/A.java", ""),
            ("multi/w/wex/W.java", ""),
            ("multi/r1/.gitignore", "gen/\n"),
            ("multi/r1/A.java", ""),
            ("multi/r1/gen/G.java", ""),
            ("multi/r2/A.java", ""),
            ("multi/r2/Skip.java", ""),
        ] {
            let f = x.join(path);
            std::fs::create_dir_all(f.parent().unwrap()).unwrap();
            std::fs::write(f, text).unwrap();
        }
        let wt_gitdir = x.join("multi/wtgit/worktrees/w");
        std::fs::write(
            x.join("multi/w/.git"),
            format!("gitdir: {}\n", wt_gitdir.display()),
        )
        .unwrap();
        let walk = |sub: &str| -> Vec<String> {
            let root = x.join(sub);
            let mut v: Vec<String> = local_walk_files(&root, false, &["java"])
                .iter()
                .map(|p| {
                    p.strip_prefix(&root)
                        .unwrap()
                        .to_string_lossy()
                        .replace('\\', "/")
                })
                .collect();
            v.sort();
            v
        };
        assert_eq!(walk("repo"), vec!["A.java", "sub/B.java"]);
        assert_eq!(walk("repo/sub"), vec!["B.java"]);
        assert_eq!(walk("wt"), vec!["A.java"]);
        // A temp dir inside a repository (TMPDIR in a checkout) would make `x` part of it.
        if !x.ancestors().any(|a| a.join(".git").exists()) {
            assert_eq!(walk("plain"), vec!["A.java"]);
            assert_eq!(
                walk("multi"),
                vec!["r1/A.java", "r1/out/O.java", "r2/A.java", "w/A.java"]
            );
            let pure = walk_files_pure_std(&x.join("multi"), false, &["java"], None);
            assert!(!pure.iter().any(|(p, _)| p.ends_with("r1/excl/E.java")));
        }
        let _ = std::fs::remove_dir_all(&x);
    }

    /// A drive path matches nothing on Windows (gitignore globs are relative): rejected there.
    #[test]
    fn windows_drive_excludes_are_absolute() {
        assert!(is_absolute_exclude("C:/x", true));
        assert!(is_absolute_exclude("c:x", true));
        assert!(!is_absolute_exclude("C:/x", false));
        assert!(!is_absolute_exclude("gen/", true));
        assert!(!is_absolute_exclude("/bin", true));
    }

    /// On Windows `src\gen` and `.\gen` are paths, not gitignore escapes.
    #[test]
    fn exclude_globs_take_windows_separators() {
        assert_eq!(exclude_glob(r"src\gen", true), "src/gen");
        assert_eq!(exclude_glob(r" .\.\gen\ ", true), "gen/");
        assert_eq!(exclude_glob(r"./a\#b", false), r"a\#b");
    }

    /// Without `.git` both walkers apply `.gitignore`, and `.ignore` overrides it.
    #[test]
    fn walkers_apply_gitignore_and_ignore_without_git_dir() {
        let id = TEST_ID.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("haluz_vfs_{}_{}", std::process::id(), id));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("gen")).unwrap();
        std::fs::write(root.join(".gitignore"), "gen/\n*.rs\n").unwrap();
        std::fs::write(root.join(".ignore"), "!keep.rs\n").unwrap();
        std::fs::write(root.join("gen/out.rs"), "fn ignored() {}\n").unwrap();
        std::fs::write(root.join("drop.rs"), "fn ignored() {}\n").unwrap();
        std::fs::write(root.join("keep.rs"), "fn kept() {}\n").unwrap();

        let names = |paths: Vec<PathBuf>| -> Vec<String> {
            let mut v: Vec<String> = paths
                .iter()
                .map(|p| {
                    p.strip_prefix(&root)
                        .unwrap()
                        .to_string_lossy()
                        .replace('\\', "/")
                })
                .collect();
            v.sort();
            v
        };
        let pure = walk_files_pure_std(&root, false, &["rs"], None);
        assert_eq!(
            names(pure.into_iter().map(|p| p.0).collect()),
            vec!["keep.rs"]
        );
        assert_eq!(
            names(local_walk_files(&root, false, &["rs"])),
            vec!["keep.rs"]
        );

        let _ = std::fs::remove_dir_all(&root);
    }

    /// A kept handle must notice a save by rename (or a delete), not an in-place write.
    #[cfg(target_os = "windows")]
    #[test]
    fn kept_handle_notices_replaced_file() {
        use crate::sandbox::file_unlinked;
        let dir = std::env::temp_dir().join(format!("haluz-unlinked-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("a.rs");
        std::fs::write(&path, "fn a() {}").unwrap();

        let kept = std::fs::File::open(&path).unwrap();
        std::fs::write(&path, "fn b() {}").unwrap();
        assert!(!file_unlinked(&kept), "in-place write");

        let tmp = dir.join("a.rs.tmp");
        std::fs::write(&tmp, "fn c() {}").unwrap();
        std::fs::rename(&tmp, &path).unwrap();
        assert!(file_unlinked(&kept), "replaced by rename");

        let kept = std::fs::File::open(&path).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert!(file_unlinked(&kept), "deleted");
        // The kept handle does not stop removing its directory either.
        std::fs::remove_dir_all(&dir).unwrap();
        drop(kept);
    }

    #[test]
    fn unc_and_device_paths_are_rejected() {
        // POSIX has no UNC: a leading `//` is an ordinary local path there.
        let blocked_here = cfg!(target_os = "windows");
        for bad in [
            r"\\127.0.0.1\C$\Windows\win.ini",
            "//127.0.0.1/C$/Windows/win.ini",
            r"\\server\share\file.rs",
            r"\\?\UNC\server\share\file.rs",
            r"\??\UNC\server\share\file.rs",
            r"\\.\pipe\haluz",
            r"\\.\PhysicalDrive0",
            r"\\?\GlobalRoot\Device\Harddisk0",
            r"\\?\C:",
        ] {
            let p = Path::new(bad);
            assert_eq!(is_unc_or_device_path(p), blocked_here, "{bad}");
            if !blocked_here {
                continue;
            }
            assert!(!local_exists(p));
            assert!(!local_is_file(p));
            assert!(!local_is_dir(p));
            assert!(local_canonicalize(p).is_err());
            assert!(local_read_file_capped(p, 1024).is_none());
            assert!(local_walk_files(p, false, &["rs"]).is_empty());
        }

        for good in [
            r"C:\Users\dev\a.rs",
            r"\\?\C:\Users\dev\a.rs",
            r"\??\C:\Users\dev\a.rs",
            "/tmp/project/src/main.rs",
            "src/main.rs",
        ] {
            assert!(
                !is_unc_or_device_path(Path::new(good)),
                "expected allowed: {good}"
            );
        }
    }
}
