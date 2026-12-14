use std::io;
use std::path::{Path, PathBuf};

#[cfg(target_os = "windows")]
mod win {
    use std::collections::BTreeSet;
    use std::fs::{self, File};
    use std::io::{self, BufReader, BufWriter, Read, Write};
    use std::os::windows::ffi::{OsStrExt, OsStringExt};
    use std::path::{Path, PathBuf};
    use std::sync::{Mutex, OnceLock};

    use super::{MAX_WALK_EXTS, walk_files_pure_std};

    const OP_STAT: u8 = 1;
    const OP_READ_FILE: u8 = 2;
    const OP_WALK_FILES: u8 = 3;
    const OP_READ_BATCH: u8 = 4;

    const MAX_WIRE_PATH_UNITS: usize = 65_536;
    const MAX_WIRE_BATCH: usize = 100_000;
    const MAX_WIRE_PAYLOAD: usize = 8 * 1024 * 1024;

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
        let Some(lock) = CLIENT.get() else {
            return super::local_read_file_capped(path, max_bytes);
        };
        let mut client = lock.lock().ok()?;
        let PipeClient { rd, wr } = &mut *client;
        wr.write_all(&[OP_READ_FILE]).ok()?;
        wr.write_all(&max_bytes.to_le_bytes()).ok()?;
        write_wide_path(wr, path).ok()?;
        wr.flush().ok()?;
        let ok = read_u8(rd).ok()?;
        if ok == 0 {
            return None;
        }
        let len = read_u32(rd).ok()? as usize;
        if len > MAX_WIRE_PAYLOAD || (len as u64) > max_bytes {
            return None;
        }
        let mut data = vec![0u8; len];
        rd.read_exact(&mut data).ok()?;
        Some(data)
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
        let mut out = vec![None; paths.len()];
        let Ok(mut client) = lock.lock() else {
            return out;
        };
        let PipeClient { rd, wr } = &mut *client;
        if wr.write_all(&[OP_READ_BATCH]).is_err()
            || wr.write_all(&max_bytes.to_le_bytes()).is_err()
            || wr
                .write_all(&(u32::try_from(paths.len()).unwrap_or(u32::MAX)).to_le_bytes())
                .is_err()
        {
            return out;
        }
        for p in paths {
            if write_wide_path(wr, p).is_err() {
                return out;
            }
        }
        if wr.flush().is_err() {
            return out;
        }
        let Ok(count) = read_u32(rd) else {
            return out;
        };
        let n = (count as usize).min(paths.len());
        for slot in out.iter_mut().take(n) {
            let Ok(ok) = read_u8(rd) else { break };
            if ok == 0 {
                continue;
            }
            let Ok(len) = read_u32(rd) else { break };
            let len = len as usize;
            if len > MAX_WIRE_PAYLOAD || (len as u64) > max_bytes {
                break;
            }
            let mut data = vec![0u8; len];
            if rd.read_exact(&mut data).is_err() {
                break;
            }
            *slot = Some(data);
        }
        out
    }

    pub(super) fn walk_files(
        root: &Path,
        include_hidden: bool,
        extensions: &[&str],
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
        if wr
            .write_all(&[OP_WALK_FILES, u8::from(include_hidden)])
            .is_err()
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

    fn broker_read_one(path: &Path, max_bytes: u64, ceiling: &BrokerCeiling) -> Option<Vec<u8>> {
        let canon = resolve_within_ceiling(path, ceiling)?;
        super::local_read_file_capped(&canon, max_bytes)
    }

    pub(crate) fn serve_broker_pipe(rd: File, wr: File, locked_root: Option<PathBuf>) {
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
                OP_READ_FILE => {
                    let Ok(max_bytes) = read_u64(&mut rd) else {
                        break;
                    };
                    let Ok(path) = read_wide_path(&mut rd) else {
                        break;
                    };
                    let limit = max_bytes.min(crate::search::MAX_FILE_BYTES);
                    let res = broker_read_one(&path, limit, &ceiling);
                    let write_ok = match res {
                        Some(bytes) => {
                            let len = u32::try_from(bytes.len()).unwrap_or(0);
                            wr.write_all(&[1u8]).is_ok()
                                && wr.write_all(&len.to_le_bytes()).is_ok()
                                && wr.write_all(&bytes).is_ok()
                        }
                        None => wr.write_all(&[0u8]).is_ok(),
                    };
                    if !write_ok || wr.flush().is_err() {
                        break;
                    }
                }
                OP_WALK_FILES => {
                    let Ok(hidden_byte) = read_u8(&mut rd) else {
                        break;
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
                    let files = match resolve_within_ceiling(&root, &ceiling) {
                        Some(canon_root) => {
                            let ext_refs: Vec<&str> = exts.iter().map(String::as_str).collect();
                            let raw = walk_files_pure_std(&canon_root, hidden_byte != 0, &ext_refs);
                            // Deduplicate deterministically while preserving ceiling guarantee.
                            let mut seen = BTreeSet::new();
                            let mut filtered = Vec::with_capacity(raw.len());
                            for p in raw {
                                if seen.insert(p.clone()) {
                                    filtered.push(p);
                                }
                            }
                            filtered
                        }
                        None => Vec::new(),
                    };
                    let count = u32::try_from(files.len().min(MAX_WIRE_BATCH)).unwrap_or(u32::MAX);
                    if wr.write_all(&count.to_le_bytes()).is_err() {
                        break;
                    }
                    let mut err = false;
                    for p in files.into_iter().take(count as usize) {
                        if write_wide_path(&mut wr, &p).is_err() {
                            err = true;
                            break;
                        }
                    }
                    if err || wr.flush().is_err() {
                        break;
                    }
                }
                OP_READ_BATCH => {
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
                    let limit = max_bytes.min(crate::search::MAX_FILE_BYTES);
                    let ceiling_ref = &ceiling;
                    let results: Vec<Option<Vec<u8>>> = if paths.len() <= 2 {
                        paths
                            .iter()
                            .map(|p| broker_read_one(p, limit, ceiling_ref))
                            .collect()
                    } else {
                        let threads = crate::search::worker_threads().min(paths.len());
                        let chunk_size = paths.len().div_ceil(threads);
                        let mut out = vec![None; paths.len()];
                        std::thread::scope(|scope| {
                            let mut handles = Vec::with_capacity(threads);
                            for (chunk, out_chunk) in
                                paths.chunks(chunk_size).zip(out.chunks_mut(chunk_size))
                            {
                                handles.push(scope.spawn(move || {
                                    for (p, slot) in chunk.iter().zip(out_chunk.iter_mut()) {
                                        *slot = broker_read_one(p, limit, ceiling_ref);
                                    }
                                }));
                            }
                            for h in handles {
                                let _ = h.join();
                            }
                        });
                        out
                    };

                    let resp_count = u32::try_from(results.len()).unwrap_or(u32::MAX);
                    if wr.write_all(&resp_count.to_le_bytes()).is_err() {
                        break;
                    }
                    let mut err = false;
                    for item in results {
                        match item {
                            Some(bytes) => {
                                let len = u32::try_from(bytes.len()).unwrap_or(0);
                                if wr.write_all(&[1u8]).is_err()
                                    || wr.write_all(&len.to_le_bytes()).is_err()
                                    || wr.write_all(&bytes).is_err()
                                {
                                    err = true;
                                    break;
                                }
                            }
                            None => {
                                if wr.write_all(&[0u8]).is_err() {
                                    err = true;
                                    break;
                                }
                            }
                        }
                    }
                    if err || wr.flush().is_err() {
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

/// Returns `true` if `path` uses a Windows UNC, network share, or non-disk device namespace.
pub fn is_unc_or_device_path(path: &Path) -> bool {
    #[cfg(target_os = "windows")]
    {
        use std::path::{Component, Prefix};
        if let Some(Component::Prefix(prefix)) = path.components().next()
            && !matches!(prefix.kind(), Prefix::Disk(_) | Prefix::VerbatimDisk(_))
        {
            return true;
        }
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
    for anc in path.ancestors() {
        if anc.as_os_str().is_empty() {
            continue;
        }
        if let Ok(target) = std::fs::read_link(anc)
            && is_unc_or_device_path(&target)
        {
            return true;
        }
    }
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
    use std::io::Read as _;
    if is_unc_or_device_path(path) || has_unc_reparse_target(path) {
        return None;
    }
    let meta = std::fs::metadata(path).ok()?;
    if !meta.is_file() || meta.len() > max_bytes {
        return None;
    }
    let file = std::fs::File::open(path).ok()?;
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

#[cfg(not(target_os = "windows"))]
pub fn read_file_capped(path: &Path, max_bytes: u64) -> Option<Vec<u8>> {
    local_read_file_capped(path, max_bytes)
}

#[cfg(target_os = "windows")]
pub fn read_file_capped(path: &Path, max_bytes: u64) -> Option<Vec<u8>> {
    win::read_file_capped(path, max_bytes)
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
    win::read_files_batch(paths, max_bytes)
}

fn local_walk_files(root: &Path, include_hidden: bool, extensions: &[&str]) -> Vec<PathBuf> {
    if is_unc_or_device_path(root) || has_unc_reparse_target(root) {
        return Vec::new();
    }
    let mut out = Vec::new();
    let walker = ignore::WalkBuilder::new(root)
        .hidden(!include_hidden)
        .git_ignore(true)
        .git_global(true)
        .git_exclude(true)
        .filter_entry(|e| e.file_name() != ".git")
        .build();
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

#[cfg(target_os = "windows")]
pub fn walk_files(root: &Path, include_hidden: bool, extensions: &[&str]) -> Vec<PathBuf> {
    win::walk_files(root, include_hidden, extensions)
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

#[cfg(any(target_os = "windows", test))]
fn walk_files_pure_std(root: &Path, include_hidden: bool, extensions: &[&str]) -> Vec<PathBuf> {
    if std::fs::metadata(root).is_ok_and(|m| m.is_file()) {
        return if is_supported_walk_file(root, extensions) {
            vec![root.to_path_buf()]
        } else {
            Vec::new()
        };
    }

    let mut scopes: Vec<(PathBuf, Vec<GitignoreRule>)> = Vec::new();
    let exclude_path = root.join(".git").join("info").join("exclude");
    if let Ok(exclude_txt) = std::fs::read_to_string(&exclude_path) {
        let rules = parse_gitignore_rules(&exclude_txt);
        if !rules.is_empty() {
            scopes.push((PathBuf::new(), rules));
        }
    }

    let mut out = Vec::new();
    walk_dir_rec(
        root,
        Path::new(""),
        include_hidden,
        extensions,
        &mut scopes,
        &mut out,
    );
    out
}

#[cfg(any(target_os = "windows", test))]
fn walk_dir_rec(
    dir: &Path,
    rel_dir: &Path,
    include_hidden: bool,
    extensions: &[&str],
    scopes: &mut Vec<(PathBuf, Vec<GitignoreRule>)>,
    out: &mut Vec<PathBuf>,
) {
    let mut pushed_scope = false;
    if let Ok(txt) = std::fs::read_to_string(dir.join(".gitignore")) {
        let rules = parse_gitignore_rules(&txt);
        if !rules.is_empty() {
            scopes.push((rel_dir.to_path_buf(), rules));
            pushed_scope = true;
        }
    }

    let Ok(entries) = std::fs::read_dir(dir) else {
        if pushed_scope {
            scopes.pop();
        }
        return;
    };

    let mut items: Vec<_> = entries.flatten().collect();
    items.sort_by_key(|e| e.file_name());

    for entry in items {
        let name_os = entry.file_name();
        let name = name_os.to_string_lossy();
        if name == ".git" {
            continue;
        }
        if !include_hidden && name.starts_with('.') {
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
            walk_dir_rec(&full, &rel_child, include_hidden, extensions, scopes, out);
        } else if is_supported_walk_file(&full, extensions) {
            out.push(full);
        }
    }

    if pushed_scope {
        scopes.pop();
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEST_ID: AtomicU64 = AtomicU64::new(1);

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

        let rs_no_hidden = walk_files_pure_std(&root, false, &["rs"]);
        let rels: Vec<String> = rs_no_hidden
            .iter()
            .map(|p| {
                p.strip_prefix(&root)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/")
            })
            .collect();
        assert_eq!(rels, vec!["src/main.rs", "src/root_only.rs"]);

        let rs_with_hidden = walk_files_pure_std(&root, true, &["rs"]);
        let rels_hidden: Vec<String> = rs_with_hidden
            .iter()
            .map(|p| {
                p.strip_prefix(&root)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/")
            })
            .collect();
        assert_eq!(
            rels_hidden,
            vec![".hidden/ci.rs", "src/main.rs", "src/root_only.rs"]
        );

        let logs = walk_files_pure_std(&root, false, &["log"]);
        let log_rels: Vec<String> = logs
            .iter()
            .map(|p| {
                p.strip_prefix(&root)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/")
            })
            .collect();
        assert_eq!(log_rels, vec!["keep.log"]);

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn unc_and_device_paths_are_rejected() {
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
            assert!(is_unc_or_device_path(p), "expected blocked: {bad}");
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
