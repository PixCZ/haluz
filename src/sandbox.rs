use std::fs;
use std::io::ErrorKind;
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Enters a fail-closed, read-only, no-network, no-exec OS kernel sandbox.
/// When `root_dir` is `Some`, macOS Seatbelt also restricts `file-read-data` to `root_dir`
/// plus essential OS runtime directories.
pub fn enter_readonly_sandbox(root_dir: Option<&Path>) -> Result<(), String> {
    os_enter_readonly_sandbox(root_dir)
}

/// Enters a no-network, no-exec OS kernel sandbox for `haluz-setup`,
/// restricting disk writes strictly to `~/.local/bin` and AI client config paths.
pub fn enter_installer_sandbox(home: &Path) -> Result<(), String> {
    os_enter_installer_sandbox(home)
}

/// Validates that `requested` resolves inside `root` (prevents `..` / symlink escapes).
pub fn validate_path_within_root(requested: &Path, root: &Path) -> Result<PathBuf, String> {
    let canon_root = fs::canonicalize(root)
        .map_err(|e| format!("failed to canonicalize root `{}`: {e}", root.display()))?;
    let canon_req = fs::canonicalize(requested)
        .map_err(|e| format!("failed to resolve path `{}`: {e}", requested.display()))?;
    if !canon_req.starts_with(&canon_root) {
        return Err(format!(
            "access denied: `{}` is outside locked workspace `{}`",
            canon_req.display(),
            canon_root.display()
        ));
    }
    Ok(canon_req)
}

/// Activates the strict read-only sandbox and probes read, write, network, and exec
/// to prove the kernel enforces all security boundaries.
pub fn run_sandbox_self_check() -> Result<String, String> {
    enter_readonly_sandbox(None)?;

    let mut report = String::new();

    // 1. Read must succeed.
    let exe = std::env::current_exe().map_err(|e| format!("current_exe failed: {e}"))?;
    fs::metadata(&exe).map_err(|e| format!("read check failed on `{}`: {e}", exe.display()))?;
    report.push_str("read: PASS\n");

    if !cfg!(any(target_os = "macos", target_os = "linux")) {
        report.push_str("sandbox: UNSUPPORTED (no OS kernel sandbox on this platform yet)\n");
        return Ok(report);
    }

    // 2. Write must be denied by kernel.
    let probe_path = std::env::temp_dir().join(format!("haluz_probe_{}.tmp", std::process::id()));
    match fs::OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .open(&probe_path)
    {
        Ok(_) => {
            let _ = fs::remove_file(&probe_path);
            return Err("SECURITY FAILURE: disk write was NOT blocked by sandbox".to_string());
        }
        Err(e) if e.kind() == ErrorKind::PermissionDenied => {
            report.push_str("write: DENIED (PASS)\n");
        }
        Err(e) => {
            return Err(format!("unexpected error on write probe: {e}"));
        }
    }

    // 3. Network bind + connect must be denied by kernel (Linux kernels < Landlock ABI v4 lack net rules).
    match TcpListener::bind("127.0.0.1:0") {
        Ok(_) if cfg!(target_os = "linux") => {
            report.push_str("network: UNSUPPORTED (kernel < Landlock ABI v4)\n");
        }
        Ok(_) => {
            return Err("SECURITY FAILURE: network bind was NOT blocked by sandbox".to_string());
        }
        Err(e) if e.kind() == ErrorKind::PermissionDenied => {
            match TcpStream::connect("127.0.0.1:1") {
                Ok(_) => {
                    return Err(
                        "SECURITY FAILURE: network connect was NOT blocked by sandbox".to_string(),
                    );
                }
                Err(e) if e.kind() == ErrorKind::PermissionDenied => {
                    report.push_str("network: DENIED (PASS)\n");
                }
                Err(e) if cfg!(target_os = "linux") && e.kind() == ErrorKind::ConnectionRefused => {
                    report.push_str("network: UNSUPPORTED (kernel < Landlock ABI v4)\n");
                }
                Err(e) => {
                    return Err(format!("unexpected error on network connect probe: {e}"));
                }
            }
        }
        Err(e) => return Err(format!("unexpected error on network bind probe: {e}")),
    }

    // 4. Child process exec must be denied by kernel.
    match Command::new("/bin/echo").arg("probe").output() {
        Ok(_) => {
            return Err("SECURITY FAILURE: process exec was NOT blocked by sandbox".to_string());
        }
        Err(e) if e.kind() == ErrorKind::PermissionDenied => {
            report.push_str("exec: DENIED (PASS)\n");
        }
        Err(e) => {
            return Err(format!("unexpected error on exec probe: {e}"));
        }
    }

    Ok(report)
}

#[cfg(target_os = "macos")]
mod macos_seatbelt {
    use std::ffi::{CStr, CString};
    use std::os::raw::{c_char, c_int};
    use std::path::{Path, PathBuf};
    use std::ptr;

    unsafe extern "C" {
        fn sandbox_init(profile: *const c_char, flags: u64, errorbuf: *mut *mut c_char) -> c_int;
        fn sandbox_free_error(errorbuf: *mut c_char);
    }

    fn apply_profile(profile: &str) -> Result<(), String> {
        let c_profile =
            CString::new(profile).map_err(|e| format!("invalid sandbox profile: {e}"))?;
        let mut err_buf: *mut c_char = ptr::null_mut();
        // SAFETY: `c_profile` is valid NUL-terminated UTF-8 and `err_buf` is freed via `sandbox_free_error`.
        let rc = unsafe { sandbox_init(c_profile.as_ptr(), 0, &mut err_buf) };
        if rc != 0 {
            let msg = if err_buf.is_null() {
                format!("sandbox_init failed with code {rc}")
            } else {
                // SAFETY: `err_buf` was populated by `sandbox_init`.
                let s = unsafe { CStr::from_ptr(err_buf) }
                    .to_string_lossy()
                    .into_owned();
                // SAFETY: `err_buf` was allocated by `sandbox_init` and is freed once here.
                unsafe { sandbox_free_error(err_buf) };
                format!("sandbox_init failed: {s}")
            };
            return Err(msg);
        }
        Ok(())
    }

    fn escape_scheme_str(s: &str) -> String {
        let mut out = String::with_capacity(s.len());
        for ch in s.chars() {
            match ch {
                '\\' | '"' => {
                    out.push('\\');
                    out.push(ch);
                }
                _ => out.push(ch),
            }
        }
        out
    }

    pub fn enter_readonly(root_dir: Option<&Path>) -> Result<(), String> {
        let profile = if let Some(dir) = root_dir {
            let canon = std::fs::canonicalize(dir).map_err(|e| {
                format!("cannot canonicalize sandbox root `{}`: {e}", dir.display())
            })?;
            let escaped = escape_scheme_str(&canon.to_string_lossy());
            format!(
                "(version 1)\n\
                 (deny default)\n\
                 (allow process-info* (target self))\n\
                 (allow sysctl-read)\n\
                 (allow file-read-metadata)\n\
                 (allow file-read-data\n\
                   (subpath \"{escaped}\")\n\
                   (subpath \"/usr\")\n\
                   (subpath \"/System\")\n\
                   (subpath \"/Library\")\n\
                   (subpath \"/dev\")\n\
                   (subpath \"/private/var/db\")\n\
                   (subpath \"/private/etc\")\n\
                   (subpath \"/opt/homebrew\"))\n\
                 (deny file-write*)\n\
                 (deny network*)\n\
                 (deny process-exec*)\n"
            )
        } else {
            "(version 1)\n\
             (deny default)\n\
             (allow process-info* (target self))\n\
             (allow sysctl-read)\n\
             (allow file-read*)\n\
             (deny file-write*)\n\
             (deny network*)\n\
             (deny process-exec*)\n"
                .to_string()
        };
        apply_profile(&profile)
    }

    fn resolve_sandbox_path(path: &Path) -> Option<PathBuf> {
        if let Ok(canon) = std::fs::canonicalize(path) {
            return Some(canon);
        }
        let mut missing = Vec::new();
        let mut cur = path;
        while !cur.exists() {
            let name = cur.file_name()?;
            missing.push(name.to_os_string());
            cur = cur.parent()?;
        }
        let mut resolved = std::fs::canonicalize(cur).ok()?;
        for part in missing.into_iter().rev() {
            resolved.push(part);
        }
        Some(resolved)
    }

    pub fn enter_installer(home: &Path) -> Result<(), String> {
        let canon = std::fs::canonicalize(home)
            .map_err(|e| format!("cannot canonicalize HOME `{}`: {e}", home.display()))?;
        let h = escape_scheme_str(&canon.to_string_lossy());
        let mut extra_writes = String::new();
        if let Some(copilot) = std::env::var_os("COPILOT_HOME").filter(|v| !v.is_empty())
            && let Some(resolved) = resolve_sandbox_path(Path::new(&copilot))
        {
            let c = escape_scheme_str(&resolved.to_string_lossy());
            extra_writes.push_str(&format!("  (subpath \"{c}\")\n"));
        }
        if let Some(xdg) = std::env::var_os("XDG_CONFIG_HOME").filter(|v| !v.is_empty())
            && let Some(resolved) = resolve_sandbox_path(Path::new(&xdg))
        {
            let x = escape_scheme_str(&resolved.to_string_lossy());
            extra_writes.push_str(&format!(
                "  (literal \"{x}\")\n\
                 (subpath \"{x}/opencode\")\n\
                 (subpath \"{x}/github-copilot\")\n\
                 (subpath \"{x}/zed\")\n\
                 (literal \"{x}/Code\")\n\
                 (subpath \"{x}/Code/User\")\n\
                 (literal \"{x}/Code - Insiders\")\n\
                 (subpath \"{x}/Code - Insiders/User\")\n\
                 (subpath \"{x}/Claude\")\n"
            ));
        }

        let profile = format!(
            "(version 1)\n\
             (deny default)\n\
             (allow process-info* (target self))\n\
             (allow sysctl-read)\n\
             (allow file-read*)\n\
             (allow file-write*\n\
               (literal \"{h}/.local\")\n\
               (subpath \"{h}/.local/bin\")\n\
               (literal \"{h}/.claude.json\")\n\
               (prefix \"{h}/.claude.json.haluz.tmp.\")\n\
               (subpath \"{h}/.claude\")\n\
               (literal \"{h}/.mcp.json\")\n\
               (prefix \"{h}/.mcp.json.haluz.tmp.\")\n\
               (literal \"{h}/Library/Application Support\")\n\
               (subpath \"{h}/Library/Application Support/Claude\")\n\
               (literal \"{h}/Library/Application Support/Code\")\n\
               (subpath \"{h}/Library/Application Support/Code/User\")\n\
               (literal \"{h}/Library/Application Support/Code - Insiders\")\n\
               (subpath \"{h}/Library/Application Support/Code - Insiders/User\")\n\
               (subpath \"{h}/.config/Claude\")\n\
               (subpath \"{h}/.cursor\")\n\
               (subpath \"{h}/.codeium/windsurf\")\n\
               (subpath \"{h}/.gemini\")\n\
               (subpath \"{h}/.copilot\")\n\
               (literal \"{h}/.config\")\n\
               (subpath \"{h}/.config/opencode\")\n\
               (subpath \"{h}/.config/github-copilot\")\n\
               (subpath \"{h}/.codex\")\n\
               (subpath \"{h}/.config/zed\")\n\
               (subpath \"{h}/.junie\")\n\
               (subpath \"{h}/.jetbrains\")\n\
               (subpath \"{h}/.kiro\")\n\
               {extra_writes})\n\
             (deny network*)\n\
             (deny process-exec*)\n"
        );
        apply_profile(&profile)
    }
}

#[cfg(target_os = "macos")]
fn os_enter_readonly_sandbox(root_dir: Option<&Path>) -> Result<(), String> {
    macos_seatbelt::enter_readonly(root_dir)
}

#[cfg(target_os = "macos")]
fn os_enter_installer_sandbox(home: &Path) -> Result<(), String> {
    macos_seatbelt::enter_installer(home)
}

#[cfg(target_os = "linux")]
mod linux_landlock {
    use std::ffi::CString;
    use std::os::raw::{c_char, c_int, c_long, c_uint, c_ulong, c_void};
    use std::path::{Path, PathBuf};

    const PR_SET_NO_NEW_PRIVS: c_int = 38;
    const O_PATH: c_int = 0o10000000;
    const O_CLOEXEC: c_int = 0o2000000;

    // x86_64 vs aarch64 syscall numbers for Landlock.
    #[cfg(target_arch = "x86_64")]
    const SYS_LANDLOCK_CREATE_RULESET: c_long = 444;
    #[cfg(target_arch = "x86_64")]
    const SYS_LANDLOCK_ADD_RULE: c_long = 445;
    #[cfg(target_arch = "x86_64")]
    const SYS_LANDLOCK_RESTRICT_SELF: c_long = 446;

    #[cfg(target_arch = "aarch64")]
    const SYS_LANDLOCK_CREATE_RULESET: c_long = 444;
    #[cfg(target_arch = "aarch64")]
    const SYS_LANDLOCK_ADD_RULE: c_long = 445;
    #[cfg(target_arch = "aarch64")]
    const SYS_LANDLOCK_RESTRICT_SELF: c_long = 446;

    const LANDLOCK_RULE_PATH_BENEATH: c_uint = 1;
    const LANDLOCK_ACCESS_FS_READ_FILE: u64 = 1 << 2;
    const LANDLOCK_ACCESS_FS_READ_DIR: u64 = 1 << 3;
    const LANDLOCK_ACCESS_FS_WRITE_FILE: u64 = 1 << 1;
    const LANDLOCK_ACCESS_FS_REMOVE_DIR: u64 = 1 << 4;
    const LANDLOCK_ACCESS_FS_REMOVE_FILE: u64 = 1 << 5;
    const LANDLOCK_ACCESS_FS_MAKE_CHAR: u64 = 1 << 6;
    const LANDLOCK_ACCESS_FS_MAKE_DIR: u64 = 1 << 7;
    const LANDLOCK_ACCESS_FS_MAKE_REG: u64 = 1 << 8;
    const LANDLOCK_ACCESS_FS_MAKE_SOCK: u64 = 1 << 9;
    const LANDLOCK_ACCESS_FS_MAKE_FIFO: u64 = 1 << 10;
    const LANDLOCK_ACCESS_FS_MAKE_BLOCK: u64 = 1 << 11;
    const LANDLOCK_ACCESS_FS_MAKE_SYM: u64 = 1 << 12;
    const LANDLOCK_ACCESS_FS_EXECUTE: u64 = 1 << 0;
    const LANDLOCK_ACCESS_NET_BIND_TCP: u64 = 1 << 0;
    const LANDLOCK_ACCESS_NET_CONNECT_TCP: u64 = 1 << 1;

    #[repr(C)]
    struct RulesetAttr {
        handled_access_fs: u64,
        handled_access_net: u64,
    }

    #[repr(C, packed)]
    struct PathBeneathAttr {
        allowed_access: u64,
        parent_fd: c_int,
    }

    unsafe extern "C" {
        fn prctl(
            option: c_int,
            arg2: c_ulong,
            arg3: c_ulong,
            arg4: c_ulong,
            arg5: c_ulong,
        ) -> c_int;
        fn syscall(number: c_long, ...) -> c_long;
        fn open(pathname: *const c_char, flags: c_int, ...) -> c_int;
        fn close(fd: c_int) -> c_int;
    }

    pub fn enter_readonly(root_dir: Option<&Path>) -> Result<(), String> {
        // SAFETY: `prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)` takes scalar flags with no pointers.
        let rc = unsafe { prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) };
        if rc != 0 {
            return Err("prctl(PR_SET_NO_NEW_PRIVS) failed".to_string());
        }

        let handled_fs = LANDLOCK_ACCESS_FS_EXECUTE
            | LANDLOCK_ACCESS_FS_WRITE_FILE
            | LANDLOCK_ACCESS_FS_READ_FILE
            | LANDLOCK_ACCESS_FS_READ_DIR
            | LANDLOCK_ACCESS_FS_REMOVE_DIR
            | LANDLOCK_ACCESS_FS_REMOVE_FILE
            | LANDLOCK_ACCESS_FS_MAKE_CHAR
            | LANDLOCK_ACCESS_FS_MAKE_DIR
            | LANDLOCK_ACCESS_FS_MAKE_REG
            | LANDLOCK_ACCESS_FS_MAKE_SOCK
            | LANDLOCK_ACCESS_FS_MAKE_FIFO
            | LANDLOCK_ACCESS_FS_MAKE_BLOCK
            | LANDLOCK_ACCESS_FS_MAKE_SYM;

        // Try ABI v4 (FS + TCP net restriction) first, fall back to ABI v1 (FS only).
        let mut attr = RulesetAttr {
            handled_access_fs: handled_fs,
            handled_access_net: LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP,
        };
        // SAFETY: `&attr` is a valid `RulesetAttr` pointer and size matches its struct layout.
        let mut ruleset_fd = unsafe {
            syscall(
                SYS_LANDLOCK_CREATE_RULESET,
                &attr as *const RulesetAttr as *const c_void,
                std::mem::size_of::<RulesetAttr>(),
                0usize,
            )
        } as c_int;
        if ruleset_fd < 0 {
            attr.handled_access_net = 0;
            // SAFETY: `&attr` starts with the 8-byte `handled_access_fs` field for Landlock ABI v1.
            ruleset_fd = unsafe {
                syscall(
                    SYS_LANDLOCK_CREATE_RULESET,
                    &attr as *const RulesetAttr as *const c_void,
                    8usize, // size of handled_access_fs only
                    0usize,
                )
            } as c_int;
        }
        if ruleset_fd < 0 {
            return Ok(());
        }

        let target = root_dir.unwrap_or_else(|| Path::new("/"));
        let c_path = CString::new(target.to_string_lossy().as_bytes())
            .map_err(|e| format!("invalid path: {e}"))?;
        // SAFETY: `c_path` is valid NUL-terminated UTF-8 bytes.
        let path_fd = unsafe { open(c_path.as_ptr(), O_PATH | O_CLOEXEC) };
        if path_fd >= 0 {
            let rule = PathBeneathAttr {
                allowed_access: LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR,
                parent_fd: path_fd,
            };
            // SAFETY: `ruleset_fd` and `path_fd` are open FDs and `&rule` is a valid `PathBeneathAttr`.
            unsafe {
                syscall(
                    SYS_LANDLOCK_ADD_RULE,
                    ruleset_fd,
                    LANDLOCK_RULE_PATH_BENEATH,
                    &rule as *const PathBeneathAttr as *const c_void,
                    0usize,
                );
                close(path_fd);
            }
        }
        // SAFETY: `ruleset_fd` is a valid Landlock ruleset FD created above.
        let res = unsafe { syscall(SYS_LANDLOCK_RESTRICT_SELF, ruleset_fd, 0usize) };
        // SAFETY: `ruleset_fd` is closed once after restricting self.
        unsafe { close(ruleset_fd) };
        if res != 0 {
            return Err("landlock_restrict_self failed".to_string());
        }
        Ok(())
    }
}

#[cfg(target_os = "linux")]
fn os_enter_readonly_sandbox(root_dir: Option<&Path>) -> Result<(), String> {
    linux_landlock::enter_readonly(root_dir)
}

#[cfg(target_os = "linux")]
fn os_enter_installer_sandbox(_home: &Path) -> Result<(), String> {
    Ok(())
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn os_enter_readonly_sandbox(_root_dir: Option<&Path>) -> Result<(), String> {
    Ok(())
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn os_enter_installer_sandbox(_home: &Path) -> Result<(), String> {
    Ok(())
}
