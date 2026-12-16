use std::fs;
use std::io::ErrorKind;
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// Enters a read-only, no-network, no-exec OS kernel sandbox; `Err` when it cannot be entered
/// (the serving binary then warns and runs without it, `sandbox-check` fails).
/// When `root_dir` is `Some`, macOS Seatbelt also restricts `file-read-data` to `root_dir`
/// plus essential OS runtime directories.
/// On Windows, `bootstrap_windows_appcontainer` re-execs `haluz` inside a 0-capability
/// AppContainer worker served by a Low-IL pure-`std` read-only pipe broker; inside the
/// worker, `enter_readonly_sandbox` verifies AppContainer membership and applies Job Object
/// and process mitigation policies.
pub fn enter_readonly_sandbox(root_dir: Option<&Path>) -> Result<(), String> {
    os_enter_readonly_sandbox(root_dir)
}

/// On Windows, ensures the main engine runs inside a 0-capability AppContainer worker backed
/// by a pure-`std` Low-IL read-only pipe broker. No-op on macOS and Linux.
pub fn bootstrap_windows_appcontainer(locked_root: Option<&Path>) -> Result<(), String> {
    os_bootstrap_windows_appcontainer(locked_root)
}

/// Applies OS-level sandbox/hardening for `haluz-setup`:
/// - macOS: Seatbelt no-network, no-exec, writes whitelisted to `~/.local/bin` and AI client config paths.
/// - Linux: `prctl(PR_SET_NO_NEW_PRIVS)` + Landlock no-exec, no TCP (ABI v4+), writes confined to `$HOME` / `$XDG_CONFIG_HOME` / `$COPILOT_HOME`.
/// - Windows: `SetProcessMitigationPolicy` (`DynamicCode`, `ExtensionPointDisable`, `BinarySignature` MS-signed-only, `ImageLoad` no-remote/no-low-IL), paired with zero network imports verified by CI (`--no-net-binary`).
pub fn enter_installer_sandbox(home: &Path) -> Result<(), String> {
    os_enter_installer_sandbox(home)
}

/// True when `rel` names a path that does not exist but would sit inside `root`. Meant for
/// choosing a message after `validate_path_within_root` failed: it is judged by the nearest
/// existing ancestor, so nothing about paths outside `root` is revealed.
pub fn missing_within_root(rel: &Path, root: &Path) -> bool {
    use std::path::Component;
    // Lexical check first: with `..` the walk could end at an ancestor outside `root`.
    if !rel
        .components()
        .all(|c| matches!(c, Component::Normal(_) | Component::CurDir))
    {
        return false;
    }
    let Ok(canon_root) = crate::vfs::canonicalize(root) else {
        return false;
    };
    let full = root.join(rel);
    for ancestor in full.ancestors() {
        match crate::vfs::canonicalize(ancestor) {
            Ok(c) => return ancestor != full.as_path() && c.starts_with(&canon_root),
            // A dangling link inside `root` may point outside it; "missing" would reveal that.
            Err(e) if e.kind() == ErrorKind::NotFound => {
                if fs::symlink_metadata(ancestor).is_ok() {
                    return false;
                }
            }
            // A sandbox or broker refusal must not fall through to `root` and look "missing".
            Err(_) => return false,
        }
    }
    false
}

/// Validates that `requested` resolves inside `root` (prevents `..` / symlink escapes
/// and reveals neither existence nor junction targets outside `root`).
pub fn validate_path_within_root(requested: &Path, root: &Path) -> Result<PathBuf, String> {
    if crate::vfs::is_unc_or_device_path(root) || crate::vfs::is_unc_or_device_path(requested) {
        return Err("access denied: network/UNC paths are not allowed".to_string());
    }
    let canon_root = crate::vfs::canonicalize(root)
        .map_err(|e| format!("failed to canonicalize root `{}`: {e}", root.display()))?;
    let Ok(canon_req) = crate::vfs::canonicalize(requested) else {
        return Err("access denied: path is outside locked workspace".to_string());
    };
    if !canon_req.starts_with(&canon_root) {
        return Err("access denied: path is outside locked workspace".to_string());
    }
    Ok(canon_req)
}

#[cfg(target_os = "windows")]
pub fn windows_system32_dir() -> Result<PathBuf, String> {
    windows_sandbox::system32_dir()
}

fn is_net_denied(err: &std::io::Error) -> bool {
    err.kind() == ErrorKind::PermissionDenied
        || (cfg!(target_os = "windows") && matches!(err.raw_os_error(), Some(10013)))
}

fn probe_write_denied(dir: &Path, label: &str) -> Result<(), String> {
    let probe_path = dir.join(format!("haluz_probe_{}.tmp", std::process::id()));
    match fs::OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .open(&probe_path)
    {
        Ok(_) => {
            let _ = fs::remove_file(&probe_path);
            Err(format!(
                "SECURITY FAILURE: {label} disk write to `{}` was NOT blocked by sandbox",
                probe_path.display()
            ))
        }
        Err(e) if e.kind() == ErrorKind::PermissionDenied => Ok(()),
        Err(e) => Err(format!(
            "unexpected error on {label} write probe `{}`: {e}",
            probe_path.display()
        )),
    }
}

/// Activates the strict read-only sandbox and probes read, write, network, and exec
/// to prove the kernel enforces all security boundaries.
pub fn run_sandbox_self_check() -> Result<String, String> {
    enter_readonly_sandbox(None)?;
    #[cfg(target_os = "windows")]
    if !windows_sandbox::is_in_appcontainer()? {
        return Err("SECURITY FAILURE: not running inside AppContainer".to_string());
    }

    let mut report = String::new();

    // 1. Read must succeed (on Windows, AppContainer worker reads via the broker pipe).
    let exe = std::env::current_exe().map_err(|e| format!("current_exe failed: {e}"))?;
    if cfg!(target_os = "windows") {
        if !crate::vfs::is_file(&exe) {
            return Err(format!(
                "broker read check failed on `{}` (not found via broker)",
                exe.display()
            ));
        }
    } else {
        fs::metadata(&exe).map_err(|e| format!("read check failed on `{}`: {e}", exe.display()))?;
    }
    report.push_str("read: PASS\n");

    if !cfg!(any(
        target_os = "macos",
        target_os = "linux",
        target_os = "windows"
    )) {
        report.push_str("sandbox: UNSUPPORTED (no OS kernel sandbox on this platform yet)\n");
        return Ok(report);
    }

    // 2. Write to host filesystem must be denied by kernel.
    if cfg!(target_os = "windows") {
        if let Some(exe_dir) = exe.parent() {
            probe_write_denied(exe_dir, "binary-dir")?;
        }
        if let Some(profile) = std::env::var_os("USERPROFILE") {
            let profile = PathBuf::from(profile);
            if crate::vfs::is_dir(&profile) {
                probe_write_denied(&profile, "userprofile")?;
            }
            let local_temp = profile.join("AppData").join("Local").join("Temp");
            if crate::vfs::is_dir(&local_temp) {
                probe_write_denied(&local_temp, "host-temp")?;
            }
            let local_low = profile.join("AppData").join("LocalLow");
            if crate::vfs::is_dir(&local_low) {
                probe_write_denied(&local_low, "LocalLow")?;
            }
        }
        let temp_dir = std::env::temp_dir();
        let temp_lower = temp_dir.to_string_lossy().to_ascii_lowercase();
        if !temp_lower.contains("\\appdata\\local\\packages\\") {
            probe_write_denied(&temp_dir, "temp")?;
        }
    } else {
        probe_write_denied(&std::env::temp_dir(), "temp")?;
    }
    report.push_str("write: DENIED (PASS)\n");

    // 3. Network access must be denied by kernel (Linux kernels < Landlock ABI v4 lack net rules).
    if cfg!(target_os = "windows") {
        // Windows AppContainer enforces network isolation via WFP at ALE_AUTH_CONNECT:
        // both external internet (no `internetClient`) and private LAN (no
        // `privateNetworkClientServer`) outbound connects fail synchronously with
        // WSAEACCES (10013).
        for target in [
            SocketAddr::from(([192, 0, 2, 1], 80)),
            SocketAddr::from(([10, 255, 255, 1], 443)),
        ] {
            match TcpStream::connect(target) {
                Ok(_) => {
                    return Err(format!(
                        "SECURITY FAILURE: network connect to {target} was NOT blocked by sandbox"
                    ));
                }
                Err(e) if is_net_denied(&e) => {}
                Err(e) => {
                    return Err(format!(
                        "unexpected error on network connect probe to {target}: {e} (os error {:?})",
                        e.raw_os_error()
                    ));
                }
            }
        }
        report.push_str("network: DENIED (PASS)\n");
    } else {
        match TcpListener::bind("127.0.0.1:0") {
            Ok(_) if cfg!(target_os = "linux") => {
                report.push_str("network: UNSUPPORTED (kernel < Landlock ABI v4)\n");
            }
            Ok(_) => {
                return Err("SECURITY FAILURE: network bind was NOT blocked by sandbox".to_string());
            }
            Err(e) if is_net_denied(&e) => match TcpStream::connect("127.0.0.1:1") {
                Ok(_) => {
                    return Err(
                        "SECURITY FAILURE: network connect was NOT blocked by sandbox".to_string(),
                    );
                }
                Err(e) if is_net_denied(&e) => {
                    report.push_str("network: DENIED (PASS)\n");
                }
                Err(e) if cfg!(target_os = "linux") && e.kind() == ErrorKind::ConnectionRefused => {
                    report.push_str("network: UNSUPPORTED (kernel < Landlock ABI v4)\n");
                }
                Err(e) => {
                    return Err(format!("unexpected error on network connect probe: {e}"));
                }
            },
            Err(e) => return Err(format!("unexpected error on network bind probe: {e}")),
        }
    }

    // 4. Child process exec must be denied by kernel.
    // Inherited stdio opens no pipe or `/dev/null` (both blocked by write-denying sandboxes),
    // so only the exec itself can fail and a denied open is never mistaken for a denied exec.
    let mut probe = if cfg!(target_os = "windows") {
        let mut c = Command::new("cmd.exe");
        c.args(["/C", "echo", "probe"]);
        c
    } else {
        let mut c = Command::new("/bin/echo");
        c.arg("probe");
        c
    };
    let exec_res = probe
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status();
    match exec_res {
        Ok(_) => {
            return Err("SECURITY FAILURE: process exec was NOT blocked by sandbox".to_string());
        }
        Err(e)
            if e.kind() == ErrorKind::PermissionDenied
                // 1816: job active-process limit; 367: child-process mitigation policy.
                || (cfg!(target_os = "windows")
                    && matches!(e.raw_os_error(), Some(1816 | 367))) =>
        {
            report.push_str("exec: DENIED (PASS)\n");
        }
        Err(e) => {
            return Err(format!("unexpected error on exec probe: {e}"));
        }
    }

    #[cfg(target_os = "windows")]
    {
        report.push_str(&windows_sandbox::summary());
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
    use std::path::Path;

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

    const HANDLED_FS_ALL: u64 = LANDLOCK_ACCESS_FS_EXECUTE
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

    fn create_ruleset(handled_fs: u64) -> Result<Option<c_int>, String> {
        // SAFETY: `prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)` takes scalar flags with no pointers.
        let rc = unsafe { prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) };
        if rc != 0 {
            return Err("prctl(PR_SET_NO_NEW_PRIVS) failed".to_string());
        }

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
            return Ok(None);
        }
        Ok(Some(ruleset_fd))
    }

    fn add_path_rule(ruleset_fd: c_int, path: &Path, allowed_access: u64) -> Result<(), String> {
        let c_path = CString::new(path.to_string_lossy().as_bytes())
            .map_err(|e| format!("invalid path: {e}"))?;
        // SAFETY: `c_path` is valid NUL-terminated UTF-8 bytes.
        let path_fd = unsafe { open(c_path.as_ptr(), O_PATH | O_CLOEXEC) };
        if path_fd >= 0 {
            let rule = PathBeneathAttr {
                allowed_access,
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
        Ok(())
    }

    fn restrict_self(ruleset_fd: c_int) -> Result<(), String> {
        // SAFETY: `ruleset_fd` is a valid Landlock ruleset FD created by `create_ruleset`.
        let res = unsafe { syscall(SYS_LANDLOCK_RESTRICT_SELF, ruleset_fd, 0usize) };
        // SAFETY: `ruleset_fd` is closed once after restricting self.
        unsafe { close(ruleset_fd) };
        if res != 0 {
            return Err("landlock_restrict_self failed".to_string());
        }
        Ok(())
    }

    pub fn enter_readonly(root_dir: Option<&Path>) -> Result<(), String> {
        let Some(ruleset_fd) = create_ruleset(HANDLED_FS_ALL)? else {
            return Err("Landlock is not available on this kernel".to_string());
        };
        let target = root_dir.unwrap_or_else(|| Path::new("/"));
        if let Err(e) = add_path_rule(
            ruleset_fd,
            target,
            LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR,
        ) {
            // SAFETY: Close `ruleset_fd` on rule error before propagating.
            unsafe { close(ruleset_fd) };
            return Err(e);
        }
        restrict_self(ruleset_fd)
    }

    pub fn enter_installer(home: &Path) -> Result<(), String> {
        let Some(ruleset_fd) = create_ruleset(HANDLED_FS_ALL)? else {
            return Ok(());
        };
        let rw = LANDLOCK_ACCESS_FS_READ_FILE
            | LANDLOCK_ACCESS_FS_READ_DIR
            | LANDLOCK_ACCESS_FS_WRITE_FILE
            | LANDLOCK_ACCESS_FS_REMOVE_DIR
            | LANDLOCK_ACCESS_FS_REMOVE_FILE
            | LANDLOCK_ACCESS_FS_MAKE_DIR
            | LANDLOCK_ACCESS_FS_MAKE_REG;
        let mut res = add_path_rule(
            ruleset_fd,
            Path::new("/"),
            LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR,
        )
        .and_then(|()| add_path_rule(ruleset_fd, home, rw));
        for var in ["XDG_CONFIG_HOME", "COPILOT_HOME"] {
            if let Some(val) = std::env::var_os(var).filter(|v| !v.is_empty()) {
                res = res.and_then(|()| add_path_rule(ruleset_fd, Path::new(&val), rw));
            }
        }
        if let Err(e) = res {
            // SAFETY: Close `ruleset_fd` on rule error before propagating.
            unsafe { close(ruleset_fd) };
            return Err(e);
        }
        restrict_self(ruleset_fd)
    }
}

#[cfg(target_os = "linux")]
fn os_enter_readonly_sandbox(root_dir: Option<&Path>) -> Result<(), String> {
    linux_landlock::enter_readonly(root_dir)
}

#[cfg(target_os = "linux")]
fn os_enter_installer_sandbox(home: &Path) -> Result<(), String> {
    linux_landlock::enter_installer(home)
}

#[cfg(target_os = "windows")]
pub(crate) use windows_sandbox::{
    close_in_worker, duplicate_file_into, file_from_broker, file_unlinked, final_path,
};

#[cfg(target_os = "windows")]
mod windows_sandbox {
    use std::ffi::{OsStr, OsString, c_void};
    use std::fs::File;
    use std::mem::size_of;
    use std::os::windows::ffi::{OsStrExt, OsStringExt};
    use std::os::windows::io::{AsRawHandle, FromRawHandle};
    use std::path::{Path, PathBuf};
    use std::ptr;
    use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};

    type Handle = *mut c_void;

    const TOKEN_QUERY: u32 = 0x0008;
    const TOKEN_ADJUST_DEFAULT: u32 = 0x0080;
    const TOKEN_INTEGRITY_LEVEL: u32 = 25;
    const TOKEN_IS_APP_CONTAINER: u32 = 29;
    const SE_GROUP_INTEGRITY: u32 = 0x0000_0020;
    const SECURITY_MANDATORY_UNTRUSTED_RID: u32 = 0x0000_0000;
    const SECURITY_MANDATORY_LOW_RID: u32 = 0x0000_1000;

    const JOB_OBJECT_BASIC_LIMIT_INFORMATION_CLASS: u32 = 2;
    const JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS: u32 = 9;
    const JOB_OBJECT_LIMIT_ACTIVE_PROCESS: u32 = 0x0000_0008;
    const JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE: u32 = 0x0000_2000;

    const PROCESS_DYNAMIC_CODE_POLICY: u32 = 2;
    const PROCESS_EXTENSION_POINT_DISABLE_POLICY: u32 = 6;
    const PROCESS_SIGNATURE_POLICY: u32 = 8;
    const PROCESS_IMAGE_LOAD_POLICY: u32 = 10;
    const PROCESS_CHILD_PROCESS_POLICY: u32 = 13;

    const MIT_DYNAMIC_CODE: u32 = 1 << 0;
    const MIT_EXT_POINTS: u32 = 1 << 1;
    const MIT_SIGNATURE: u32 = 1 << 2;
    const MIT_IMAGE_LOAD: u32 = 1 << 3;
    const MIT_CHILD_PROCESS: u32 = 1 << 4;
    const MIT_JOB_OBJECT: u32 = 1 << 5;
    const MIT_APPCONTAINER: u32 = 1 << 6;

    const ERROR_ACCESS_DENIED: u32 = 5;
    const ERROR_NOT_SUPPORTED: u32 = 50;
    const ERROR_INVALID_PARAMETER: u32 = 87;

    const HANDLE_FLAG_INHERIT: u32 = 0x0000_0001;
    const STARTF_USESTDHANDLES: u32 = 0x0000_0100;
    const CREATE_SUSPENDED: u32 = 0x0000_0004;
    const CREATE_UNICODE_ENVIRONMENT: u32 = 0x0000_0400;
    const EXTENDED_STARTUPINFO_PRESENT: u32 = 0x0008_0000;
    const PROC_THREAD_ATTRIBUTE_HANDLE_LIST: usize = 0x0002_0002;
    const PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES: usize = 0x0002_0009;
    const INFINITE: u32 = 0xFFFF_FFFF;
    const STD_INPUT_HANDLE: u32 = (-10i32) as u32;
    const STD_OUTPUT_HANDLE: u32 = (-11i32) as u32;
    const STD_ERROR_HANDLE: u32 = (-12i32) as u32;
    const INVALID_HANDLE_VALUE_ISIZE: isize = -1;

    static JOB_HANDLE: AtomicUsize = AtomicUsize::new(0);
    static APPLIED_MITIGATIONS: AtomicU32 = AtomicU32::new(0);

    #[repr(C)]
    struct SidIdentifierAuthority {
        value: [u8; 6],
    }

    #[repr(C)]
    struct SidAndAttributes {
        sid: *mut c_void,
        attributes: u32,
    }

    #[repr(C)]
    struct TokenMandatoryLabel {
        label: SidAndAttributes,
    }

    #[repr(C)]
    struct JobObjectBasicLimitInformation {
        per_process_user_time_limit: i64,
        per_job_user_time_limit: i64,
        limit_flags: u32,
        minimum_working_set_size: usize,
        maximum_working_set_size: usize,
        active_process_limit: u32,
        affinity: usize,
        priority_class: u32,
        scheduling_class: u32,
    }

    #[allow(dead_code)]
    #[repr(C)]
    struct IoCounters {
        read_operation_count: u64,
        write_operation_count: u64,
        other_operation_count: u64,
        read_transfer_count: u64,
        write_transfer_count: u64,
        other_transfer_count: u64,
    }

    #[allow(dead_code)]
    #[repr(C)]
    struct JobObjectExtendedLimitInformation {
        basic_limit_information: JobObjectBasicLimitInformation,
        io_info: IoCounters,
        process_memory_limit: usize,
        job_memory_limit: usize,
        peak_process_memory_used: usize,
        peak_job_memory_used: usize,
    }

    #[allow(dead_code)]
    #[repr(C)]
    struct SecurityCapabilities {
        app_container_sid: *mut c_void,
        capabilities: *mut SidAndAttributes,
        capability_count: u32,
        reserved: u32,
    }

    #[allow(dead_code)]
    #[repr(C)]
    struct StartupInfoW {
        cb: u32,
        lp_reserved: *mut u16,
        lp_desktop: *mut u16,
        lp_title: *mut u16,
        dw_x: u32,
        dw_y: u32,
        dw_x_size: u32,
        dw_y_size: u32,
        dw_x_count_chars: u32,
        dw_y_count_chars: u32,
        dw_fill_attribute: u32,
        dw_flags: u32,
        w_show_window: u16,
        cb_reserved2: u16,
        lp_reserved2: *mut u8,
        h_std_input: Handle,
        h_std_output: Handle,
        h_std_error: Handle,
    }

    #[allow(dead_code)]
    #[repr(C)]
    struct StartupInfoExW {
        startup_info: StartupInfoW,
        lp_attribute_list: *mut c_void,
    }

    #[allow(dead_code)]
    #[repr(C)]
    struct ProcessInformation {
        h_process: Handle,
        h_thread: Handle,
        dw_process_id: u32,
        dw_thread_id: u32,
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetCurrentProcess() -> Handle;
        fn DuplicateHandle(
            h_source_process: Handle,
            h_source: Handle,
            h_target_process: Handle,
            lp_target: *mut Handle,
            dw_desired_access: u32,
            b_inherit_handle: i32,
            dw_options: u32,
        ) -> i32;
        fn GetFinalPathNameByHandleW(h_file: Handle, buf: *mut u16, len: u32, flags: u32) -> u32;
        fn GetFileInformationByHandleEx(
            h_file: Handle,
            class: u32,
            info: *mut c_void,
            size: u32,
        ) -> i32;
        fn GetLastError() -> u32;
        fn CloseHandle(h_object: Handle) -> i32;
        fn CreateJobObjectW(lp_job_attributes: *const c_void, lp_name: *const u16) -> Handle;
        fn SetInformationJobObject(
            h_job: Handle,
            job_object_information_class: u32,
            lp_job_object_information: *const c_void,
            cb_job_object_information_length: u32,
        ) -> i32;
        fn AssignProcessToJobObject(h_job: Handle, h_process: Handle) -> i32;
        fn SetProcessMitigationPolicy(
            mitigation_policy: u32,
            lp_buffer: *const c_void,
            dw_length: usize,
        ) -> i32;
        fn CreatePipe(
            h_read_pipe: *mut Handle,
            h_write_pipe: *mut Handle,
            lp_pipe_attributes: *const c_void,
            n_size: u32,
        ) -> i32;
        fn SetHandleInformation(h_object: Handle, dw_mask: u32, dw_flags: u32) -> i32;
        fn GetHandleInformation(h_object: Handle, lpdw_flags: *mut u32) -> i32;
        fn GetStdHandle(n_std_handle: u32) -> Handle;
        fn InitializeProcThreadAttributeList(
            lp_attribute_list: *mut c_void,
            dw_attribute_count: u32,
            dw_flags: u32,
            lp_size: *mut usize,
        ) -> i32;
        fn UpdateProcThreadAttribute(
            lp_attribute_list: *mut c_void,
            dw_flags: u32,
            attribute: usize,
            lp_value: *const c_void,
            cb_size: usize,
            lp_previous_value: *mut c_void,
            lp_return_size: *mut usize,
        ) -> i32;
        fn DeleteProcThreadAttributeList(lp_attribute_list: *mut c_void);
        fn CreateProcessW(
            lp_application_name: *const u16,
            lp_command_line: *mut u16,
            lp_process_attributes: *const c_void,
            lp_thread_attributes: *const c_void,
            b_inherit_handles: i32,
            dw_creation_flags: u32,
            lp_environment: *const c_void,
            lp_current_directory: *const u16,
            lp_startup_info: *const StartupInfoExW,
            lp_process_information: *mut ProcessInformation,
        ) -> i32;
        fn ResumeThread(h_thread: Handle) -> u32;
        fn TerminateProcess(h_process: Handle, u_exit_code: u32) -> i32;
        fn WaitForSingleObject(h_handle: Handle, dw_milliseconds: u32) -> u32;
        fn GetExitCodeProcess(h_process: Handle, lp_exit_code: *mut u32) -> i32;
        fn GetCommandLineW() -> *const u16;
        fn GetSystemDirectoryW(lp_buffer: *mut u16, u_size: u32) -> u32;
    }

    #[link(name = "advapi32")]
    unsafe extern "system" {
        fn OpenProcessToken(
            process_handle: Handle,
            desired_access: u32,
            token_handle: *mut Handle,
        ) -> i32;
        fn GetTokenInformation(
            token_handle: Handle,
            token_information_class: u32,
            token_information: *mut c_void,
            token_information_length: u32,
            return_length: *mut u32,
        ) -> i32;
        fn AllocateAndInitializeSid(
            p_identifier_authority: *const SidIdentifierAuthority,
            n_sub_authority_count: u8,
            n_sub_authority_0: u32,
            n_sub_authority_1: u32,
            n_sub_authority_2: u32,
            n_sub_authority_3: u32,
            n_sub_authority_4: u32,
            n_sub_authority_5: u32,
            n_sub_authority_6: u32,
            n_sub_authority_7: u32,
            p_sid: *mut *mut c_void,
        ) -> i32;
        fn GetLengthSid(p_sid: *mut c_void) -> u32;
        fn FreeSid(p_sid: *mut c_void) -> *mut c_void;
        fn SetTokenInformation(
            token_handle: Handle,
            token_information_class: u32,
            token_information: *const c_void,
            token_information_length: u32,
        ) -> i32;
    }

    #[link(name = "userenv")]
    unsafe extern "system" {
        fn CreateAppContainerProfile(
            psz_app_container_name: *const u16,
            psz_display_name: *const u16,
            psz_description: *const u16,
            p_capabilities: *const SidAndAttributes,
            dw_capability_count: u32,
            ppsid_app_container_sid: *mut *mut c_void,
        ) -> i32;
        fn DeriveAppContainerSidFromAppContainerName(
            psz_app_container_name: *const u16,
            ppsid_app_container_sid: *mut *mut c_void,
        ) -> i32;
    }

    /// Attempts and pause for the lock-free profile setup: concurrent first starts may see
    /// transient errors while another process is still creating the same profile.
    const PROFILE_RETRIES: u32 = 40;
    const PROFILE_RETRY_MS: u64 = 25;

    fn ensure_appcontainer_sid() -> Result<*mut c_void, String> {
        const HRESULT_ALREADY_EXISTS: i32 = 0x8007_00B7u32 as i32;
        let container_name = to_wide_z(OsStr::new("haluz.sandbox"));
        let display_name = to_wide_z(OsStr::new("haluz sandbox"));
        let description = to_wide_z(OsStr::new("Read-only no-network AppContainer for haluz"));
        let mut last_hr = 0;
        for _ in 0..PROFILE_RETRIES {
            let mut ac_sid: *mut c_void = ptr::null_mut();
            // SAFETY: All wide strings are NUL-terminated UTF-16 and `ac_sid` is a valid out-pointer.
            let hr = unsafe {
                CreateAppContainerProfile(
                    container_name.as_ptr(),
                    display_name.as_ptr(),
                    description.as_ptr(),
                    ptr::null(),
                    0,
                    &mut ac_sid,
                )
            };
            if hr == 0 && !ac_sid.is_null() {
                return Ok(ac_sid);
            }
            if hr == HRESULT_ALREADY_EXISTS {
                // SAFETY: `container_name` is NUL-terminated UTF-16 and `ac_sid` is a valid out-pointer.
                let derive_hr = unsafe {
                    DeriveAppContainerSidFromAppContainerName(container_name.as_ptr(), &mut ac_sid)
                };
                if derive_hr != 0 || ac_sid.is_null() {
                    return Err(format!(
                        "DeriveAppContainerSidFromAppContainerName failed with HRESULT 0x{derive_hr:08x}"
                    ));
                }
                return Ok(ac_sid);
            }
            last_hr = hr;
            std::thread::sleep(std::time::Duration::from_millis(PROFILE_RETRY_MS));
        }
        Err(format!(
            "CreateAppContainerProfile failed with HRESULT 0x{last_hr:08x}"
        ))
    }

    fn to_wide_z(s: &OsStr) -> Vec<u16> {
        let mut v: Vec<u16> = s.encode_wide().collect();
        v.push(0);
        v
    }

    pub(super) fn is_in_appcontainer() -> Result<bool, String> {
        let mut token: Handle = ptr::null_mut();
        // SAFETY: `GetCurrentProcess` returns a pseudo-handle and `token` is a valid out-pointer.
        let ok_open = unsafe { OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &mut token) };
        if ok_open == 0 || token.is_null() {
            // SAFETY: `GetLastError` reads the calling thread's last Win32 error code.
            let err = unsafe { GetLastError() };
            return Err(format!("OpenProcessToken failed with Win32 error {err}"));
        }
        let mut flag: u32 = 0;
        let mut ret_len: u32 = 0;
        // SAFETY: `token` is valid and `flag` has exact 4-byte `DWORD` size for `TokenIsAppContainer`.
        let (ok, err) = unsafe {
            let ok = GetTokenInformation(
                token,
                TOKEN_IS_APP_CONTAINER,
                (&raw mut flag).cast::<c_void>(),
                size_of::<u32>() as u32,
                &mut ret_len,
            );
            let e = if ok == 0 { GetLastError() } else { 0 };
            CloseHandle(token);
            (ok, e)
        };
        if ok == 0 {
            return Err(format!(
                "GetTokenInformation(TokenIsAppContainer) failed with Win32 error {err}"
            ));
        }
        Ok(flag != 0)
    }

    fn create_broker_pipe_pair() -> Result<(Handle, Handle), String> {
        let mut rd: Handle = ptr::null_mut();
        let mut wr: Handle = ptr::null_mut();
        // SAFETY: Null security attributes creates non-inheritable 256 KiB anonymous pipe handles.
        let ok = unsafe { CreatePipe(&mut rd, &mut wr, ptr::null(), 256 * 1024) };
        if ok == 0 || rd.is_null() || wr.is_null() {
            // SAFETY: `GetLastError` reads the thread's last Win32 error code.
            let err = unsafe { GetLastError() };
            return Err(format!("CreatePipe failed with Win32 error {err}"));
        }
        Ok((rd, wr))
    }

    fn system32_wide() -> Result<Vec<u16>, String> {
        let mut buf = vec![0u16; 512];
        // SAFETY: `buf` has capacity `buf.len()` wide characters.
        let n = unsafe { GetSystemDirectoryW(buf.as_mut_ptr(), buf.len() as u32) };
        if n == 0 || n as usize >= buf.len() {
            return Err("GetSystemDirectoryW failed".to_string());
        }
        buf.truncate(n as usize);
        buf.push(0);
        Ok(buf)
    }

    pub(super) fn system32_dir() -> Result<PathBuf, String> {
        let mut wide = system32_wide()?;
        if wide.last() == Some(&0) {
            wide.pop();
        }
        Ok(PathBuf::from(OsString::from_wide(&wide)))
    }

    fn command_line_wide_mut() -> Vec<u16> {
        // SAFETY: `GetCommandLineW` returns a pointer to the process's NUL-terminated UTF-16 command line.
        let ptr_cmd = unsafe { GetCommandLineW() };
        let mut len = 0usize;
        // SAFETY: Walk until the NUL terminator of `GetCommandLineW`.
        while unsafe { *ptr_cmd.add(len) } != 0 {
            len += 1;
        }
        // SAFETY: `ptr_cmd` covers `len + 1` valid `u16` values including NUL.
        unsafe { std::slice::from_raw_parts(ptr_cmd, len + 1) }.to_vec()
    }

    fn build_worker_env(rd: Handle, wr: Handle, orig_cwd: &Path) -> Vec<u16> {
        let mut block = Vec::new();
        for (k, v) in std::env::vars_os() {
            if k.eq_ignore_ascii_case("HALUZ_BROKER_RD")
                || k.eq_ignore_ascii_case("HALUZ_BROKER_WR")
                || k.eq_ignore_ascii_case("HALUZ_ORIG_CWD")
            {
                continue;
            }
            block.extend(k.encode_wide());
            block.push(b'=' as u16);
            block.extend(v.encode_wide());
            block.push(0);
        }
        for (k, v) in [
            ("HALUZ_BROKER_RD", (rd as usize).to_string()),
            ("HALUZ_BROKER_WR", (wr as usize).to_string()),
            ("HALUZ_ORIG_CWD", orig_cwd.to_string_lossy().into_owned()),
        ] {
            block.extend(OsStr::new(k).encode_wide());
            block.push(b'=' as u16);
            block.extend(OsStr::new(&v).encode_wide());
            block.push(0);
        }
        block.push(0);
        block
    }

    fn apply_worker_job(process_handle: Handle) -> Result<Handle, String> {
        // SAFETY: Null security attributes and unnamed job creates a private job object handle.
        let job = unsafe { CreateJobObjectW(ptr::null(), ptr::null()) };
        if job.is_null() {
            // SAFETY: `GetLastError` reads the thread's last Win32 error code.
            let err = unsafe { GetLastError() };
            return Err(format!("CreateJobObjectW failed with Win32 error {err}"));
        }
        let ext = JobObjectExtendedLimitInformation {
            basic_limit_information: JobObjectBasicLimitInformation {
                per_process_user_time_limit: 0,
                per_job_user_time_limit: 0,
                limit_flags: JOB_OBJECT_LIMIT_ACTIVE_PROCESS | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE,
                minimum_working_set_size: 0,
                maximum_working_set_size: 0,
                active_process_limit: 1,
                affinity: 0,
                priority_class: 0,
                scheduling_class: 0,
            },
            io_info: IoCounters {
                read_operation_count: 0,
                write_operation_count: 0,
                other_operation_count: 0,
                read_transfer_count: 0,
                write_transfer_count: 0,
                other_transfer_count: 0,
            },
            process_memory_limit: 0,
            job_memory_limit: 0,
            peak_process_memory_used: 0,
            peak_job_memory_used: 0,
        };
        // SAFETY: `job` is valid and `ext` has exact `JOBOBJECT_EXTENDED_LIMIT_INFORMATION` layout.
        let ok_info = unsafe {
            SetInformationJobObject(
                job,
                JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS,
                (&raw const ext).cast::<c_void>(),
                size_of::<JobObjectExtendedLimitInformation>() as u32,
            )
        };
        if ok_info == 0 {
            // SAFETY: Read error and close unused `job` handle.
            let err = unsafe {
                let e = GetLastError();
                CloseHandle(job);
                e
            };
            return Err(format!(
                "SetInformationJobObject(Extended) failed with Win32 error {err}"
            ));
        }
        // SAFETY: `job` and `process_handle` are valid handles.
        let ok_assign = unsafe { AssignProcessToJobObject(job, process_handle) };
        if ok_assign == 0 {
            // SAFETY: Read error and close unused `job` handle.
            let err = unsafe {
                let e = GetLastError();
                CloseHandle(job);
                e
            };
            return Err(format!(
                "AssignProcessToJobObject(worker) failed with Win32 error {err}"
            ));
        }
        Ok(job)
    }

    /// The broker opens files and hands the worker read-only handles instead of their bytes:
    /// the worker can read only what the broker opened for it, and nothing crosses the pipe
    /// but handle values. `file` was opened read-only, so `DUPLICATE_SAME_ACCESS` stays read-only.
    pub(crate) fn duplicate_file_into(file: &File, worker: usize) -> Option<usize> {
        const DUPLICATE_SAME_ACCESS: u32 = 0x2;
        let mut out: Handle = ptr::null_mut();
        // SAFETY: `file` is an open handle owned by this process, `worker` is the worker process
        // handle from `CreateProcessW` (full access, incl. `PROCESS_DUP_HANDLE`), `out` is valid.
        let ok = unsafe {
            DuplicateHandle(
                GetCurrentProcess(),
                file.as_raw_handle(),
                worker as Handle,
                &mut out,
                0,
                0,
                DUPLICATE_SAME_ACCESS,
            )
        };
        (ok != 0 && !out.is_null()).then_some(out as usize)
    }

    /// Closes a handle `duplicate_file_into` put in the worker but the broker will not report.
    pub(crate) fn close_in_worker(worker: usize, raw: usize) {
        const DUPLICATE_CLOSE_SOURCE: u32 = 0x1;
        // SAFETY: `raw` is a handle this broker duplicated into `worker` and never sent, so the
        // worker does not know or use it; no target handle is requested.
        unsafe {
            DuplicateHandle(
                worker as Handle,
                raw as Handle,
                ptr::null_mut(),
                ptr::null_mut(),
                0,
                0,
                DUPLICATE_CLOSE_SOURCE,
            );
        }
    }

    /// Takes ownership of a handle the broker duplicated into this (worker) process.
    pub(crate) fn file_from_broker(raw: usize) -> File {
        // SAFETY: the broker duplicated exactly one fresh handle per non-zero value into this
        // process and never reuses it, so this `File` is its sole owner.
        unsafe { File::from_raw_handle(raw as Handle) }
    }

    /// Whether an open file is no longer the one at its path: deleted, or replaced by a rename
    /// over it (how editors save). Writes in place stay visible through the handle.
    pub(crate) fn file_unlinked(file: &File) -> bool {
        const FILE_STANDARD_INFO_CLASS: u32 = 1;
        #[repr(C)]
        #[derive(Default)]
        struct FileStandardInfo {
            allocation_size: i64,
            end_of_file: i64,
            number_of_links: u32,
            delete_pending: u8,
            directory: u8,
        }
        let mut info = FileStandardInfo::default();
        // SAFETY: `file` is an open handle and `info` a writable `FILE_STANDARD_INFO` of the
        // size passed.
        let ok = unsafe {
            GetFileInformationByHandleEx(
                file.as_raw_handle(),
                FILE_STANDARD_INFO_CLASS,
                (&raw mut info).cast(),
                size_of::<FileStandardInfo>() as u32,
            )
        };
        ok == 0 || info.delete_pending != 0 || info.number_of_links == 0
    }

    /// The final path of an open file (`\\?\C:\...` or `\\?\UNC\...`), as `canonicalize` gives it.
    pub(crate) fn final_path(file: &File) -> Option<PathBuf> {
        let mut buf = vec![0u16; 512];
        loop {
            let cap = u32::try_from(buf.len()).ok()?;
            // SAFETY: `file` is an open handle and `buf` has `cap` writable u16 slots.
            let n = unsafe {
                GetFinalPathNameByHandleW(file.as_raw_handle(), buf.as_mut_ptr(), cap, 0)
            };
            let n = n as usize;
            if n == 0 {
                return None;
            }
            if n < buf.len() {
                return Some(PathBuf::from(OsString::from_wide(&buf[..n])));
            }
            buf.resize(n + 1, 0);
        }
    }

    pub(super) fn bootstrap_appcontainer(locked_root: Option<&Path>) -> Result<(), String> {
        if is_in_appcontainer()? {
            let rd_raw = std::env::var("HALUZ_BROKER_RD")
                .map_err(|_| "AppContainer worker missing HALUZ_BROKER_RD".to_string())?
                .parse::<usize>()
                .map_err(|_| "invalid HALUZ_BROKER_RD handle".to_string())?;
            let wr_raw = std::env::var("HALUZ_BROKER_WR")
                .map_err(|_| "AppContainer worker missing HALUZ_BROKER_WR".to_string())?
                .parse::<usize>()
                .map_err(|_| "invalid HALUZ_BROKER_WR handle".to_string())?;
            // SAFETY: `rd_raw` and `wr_raw` are valid inheritable pipe handles passed by the broker.
            let rd_file = unsafe { File::from_raw_handle(rd_raw as Handle) };
            // SAFETY: `wr_raw` is a valid inheritable pipe handle passed by the broker.
            let wr_file = unsafe { File::from_raw_handle(wr_raw as Handle) };
            crate::vfs::init_pipe_client(rd_file, wr_file);
            return Ok(());
        }

        let exe_path = std::env::current_exe().map_err(|e| format!("current_exe failed: {e}"))?;
        let orig_cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        let exe_w = to_wide_z(exe_path.as_os_str());
        let mut cmd_w = command_line_wide_mut();
        let sys32_w = system32_wide()?;

        let ac_sid = ensure_appcontainer_sid()?;

        let (worker_rd, broker_wr) = match create_broker_pipe_pair() {
            Ok(pair) => pair,
            Err(e) => {
                // SAFETY: `ac_sid` was allocated by `DeriveAppContainerSidFromAppContainerName`.
                unsafe { FreeSid(ac_sid) };
                return Err(e);
            }
        };
        let (broker_rd, worker_wr) = match create_broker_pipe_pair() {
            Ok(pair) => pair,
            Err(e) => {
                // SAFETY: Clean up previously allocated SID and pipe handles.
                unsafe {
                    CloseHandle(worker_rd);
                    CloseHandle(broker_wr);
                    FreeSid(ac_sid);
                }
                return Err(e);
            }
        };

        // Only worker_rd and worker_wr may be inherited; broker ends stay private.
        // SAFETY: `worker_rd`, `worker_wr`, `broker_rd`, `broker_wr` are valid pipe handles.
        unsafe {
            SetHandleInformation(worker_rd, HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT);
            SetHandleInformation(worker_wr, HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT);
            SetHandleInformation(broker_rd, HANDLE_FLAG_INHERIT, 0);
            SetHandleInformation(broker_wr, HANDLE_FLAG_INHERIT, 0);
        }

        let mut inherit_handles: Vec<Handle> = Vec::with_capacity(5);
        inherit_handles.push(worker_rd);
        inherit_handles.push(worker_wr);

        let mut std_in: Handle = ptr::null_mut();
        let mut std_out: Handle = ptr::null_mut();
        let mut std_err: Handle = ptr::null_mut();
        for (std_id, slot) in [
            (STD_INPUT_HANDLE, &mut std_in),
            (STD_OUTPUT_HANDLE, &mut std_out),
            (STD_ERROR_HANDLE, &mut std_err),
        ] {
            // SAFETY: `GetStdHandle` queries standard handle for the process.
            let h = unsafe { GetStdHandle(std_id) };
            let invalid = INVALID_HANDLE_VALUE_ISIZE as Handle;
            if !h.is_null() && h != invalid {
                let mut flags = 0u32;
                // SAFETY: Check that `h` is a real kernel handle.
                let ok_info = unsafe { GetHandleInformation(h, &mut flags) } != 0;
                if ok_info {
                    // SAFETY: Mark standard handle `h` as inheritable for `PROC_THREAD_ATTRIBUTE_HANDLE_LIST`.
                    let ok_inh = unsafe {
                        SetHandleInformation(h, HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT)
                    } != 0;
                    if ok_inh {
                        *slot = h;
                        if !inherit_handles.contains(&h) {
                            inherit_handles.push(h);
                        }
                    }
                }
            }
        }

        let env_block = build_worker_env(worker_rd, worker_wr, &orig_cwd);

        let mut sec_caps = SecurityCapabilities {
            app_container_sid: ac_sid,
            capabilities: ptr::null_mut(),
            capability_count: 0,
            reserved: 0,
        };

        let mut attr_size = 0usize;
        // SAFETY: First call queries required attribute-list buffer size for 2 attributes.
        unsafe { InitializeProcThreadAttributeList(ptr::null_mut(), 2, 0, &mut attr_size) };
        let mut attr_buf = vec![0u64; attr_size.div_ceil(size_of::<u64>())];
        let attr_ptr = attr_buf.as_mut_ptr().cast::<c_void>();

        let startup_ex = StartupInfoExW {
            startup_info: StartupInfoW {
                cb: size_of::<StartupInfoExW>() as u32,
                lp_reserved: ptr::null_mut(),
                lp_desktop: ptr::null_mut(),
                lp_title: ptr::null_mut(),
                dw_x: 0,
                dw_y: 0,
                dw_x_size: 0,
                dw_y_size: 0,
                dw_x_count_chars: 0,
                dw_y_count_chars: 0,
                dw_fill_attribute: 0,
                dw_flags: if !std_in.is_null() || !std_out.is_null() || !std_err.is_null() {
                    STARTF_USESTDHANDLES
                } else {
                    0
                },
                w_show_window: 0,
                cb_reserved2: 0,
                lp_reserved2: ptr::null_mut(),
                h_std_input: std_in,
                h_std_output: std_out,
                h_std_error: std_err,
            },
            lp_attribute_list: attr_ptr,
        };

        // SAFETY: `attr_ptr` is aligned and sized to `attr_size` for 2 attributes.
        let ok_init = unsafe { InitializeProcThreadAttributeList(attr_ptr, 2, 0, &mut attr_size) };
        if ok_init == 0 {
            // SAFETY: Clean up SID and pipes on failure.
            let err = unsafe {
                let e = GetLastError();
                CloseHandle(worker_rd);
                CloseHandle(worker_wr);
                CloseHandle(broker_rd);
                CloseHandle(broker_wr);
                FreeSid(ac_sid);
                e
            };
            return Err(format!(
                "InitializeProcThreadAttributeList failed with Win32 error {err}"
            ));
        }

        // SAFETY: `attr_ptr` is initialized and `sec_caps` stays alive across `CreateProcessW`.
        let ok_caps = unsafe {
            UpdateProcThreadAttribute(
                attr_ptr,
                0,
                PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES,
                (&raw mut sec_caps).cast::<c_void>(),
                size_of::<SecurityCapabilities>(),
                ptr::null_mut(),
                ptr::null_mut(),
            )
        };
        // SAFETY: `attr_ptr` is initialized and `inherit_handles` stays alive across `CreateProcessW`.
        let ok_handles = unsafe {
            UpdateProcThreadAttribute(
                attr_ptr,
                0,
                PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
                inherit_handles.as_ptr().cast::<c_void>(),
                inherit_handles.len() * size_of::<Handle>(),
                ptr::null_mut(),
                ptr::null_mut(),
            )
        };
        if ok_caps == 0 || ok_handles == 0 {
            // SAFETY: Delete attribute list and close all resources.
            let err = unsafe {
                let e = GetLastError();
                DeleteProcThreadAttributeList(attr_ptr);
                CloseHandle(worker_rd);
                CloseHandle(worker_wr);
                CloseHandle(broker_rd);
                CloseHandle(broker_wr);
                FreeSid(ac_sid);
                e
            };
            return Err(format!(
                "UpdateProcThreadAttribute failed with Win32 error {err}"
            ));
        }

        let mut proc_info = ProcessInformation {
            h_process: ptr::null_mut(),
            h_thread: ptr::null_mut(),
            dw_process_id: 0,
            dw_thread_id: 0,
        };

        // A concurrent first start may still be creating the profile (errors 2, 3, 31...);
        // retry briefly instead of failing. Access denied is permanent.
        let mut ok_proc = 0;
        let mut create_err = 0;
        for _ in 0..PROFILE_RETRIES {
            // SAFETY: All pointers in `CreateProcessW` and `startup_ex` remain valid across the call.
            ok_proc = unsafe {
                CreateProcessW(
                    exe_w.as_ptr(),
                    cmd_w.as_mut_ptr(),
                    ptr::null(),
                    ptr::null(),
                    1,
                    EXTENDED_STARTUPINFO_PRESENT | CREATE_SUSPENDED | CREATE_UNICODE_ENVIRONMENT,
                    env_block.as_ptr().cast::<c_void>(),
                    sys32_w.as_ptr(),
                    &startup_ex,
                    &mut proc_info,
                )
            };
            if ok_proc != 0 {
                break;
            }
            // SAFETY: Capture error immediately after `CreateProcessW`.
            create_err = unsafe { GetLastError() };
            if create_err == ERROR_ACCESS_DENIED {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(PROFILE_RETRY_MS));
        }

        // SAFETY: Attribute list, SID, and worker pipe copies in parent are no longer needed.
        unsafe {
            DeleteProcThreadAttributeList(attr_ptr);
            FreeSid(ac_sid);
            CloseHandle(worker_rd);
            CloseHandle(worker_wr);
        }

        if ok_proc == 0 {
            // SAFETY: Close parent's broker pipe handles.
            unsafe {
                CloseHandle(broker_rd);
                CloseHandle(broker_wr);
            }
            if create_err == ERROR_ACCESS_DENIED {
                return Err(format!(
                    "AppContainer launch denied (Win32 error 5): `{}` lacks read+exec for `ALL APPLICATION PACKAGES`; run `haluz-setup install` to install a configured copy in `~/.local/bin` and update your clients",
                    exe_path.display()
                ));
            }
            return Err(format!(
                "CreateProcessW(AppContainer) failed with Win32 error {create_err}"
            ));
        }

        let worker_job = match apply_worker_job(proc_info.h_process) {
            Ok(job) => job,
            Err(e) => {
                // SAFETY: Terminate the still-suspended worker and clean up handles before failing closed.
                unsafe {
                    TerminateProcess(proc_info.h_process, 1);
                    CloseHandle(proc_info.h_thread);
                    CloseHandle(proc_info.h_process);
                    CloseHandle(broker_rd);
                    CloseHandle(broker_wr);
                }
                return Err(e);
            }
        };

        // SAFETY: `proc_info.h_thread` is a valid suspended thread handle.
        unsafe {
            ResumeThread(proc_info.h_thread);
            CloseHandle(proc_info.h_thread);
        }

        // Lock down the broker itself before serving any worker requests.
        if let Err(e) = lock_broker_process() {
            // SAFETY: Terminate worker and close handles before reporting failure.
            unsafe {
                TerminateProcess(proc_info.h_process, 1);
                CloseHandle(broker_rd);
                CloseHandle(broker_wr);
                CloseHandle(worker_job);
                CloseHandle(proc_info.h_process);
            }
            return Err(e);
        }

        // SAFETY: `broker_rd` and `broker_wr` are valid private pipe handles owned by the broker.
        let rd_file = unsafe { File::from_raw_handle(broker_rd) };
        // SAFETY: `broker_wr` is a valid private pipe handle owned by the broker.
        let wr_file = unsafe { File::from_raw_handle(broker_wr) };
        crate::vfs::serve_broker_pipe(
            rd_file,
            wr_file,
            locked_root.map(Path::to_path_buf),
            proc_info.h_process as usize,
        );

        let mut exit_code: u32 = 1;
        // SAFETY: Wait for worker exit, retrieve its exit code, and close process/job handles.
        unsafe {
            WaitForSingleObject(proc_info.h_process, INFINITE);
            GetExitCodeProcess(proc_info.h_process, &mut exit_code);
            CloseHandle(proc_info.h_process);
            CloseHandle(worker_job);
        }
        std::process::exit(exit_code as i32);
    }

    fn lower_integrity(rid: u32) -> Result<(), String> {
        let mut token: Handle = ptr::null_mut();
        // SAFETY: `GetCurrentProcess` returns a pseudo-handle and `token` is a valid out-pointer.
        let ok_open = unsafe {
            OpenProcessToken(
                GetCurrentProcess(),
                TOKEN_ADJUST_DEFAULT | TOKEN_QUERY,
                &mut token,
            )
        };
        if ok_open == 0 || token.is_null() {
            // SAFETY: `GetLastError` reads the calling thread's last Win32 error code.
            let err = unsafe { GetLastError() };
            return Err(format!("OpenProcessToken failed with Win32 error {err}"));
        }

        let authority = SidIdentifierAuthority {
            value: [0, 0, 0, 0, 0, 16],
        };
        let mut il_sid: *mut c_void = ptr::null_mut();
        // SAFETY: Valid authority struct and out-pointer; allocates the mandatory IL SID.
        let ok_sid = unsafe {
            AllocateAndInitializeSid(&authority, 1, rid, 0, 0, 0, 0, 0, 0, 0, &mut il_sid)
        };
        if ok_sid == 0 || il_sid.is_null() {
            // SAFETY: `GetLastError` and `CloseHandle` use valid handles obtained above.
            let err = unsafe {
                let e = GetLastError();
                CloseHandle(token);
                e
            };
            return Err(format!(
                "AllocateAndInitializeSid failed with Win32 error {err}"
            ));
        }

        // SAFETY: `il_sid` is valid; `tml` references it only across `SetTokenInformation`
        // before freeing `il_sid` and closing `token` in all outcomes.
        let (ok_set, err) = unsafe {
            let sid_len = GetLengthSid(il_sid) as usize;
            let tml = TokenMandatoryLabel {
                label: SidAndAttributes {
                    sid: il_sid,
                    attributes: SE_GROUP_INTEGRITY,
                },
            };
            let ok = SetTokenInformation(
                token,
                TOKEN_INTEGRITY_LEVEL,
                (&raw const tml).cast::<c_void>(),
                (size_of::<TokenMandatoryLabel>() + sid_len) as u32,
            );
            let e = if ok == 0 { GetLastError() } else { 0 };
            FreeSid(il_sid);
            CloseHandle(token);
            (ok, e)
        };

        if ok_set == 0 {
            return Err(format!(
                "SetTokenInformation(TokenIntegrityLevel) failed with Win32 error {err}"
            ));
        }
        Ok(())
    }

    fn apply_single_process_job() -> Result<(), String> {
        if JOB_HANDLE.load(Ordering::Acquire) != 0 {
            return Ok(());
        }
        // SAFETY: Null security attributes and unnamed job creates a private job object handle.
        let job = unsafe { CreateJobObjectW(ptr::null(), ptr::null()) };
        if job.is_null() {
            // SAFETY: `GetLastError` reads the thread's last Win32 error code.
            let err = unsafe { GetLastError() };
            return Err(format!("CreateJobObjectW failed with Win32 error {err}"));
        }

        let info = JobObjectBasicLimitInformation {
            per_process_user_time_limit: 0,
            per_job_user_time_limit: 0,
            limit_flags: JOB_OBJECT_LIMIT_ACTIVE_PROCESS,
            minimum_working_set_size: 0,
            maximum_working_set_size: 0,
            active_process_limit: 1,
            affinity: 0,
            priority_class: 0,
            scheduling_class: 0,
        };
        // SAFETY: `job` is a valid job handle and `info` has exact Win32 `JOBOBJECT_BASIC_LIMIT_INFORMATION` layout.
        let ok_info = unsafe {
            SetInformationJobObject(
                job,
                JOB_OBJECT_BASIC_LIMIT_INFORMATION_CLASS,
                (&raw const info).cast::<c_void>(),
                size_of::<JobObjectBasicLimitInformation>() as u32,
            )
        };
        if ok_info == 0 {
            // SAFETY: Close `job` before returning error.
            let err = unsafe {
                let e = GetLastError();
                CloseHandle(job);
                e
            };
            return Err(format!(
                "SetInformationJobObject failed with Win32 error {err}"
            ));
        }

        // SAFETY: `job` and `GetCurrentProcess()` are valid handles.
        let ok_assign = unsafe { AssignProcessToJobObject(job, GetCurrentProcess()) };
        if ok_assign == 0 {
            // SAFETY: Close unused `job` handle on failure.
            let err = unsafe {
                let e = GetLastError();
                CloseHandle(job);
                e
            };
            return Err(format!(
                "AssignProcessToJobObject failed with Win32 error {err}"
            ));
        }

        // Keep the job handle open for the process lifetime unless another thread raced cleanly.
        if JOB_HANDLE
            .compare_exchange(0, job as usize, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            // SAFETY: Another call already stored a job handle; close the redundant handle.
            unsafe { CloseHandle(job) };
        }
        Ok(())
    }

    fn set_mitigation_flags(policy: u32, flags: u32) -> Result<bool, String> {
        // SAFETY: All configured `PROCESS_MITIGATION_*_POLICY` structs are 4-byte flag wrappers.
        let ok = unsafe {
            SetProcessMitigationPolicy(
                policy,
                (&raw const flags).cast::<c_void>(),
                size_of::<u32>(),
            )
        };
        if ok != 0 {
            return Ok(true);
        }
        // SAFETY: `GetLastError` reads the thread's last Win32 error code.
        let err = unsafe { GetLastError() };
        if matches!(
            err,
            ERROR_NOT_SUPPORTED | ERROR_INVALID_PARAMETER | ERROR_ACCESS_DENIED
        ) {
            Ok(false)
        } else {
            Err(format!(
                "SetProcessMitigationPolicy({policy}) failed with Win32 error {err}"
            ))
        }
    }

    fn apply_mitigations(in_appcontainer: bool) -> Result<(), String> {
        let mut bits = if in_appcontainer { MIT_APPCONTAINER } else { 0 };
        let job_res = apply_single_process_job();
        if job_res.is_ok() {
            bits |= MIT_JOB_OBJECT;
        }
        if set_mitigation_flags(PROCESS_DYNAMIC_CODE_POLICY, 0x1)? {
            bits |= MIT_DYNAMIC_CODE;
        }
        if set_mitigation_flags(PROCESS_EXTENSION_POINT_DISABLE_POLICY, 0x1)? {
            bits |= MIT_EXT_POINTS;
        }
        if set_mitigation_flags(PROCESS_SIGNATURE_POLICY, 0x1)? {
            bits |= MIT_SIGNATURE;
        }
        if set_mitigation_flags(PROCESS_IMAGE_LOAD_POLICY, 0x7)? {
            bits |= MIT_IMAGE_LOAD;
        }
        let child_applied = set_mitigation_flags(PROCESS_CHILD_PROCESS_POLICY, 0x1)?;
        if child_applied {
            bits |= MIT_CHILD_PROCESS;
        }
        APPLIED_MITIGATIONS.store(bits, Ordering::Release);

        if job_res.is_err() && !child_applied && !in_appcontainer {
            return job_res;
        }
        Ok(())
    }

    fn lock_broker_process() -> Result<(), String> {
        lower_integrity(SECURITY_MANDATORY_UNTRUSTED_RID)?;
        let _ = set_mitigation_flags(PROCESS_DYNAMIC_CODE_POLICY, 0x1)?;
        let _ = set_mitigation_flags(PROCESS_EXTENSION_POINT_DISABLE_POLICY, 0x1)?;
        let _ = set_mitigation_flags(PROCESS_SIGNATURE_POLICY, 0x1)?;
        let _ = set_mitigation_flags(PROCESS_IMAGE_LOAD_POLICY, 0x7)?;
        let _ = set_mitigation_flags(PROCESS_CHILD_PROCESS_POLICY, 0x1)?;
        Ok(())
    }

    pub(super) fn enter_readonly() -> Result<(), String> {
        let in_ac = is_in_appcontainer()?;
        if !in_ac {
            lower_integrity(SECURITY_MANDATORY_LOW_RID)?;
        }
        apply_mitigations(in_ac)
    }

    pub(super) fn enter_installer() -> Result<(), String> {
        let _ = set_mitigation_flags(PROCESS_DYNAMIC_CODE_POLICY, 0x1)?;
        let _ = set_mitigation_flags(PROCESS_EXTENSION_POINT_DISABLE_POLICY, 0x1)?;
        let _ = set_mitigation_flags(PROCESS_SIGNATURE_POLICY, 0x1)?;
        let _ = set_mitigation_flags(PROCESS_IMAGE_LOAD_POLICY, 0x7)?;
        Ok(())
    }

    pub(super) fn summary() -> String {
        let bits = APPLIED_MITIGATIONS.load(Ordering::Acquire);
        let state = |flag: u32| {
            if bits & flag != 0 {
                "APPLIED"
            } else {
                "SKIPPED"
            }
        };
        let ac = if bits & MIT_APPCONTAINER != 0 {
            "ACTIVE"
        } else {
            "INACTIVE"
        };
        format!(
            "appcontainer={ac}\nmitigations: dynamic_code={}, ext_points={}, ms_signed_dll={}, image_load={}, child_process={}, job_object={}\n",
            state(MIT_DYNAMIC_CODE),
            state(MIT_EXT_POINTS),
            state(MIT_SIGNATURE),
            state(MIT_IMAGE_LOAD),
            state(MIT_CHILD_PROCESS),
            state(MIT_JOB_OBJECT),
        )
    }
}

#[cfg(target_os = "windows")]
fn os_bootstrap_windows_appcontainer(locked_root: Option<&Path>) -> Result<(), String> {
    windows_sandbox::bootstrap_appcontainer(locked_root)
}

#[cfg(not(target_os = "windows"))]
fn os_bootstrap_windows_appcontainer(_locked_root: Option<&Path>) -> Result<(), String> {
    Ok(())
}

#[cfg(target_os = "windows")]
fn os_enter_readonly_sandbox(_root_dir: Option<&Path>) -> Result<(), String> {
    windows_sandbox::enter_readonly()
}

#[cfg(target_os = "windows")]
fn os_enter_installer_sandbox(_home: &Path) -> Result<(), String> {
    windows_sandbox::enter_installer()
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
fn os_enter_readonly_sandbox(_root_dir: Option<&Path>) -> Result<(), String> {
    Ok(())
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
fn os_enter_installer_sandbox(_home: &Path) -> Result<(), String> {
    Ok(())
}
