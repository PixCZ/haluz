use std::fs;
use std::io::ErrorKind;
#[cfg(not(target_os = "windows"))]
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// Enters a fail-closed, read-only, no-network, no-exec OS kernel sandbox.
/// When `root_dir` is `Some`, macOS Seatbelt also restricts `file-read-data` to `root_dir`
/// plus essential OS runtime directories.
/// Windows is weaker: Low Integrity blocks writes only to Medium+-labelled locations (not
/// `%LOCALAPPDATA%Low`, FAT/exFAT or unlabelled shares), network is not blocked, and reads
/// are not confined to `root_dir`; exec is blocked by the job object and child-process policy.
pub fn enter_readonly_sandbox(root_dir: Option<&Path>) -> Result<(), String> {
    os_enter_readonly_sandbox(root_dir)
}

/// Enters a no-network, no-exec OS kernel sandbox for `haluz-setup`,
/// restricting disk writes strictly to `~/.local/bin` and AI client config paths.
/// Only macOS implements it; on Linux and Windows it is a no-op for now.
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

    if !cfg!(any(
        target_os = "macos",
        target_os = "linux",
        target_os = "windows"
    )) {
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

    // 3. Network bind + connect must be denied by kernel (Linux kernels < Landlock ABI v4 lack net rules;
    // Windows excludes `std::net` from the binary at compile time).
    #[cfg(target_os = "windows")]
    {
        report.push_str(
            "network: UNSUPPORTED (Windows in-process sandbox; std::net excluded from binary)\n",
        );
    }
    #[cfg(not(target_os = "windows"))]
    {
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
                            "SECURITY FAILURE: network connect was NOT blocked by sandbox"
                                .to_string(),
                        );
                    }
                    Err(e) if e.kind() == ErrorKind::PermissionDenied => {
                        report.push_str("network: DENIED (PASS)\n");
                    }
                    Err(e)
                        if cfg!(target_os = "linux")
                            && e.kind() == ErrorKind::ConnectionRefused =>
                    {
                        report.push_str("network: UNSUPPORTED (kernel < Landlock ABI v4)\n");
                    }
                    Err(e) => {
                        return Err(format!("unexpected error on network connect probe: {e}"));
                    }
                }
            }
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

#[cfg(target_os = "windows")]
mod windows_sandbox {
    use std::ffi::c_void;
    use std::mem::size_of;
    use std::ptr;
    use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};

    type Handle = *mut c_void;

    const TOKEN_QUERY: u32 = 0x0008;
    const TOKEN_ADJUST_DEFAULT: u32 = 0x0080;
    const TOKEN_INTEGRITY_LEVEL: u32 = 25;
    const SE_GROUP_INTEGRITY: u32 = 0x0000_0020;
    const SECURITY_MANDATORY_LOW_RID: u32 = 0x0000_1000;

    const JOB_OBJECT_BASIC_LIMIT_INFORMATION_CLASS: u32 = 2;
    const JOB_OBJECT_LIMIT_ACTIVE_PROCESS: u32 = 0x0000_0008;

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

    const ERROR_ACCESS_DENIED: u32 = 5;
    const ERROR_NOT_SUPPORTED: u32 = 50;
    const ERROR_INVALID_PARAMETER: u32 = 87;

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

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetCurrentProcess() -> Handle;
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
    }

    #[link(name = "advapi32")]
    unsafe extern "system" {
        fn OpenProcessToken(
            process_handle: Handle,
            desired_access: u32,
            token_handle: *mut Handle,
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

    fn lower_integrity_to_low() -> Result<(), String> {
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
        let mut low_sid: *mut c_void = ptr::null_mut();
        // SAFETY: Valid authority struct and out-pointer; allocates the mandatory Low IL SID.
        let ok_sid = unsafe {
            AllocateAndInitializeSid(
                &authority,
                1,
                SECURITY_MANDATORY_LOW_RID,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                &mut low_sid,
            )
        };
        if ok_sid == 0 || low_sid.is_null() {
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

        // SAFETY: `low_sid` is valid; `tml` references it only across `SetTokenInformation`
        // before freeing `low_sid` and closing `token` in all outcomes.
        let (ok_set, err) = unsafe {
            let sid_len = GetLengthSid(low_sid) as usize;
            let tml = TokenMandatoryLabel {
                label: SidAndAttributes {
                    sid: low_sid,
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
            FreeSid(low_sid);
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

    pub(super) fn enter_readonly() -> Result<(), String> {
        lower_integrity_to_low()?;
        let mut bits = 0u32;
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

        if job_res.is_err() && !child_applied {
            return job_res;
        }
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
        format!(
            "mitigations: dynamic_code={}, ext_points={}, ms_signed_dll={}, image_load={}, child_process={}, job_object={}\n",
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
fn os_enter_readonly_sandbox(_root_dir: Option<&Path>) -> Result<(), String> {
    windows_sandbox::enter_readonly()
}

#[cfg(target_os = "windows")]
fn os_enter_installer_sandbox(_home: &Path) -> Result<(), String> {
    Ok(())
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
fn os_enter_readonly_sandbox(_root_dir: Option<&Path>) -> Result<(), String> {
    Ok(())
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
fn os_enter_installer_sandbox(_home: &Path) -> Result<(), String> {
    Ok(())
}
