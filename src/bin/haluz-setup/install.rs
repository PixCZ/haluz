use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::{Map, Value, json};

const CLAUDE_PERMISSION: &str = "mcp__haluz__code_explore";

#[derive(Clone, Copy)]
enum ClientFormat {
    Json {
        top_key: &'static str,
        jsonc: bool,
        build_entry: fn(&Launch) -> Value,
    },
    CodexToml,
}

struct ClientSpec {
    id: &'static str,
    name: &'static str,
    config_path: PathBuf,
    extra_uninstall_paths: Vec<PathBuf>,
    detect_paths: Vec<PathBuf>,
    platform_supported: bool,
    format: ClientFormat,
}

pub enum TargetFilter {
    Auto,
    All,
    Specific {
        ids: Vec<&'static str>,
        strict_ids: Vec<&'static str>,
    },
}

const VALID_IDS: &[&str] = &[
    "claude-code",
    "claude-desktop",
    "vscode",
    "vscode-insiders",
    "copilot-cli",
    "copilot-jetbrains",
    "visual-studio",
    "opencode",
    "cursor",
    "windsurf",
    "gemini",
    "antigravity",
    "antigravity-legacy",
    "codex",
    "zed",
    "junie",
    "jetbrains-air",
    "kiro",
];

const COPILOT_IDS: &[&str] = &[
    "vscode",
    "vscode-insiders",
    "copilot-cli",
    "copilot-jetbrains",
    "visual-studio",
];

/// The `npx` package spec clients run; the release workflow moves `stable` to each new release.
const NPX_SPEC: &str = "github:PixCZ/haluz#stable";

/// How AI clients start haluz: an installed binary, or the self-updating npx launcher.
struct Launch {
    command: String,
    args: Vec<String>,
}

impl Launch {
    fn binary(bin: &str) -> Self {
        Launch {
            command: bin.to_string(),
            args: vec!["mcp".to_string()],
        }
    }

    fn npx() -> Self {
        let args = ["-y", NPX_SPEC, "mcp"].map(String::from).to_vec();
        if cfg!(windows) {
            // `npx` is a `.cmd` script on Windows, and most clients spawn commands without a shell.
            let mut cmd_args = vec!["/c".to_string(), "npx".to_string()];
            cmd_args.extend(args);
            Launch {
                command: "cmd".to_string(),
                args: cmd_args,
            }
        } else {
            Launch {
                command: "npx".to_string(),
                args,
            }
        }
    }
}

/// Clients start the launcher with `npx`, which fetches it from GitHub with `git`. A version check
/// would need exec, so the launcher itself reports a too-old Node.js.
pub fn check_npx_prerequisites() -> Result<(), String> {
    let path = env::var_os("PATH").unwrap_or_default();
    let exts: &[&str] = if cfg!(windows) {
        &[".exe", ".cmd", ".bat"]
    } else {
        &[""]
    };
    let found = |name: &str| {
        env::split_paths(&path).any(|dir| {
            exts.iter()
                .any(|ext| dir.join(format!("{name}{ext}")).is_file())
        })
    };
    let missing: Vec<&str> = [("npx", "Node.js 18+ (npx)"), ("git", "git")]
        .into_iter()
        .filter(|(name, _)| !found(name))
        .map(|(_, what)| what)
        .collect();
    if missing.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "--npx needs {} on PATH; install it, or use `install` for a local copy that works offline",
            missing.join(" and ")
        ))
    }
}

fn build_std_stdio_entry(l: &Launch) -> Value {
    json!({
        "command": l.command,
        "args": l.args
    })
}

fn build_typed_stdio_entry(l: &Launch) -> Value {
    json!({
        "type": "stdio",
        "command": l.command,
        "args": l.args
    })
}

fn build_copilot_cli_entry(l: &Launch) -> Value {
    json!({
        "type": "stdio",
        "command": l.command,
        "args": l.args,
        "tools": ["*"]
    })
}

fn build_opencode_entry(l: &Launch) -> Value {
    let mut command = vec![l.command.clone()];
    command.extend(l.args.iter().cloned());
    json!({
        "type": "local",
        "command": command,
        "enabled": true
    })
}

fn build_zed_entry(l: &Launch) -> Value {
    json!({
        "command": {
            "path": l.command,
            "args": l.args
        }
    })
}

/// `a/b` as native path components, so Windows output shows no mixed separators.
fn rel(path: &str) -> PathBuf {
    path.split('/').collect()
}

fn non_empty_env_path(key: &str) -> Option<PathBuf> {
    env::var_os(key)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

fn app_config_dir(home: &Path) -> PathBuf {
    if cfg!(windows) {
        non_empty_env_path("APPDATA").unwrap_or_else(|| home.join(rel("AppData/Roaming")))
    } else if cfg!(target_os = "macos") {
        home.join(rel("Library/Application Support"))
    } else {
        non_empty_env_path("XDG_CONFIG_HOME").unwrap_or_else(|| home.join(".config"))
    }
}

fn xdg_config_dir(home: &Path) -> PathBuf {
    non_empty_env_path("XDG_CONFIG_HOME").unwrap_or_else(|| home.join(".config"))
}

fn local_app_data_dir(home: &Path) -> PathBuf {
    non_empty_env_path("LOCALAPPDATA").unwrap_or_else(|| home.join(rel("AppData/Local")))
}

fn copilot_home_dir(home: &Path) -> PathBuf {
    non_empty_env_path("COPILOT_HOME").unwrap_or_else(|| home.join(".copilot"))
}

fn copilot_jetbrains_dir(home: &Path) -> PathBuf {
    if let Some(xdg) = non_empty_env_path("XDG_CONFIG_HOME") {
        xdg.join("github-copilot")
    } else if cfg!(windows) {
        local_app_data_dir(home).join("github-copilot")
    } else {
        home.join(rel(".config/github-copilot"))
    }
}

fn client_specs(home: &Path) -> Vec<ClientSpec> {
    let app_dir = app_config_dir(home);
    let xdg_dir = xdg_config_dir(home);
    let local_dir = local_app_data_dir(home);
    let copilot_dir = copilot_home_dir(home);
    let copilot_jb_dir = copilot_jetbrains_dir(home);

    let opencode_dir = xdg_dir.join("opencode");
    let opencode_jsonc = opencode_dir.join("opencode.jsonc");
    let opencode_json = opencode_dir.join("opencode.json");
    let (opencode_path, opencode_extra) = if opencode_jsonc.exists() {
        (opencode_jsonc, vec![opencode_json])
    } else if opencode_json.exists() {
        (opencode_json, vec![opencode_jsonc])
    } else {
        (opencode_jsonc, vec![opencode_json])
    };

    let vscode_user = app_dir.join(rel("Code/User"));
    let vscode_insiders_user = app_dir.join(rel("Code - Insiders/User"));
    let claude_desktop_dir = if cfg!(target_os = "macos") || cfg!(windows) {
        app_dir.join("Claude")
    } else {
        xdg_dir.join("Claude")
    };
    let zed_cfg = xdg_dir.join(rel("zed/settings.json"));

    vec![
        ClientSpec {
            id: "claude-code",
            name: "Claude Code",
            config_path: home.join(".claude.json"),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![home.join(".claude")],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_typed_stdio_entry,
            },
        },
        ClientSpec {
            id: "claude-desktop",
            name: "Claude Desktop",
            config_path: claude_desktop_dir.join("claude_desktop_config.json"),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![claude_desktop_dir],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            id: "vscode",
            name: "VS Code (Copilot)",
            config_path: vscode_user.join("mcp.json"),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![vscode_user],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "servers",
                jsonc: true,
                build_entry: build_typed_stdio_entry,
            },
        },
        ClientSpec {
            id: "vscode-insiders",
            name: "VS Code Insiders (Copilot)",
            config_path: vscode_insiders_user.join("mcp.json"),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![vscode_insiders_user],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "servers",
                jsonc: true,
                build_entry: build_typed_stdio_entry,
            },
        },
        ClientSpec {
            id: "copilot-cli",
            name: "GitHub Copilot CLI",
            config_path: copilot_dir.join("mcp-config.json"),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![copilot_dir],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_copilot_cli_entry,
            },
        },
        ClientSpec {
            id: "copilot-jetbrains",
            name: "GitHub Copilot (JetBrains)",
            config_path: copilot_jb_dir.join(rel("intellij/mcp.json")),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![copilot_jb_dir.join("intellij"), copilot_jb_dir],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "servers",
                jsonc: true,
                build_entry: build_typed_stdio_entry,
            },
        },
        ClientSpec {
            id: "visual-studio",
            name: "Visual Studio (Copilot)",
            config_path: home.join(".mcp.json"),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![local_dir.join(rel("Microsoft/VisualStudio"))],
            platform_supported: cfg!(windows),
            format: ClientFormat::Json {
                top_key: "servers",
                jsonc: true,
                build_entry: build_typed_stdio_entry,
            },
        },
        ClientSpec {
            id: "opencode",
            name: "OpenCode",
            config_path: opencode_path,
            extra_uninstall_paths: opencode_extra,
            detect_paths: vec![opencode_dir],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcp",
                jsonc: true,
                build_entry: build_opencode_entry,
            },
        },
        ClientSpec {
            id: "cursor",
            name: "Cursor",
            config_path: home.join(rel(".cursor/mcp.json")),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![home.join(".cursor")],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            id: "windsurf",
            name: "Windsurf",
            config_path: home.join(rel(".codeium/windsurf/mcp_config.json")),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![home.join(rel(".codeium/windsurf"))],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            id: "gemini",
            name: "Gemini CLI",
            config_path: home.join(rel(".gemini/settings.json")),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![home.join(".gemini")],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            id: "antigravity",
            name: "Antigravity",
            config_path: home.join(rel(".gemini/config/mcp_config.json")),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![home.join(rel(".gemini/config"))],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            id: "antigravity-legacy",
            name: "Antigravity (legacy)",
            config_path: home.join(rel(".gemini/antigravity/mcp_config.json")),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![home.join(rel(".gemini/antigravity"))],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            id: "codex",
            name: "Codex CLI",
            config_path: home.join(rel(".codex/config.toml")),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![home.join(".codex")],
            platform_supported: true,
            format: ClientFormat::CodexToml,
        },
        ClientSpec {
            id: "zed",
            name: "Zed",
            config_path: zed_cfg.clone(),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![zed_cfg],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "context_servers",
                jsonc: true,
                build_entry: build_zed_entry,
            },
        },
        ClientSpec {
            id: "junie",
            name: "JetBrains Junie",
            config_path: home.join(rel(".junie/mcp/mcp.json")),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![home.join(".junie")],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            id: "jetbrains-air",
            name: "JetBrains Air",
            config_path: home.join(rel(".jetbrains/mcp/mcp.json")),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![app_dir.join(rel("JetBrains/air")), home.join(".jetbrains")],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            id: "kiro",
            name: "Kiro",
            config_path: home.join(rel(".kiro/settings/mcp.json")),
            extra_uninstall_paths: Vec::new(),
            detect_paths: vec![home.join(".kiro")],
            platform_supported: true,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                jsonc: false,
                build_entry: build_std_stdio_entry,
            },
        },
    ]
}

pub fn parse_target_filter(spec: &str) -> Result<TargetFilter, String> {
    let trimmed = spec.trim();
    if trimmed.is_empty() || trimmed.eq_ignore_ascii_case("auto") {
        return Ok(TargetFilter::Auto);
    }
    if trimmed.eq_ignore_ascii_case("all") {
        return Ok(TargetFilter::All);
    }

    let mut ids = Vec::new();
    let mut strict_ids = Vec::new();
    for raw in trimmed.split(',') {
        let tok = raw.trim().to_ascii_lowercase();
        if tok.is_empty() {
            continue;
        }
        if tok == "copilot" {
            for &id in COPILOT_IDS {
                if !ids.contains(&id) {
                    ids.push(id);
                }
            }
            continue;
        }
        if let Some(&canonical) = VALID_IDS.iter().find(|&&id| id == tok) {
            if !ids.contains(&canonical) {
                ids.push(canonical);
            }
            if !strict_ids.contains(&canonical) {
                strict_ids.push(canonical);
            }
        } else {
            return Err(format!(
                "unknown target `{tok}` (valid: auto, all, copilot, {})",
                VALID_IDS.join(", ")
            ));
        }
    }
    if ids.is_empty() {
        return Err("empty --target list".to_string());
    }
    Ok(TargetFilter::Specific { ids, strict_ids })
}

pub fn home_dir() -> Result<PathBuf, String> {
    non_empty_env_path("HOME")
        .or_else(|| non_empty_env_path("USERPROFILE"))
        .ok_or_else(|| "HOME / USERPROFILE environment variable is not set".to_string())
}

fn bin_filename() -> &'static str {
    if cfg!(windows) { "haluz.exe" } else { "haluz" }
}

fn installed_bin_path(home: &Path) -> PathBuf {
    home.join(rel(".local/bin")).join(bin_filename())
}

fn resolve_source_haluz(bin_override: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = bin_override {
        if p.is_file() {
            return fs::canonicalize(p)
                .map_err(|e| format!("cannot resolve `{}`: {e}", p.display()));
        }
        return Err(format!("haluz binary not found at `{}`", p.display()));
    }
    let self_exe = env::current_exe().map_err(|e| format!("cannot locate current binary: {e}"))?;
    let sibling = self_exe
        .parent()
        .ok_or_else(|| "cannot resolve parent directory of haluz-setup".to_string())?
        .join(bin_filename());
    if sibling.is_file() {
        Ok(sibling)
    } else {
        Err(format!(
            "sibling `{}` binary not found at `{}` (pass --bin <PATH>)",
            bin_filename(),
            sibling.display()
        ))
    }
}

/// Copies the `haluz` binary to `~/.local/bin/haluz` and registers it in detected or targeted AI clients.
pub fn run_install(
    bin_override: Option<&Path>,
    target: &TargetFilter,
    dry_run: bool,
) -> Result<String, String> {
    let home = home_dir()?;
    let source_bin = resolve_source_haluz(bin_override)?;
    let target_bin = installed_bin_path(&home);

    let mut out = String::new();
    let same_bin = fs::canonicalize(&source_bin).ok() == fs::canonicalize(&target_bin).ok()
        && target_bin.exists();

    if same_bin {
        let _ = writeln!(out, "[binary] already at {}", target_bin.display());
    } else if dry_run {
        let _ = writeln!(
            out,
            "[dry-run] would install binary {} -> {}",
            source_bin.display(),
            target_bin.display()
        );
    } else {
        copy_binary_atomic(&source_bin, &target_bin)?;
        let _ = writeln!(out, "[binary] installed to {}", target_bin.display());
    }

    let launch = Launch::binary(&target_bin.to_string_lossy());
    register_clients(&home, &launch, target, dry_run, &mut out);
    Ok(out)
}

/// Registers the `haluz` binary path (or, with `npx`, the self-updating launcher) in detected or
/// targeted AI clients without copying.
pub fn run_setup(
    bin_override: Option<&Path>,
    npx: bool,
    target: &TargetFilter,
    dry_run: bool,
) -> Result<String, String> {
    let home = home_dir()?;
    let mut out = String::new();
    let launch = if npx {
        let _ = writeln!(out, "[launcher] npx -y {NPX_SPEC} (updates itself)");
        Launch::npx()
    } else {
        let bin_str = resolve_source_haluz(bin_override)?
            .to_string_lossy()
            .into_owned();
        let _ = writeln!(out, "[binary] using {bin_str}");
        Launch::binary(&bin_str)
    };
    register_clients(&home, &launch, target, dry_run, &mut out);
    Ok(out)
}

/// Removes `haluz` from detected or targeted AI clients and deletes `~/.local/bin/haluz` if present.
pub fn run_uninstall(target: &TargetFilter, dry_run: bool) -> Result<String, String> {
    let home = home_dir()?;
    let mut out = String::new();
    let mut claude_touched = false;

    for spec in client_specs(&home) {
        if !matches_target(&spec, target, true) {
            continue;
        }
        if spec.id == "claude-code" {
            claude_touched = true;
        }

        let mut paths = vec![spec.config_path];
        paths.extend(spec.extra_uninstall_paths);
        let mut any_exists = false;

        for cfg_path in paths {
            if !cfg_path.exists() {
                continue;
            }
            any_exists = true;
            let res = match &spec.format {
                ClientFormat::Json { top_key, jsonc, .. } => {
                    remove_json_entry(&cfg_path, top_key, *jsonc, dry_run)
                }
                ClientFormat::CodexToml => remove_codex_toml_section(&cfg_path, dry_run),
            };
            match res {
                Ok(changed) => {
                    let tag = if !changed {
                        "not present"
                    } else if dry_run {
                        "dry-run remove"
                    } else {
                        "removed"
                    };
                    let _ = writeln!(out, "[{tag}] {}: {}", spec.name, cfg_path.display());
                }
                Err(e) => {
                    let _ = writeln!(out, "[error] {}: {}: {e}", spec.name, cfg_path.display());
                }
            }
        }

        if !any_exists {
            let _ = writeln!(out, "[skipped] {}: config not found", spec.name);
        }
    }

    if claude_touched {
        let settings_path = home.join(rel(".claude/settings.json"));
        if settings_path.exists() {
            match update_claude_permissions(&settings_path, false, dry_run) {
                Ok(true) => {
                    let tag = if dry_run { "dry-run remove" } else { "removed" };
                    let _ = writeln!(
                        out,
                        "[{tag}] Claude Code permission ({CLAUDE_PERMISSION}): {}",
                        settings_path.display()
                    );
                }
                Ok(false) => {}
                Err(e) => {
                    let _ = writeln!(
                        out,
                        "[error] Claude Code permission: {}: {e}",
                        settings_path.display()
                    );
                }
            }
        }
    }

    if matches!(target, TargetFilter::Auto | TargetFilter::All) {
        let target_bin = installed_bin_path(&home);
        if !dry_run {
            remove_parked_binaries(&target_bin);
        }
        if target_bin.exists() {
            if dry_run {
                let _ = writeln!(out, "[dry-run] would remove {}", target_bin.display());
            } else if fs::remove_file(&target_bin).is_ok() {
                let _ = writeln!(out, "[removed] {}", target_bin.display());
            } else {
                // Still running (Windows lock): park it so client configs stay consistently removed.
                let old = park_binary(&target_bin)
                    .map_err(|e| format!("{e} (close AI clients running it and retry)"))?;
                let _ = writeln!(
                    out,
                    "[removed] {} (in use; delete `{}` after closing AI clients)",
                    target_bin.display(),
                    old.display()
                );
            }
        }
    }

    Ok(out)
}

/// Prints ready-to-paste config snippets for the requested client target (`all`, `copilot`, or ID).
pub fn run_print_config(
    target_arg: &str,
    bin_override: Option<&Path>,
    npx: bool,
) -> Result<String, String> {
    let filter = parse_target_filter(target_arg)?;
    let home = home_dir()?;
    let launch = match bin_override {
        None if npx => Launch::npx(),
        Some(p) => Launch::binary(&resolve_source_haluz(Some(p))?.to_string_lossy()),
        None => Launch::binary(
            &resolve_source_haluz(None)
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_else(|_| bin_filename().to_string()),
        ),
    };

    let mut out = String::new();
    for spec in client_specs(&home) {
        if !matches_target(&spec, &filter, false) {
            continue;
        }
        if !out.is_empty() {
            out.push('\n');
        }
        let _ = writeln!(out, "# {} ({})", spec.name, spec.config_path.display());
        match &spec.format {
            ClientFormat::Json {
                top_key,
                build_entry,
                ..
            } => {
                let entry = build_entry(&launch);
                let snippet = json!({ *top_key: { "haluz": entry } });
                let pretty = serde_json::to_string_pretty(&snippet)
                    .map_err(|e| format!("JSON serialize failed: {e}"))?;
                let _ = writeln!(out, "{pretty}");
            }
            ClientFormat::CodexToml => {
                let _ = write!(out, "{}", format_codex_toml_section(&launch));
            }
        }
    }
    Ok(out)
}

fn matches_target(spec: &ClientSpec, filter: &TargetFilter, for_uninstall: bool) -> bool {
    match filter {
        TargetFilter::Auto | TargetFilter::All => for_uninstall || spec.platform_supported,
        TargetFilter::Specific { ids, strict_ids } => {
            if !ids.contains(&spec.id) {
                return false;
            }
            for_uninstall || spec.platform_supported || strict_ids.contains(&spec.id)
        }
    }
}

fn register_clients(
    home: &Path,
    launch: &Launch,
    target: &TargetFilter,
    dry_run: bool,
    out: &mut String,
) {
    let explicit = !matches!(target, TargetFilter::Auto);

    for spec in client_specs(home) {
        if !matches_target(&spec, target, false) {
            if let TargetFilter::Specific { ids, .. } = target
                && ids.contains(&spec.id)
                && !spec.platform_supported
            {
                let _ = writeln!(out, "[skipped] {}: not supported on this OS", spec.name);
            }
            continue;
        }

        if !explicit {
            let detected =
                spec.config_path.exists() || spec.detect_paths.iter().any(|p| p.exists());
            if !detected {
                let _ = writeln!(out, "[skipped] {}: not detected", spec.name);
                continue;
            }
        }

        let res = match &spec.format {
            ClientFormat::Json {
                top_key,
                jsonc,
                build_entry,
            } => {
                let entry = build_entry(launch);
                upsert_json_entry(&spec.config_path, top_key, entry, *jsonc, dry_run)
            }
            ClientFormat::CodexToml => {
                upsert_codex_toml_section(&spec.config_path, launch, dry_run)
            }
        };

        match res {
            Ok(existed) => {
                let tag = if dry_run {
                    "dry-run"
                } else if existed {
                    "updated"
                } else {
                    "installed"
                };
                let _ = writeln!(out, "[{tag}] {}: {}", spec.name, spec.config_path.display());

                if spec.id == "claude-code" {
                    let settings_path = home.join(rel(".claude/settings.json"));
                    match update_claude_permissions(&settings_path, true, dry_run) {
                        Ok(changed) => {
                            let perm_tag = if dry_run {
                                "dry-run"
                            } else if changed {
                                "allowed"
                            } else {
                                "already allowed"
                            };
                            let _ = writeln!(
                                out,
                                "[{perm_tag}] Claude Code permission ({CLAUDE_PERMISSION}): {}",
                                settings_path.display()
                            );
                        }
                        Err(e) => {
                            let _ = writeln!(
                                out,
                                "[error] Claude Code permission: {}: {e}",
                                settings_path.display()
                            );
                        }
                    }
                }
            }
            Err(e) => {
                let _ = writeln!(
                    out,
                    "[error] {}: {}: {e}",
                    spec.name,
                    spec.config_path.display()
                );
            }
        }
    }
}

fn update_claude_permissions(path: &Path, allow: bool, dry_run: bool) -> Result<bool, String> {
    if !allow && !path.exists() {
        return Ok(false);
    }
    let mut root = read_json_value(path, false)?;
    let obj = root
        .as_object_mut()
        .ok_or_else(|| format!("expected JSON object at root of `{}`", path.display()))?;

    if allow {
        let perms = obj
            .entry("permissions".to_string())
            .or_insert_with(|| Value::Object(Map::new()));
        let perms_obj = perms.as_object_mut().ok_or_else(|| {
            format!(
                "expected `permissions` to be a JSON object in `{}`",
                path.display()
            )
        })?;
        let rules = perms_obj
            .entry("allow".to_string())
            .or_insert_with(|| Value::Array(Vec::new()));
        let rules_arr = rules.as_array_mut().ok_or_else(|| {
            format!(
                "expected `permissions.allow` to be a JSON array in `{}`",
                path.display()
            )
        })?;
        if rules_arr
            .iter()
            .any(|v| v.as_str() == Some(CLAUDE_PERMISSION))
        {
            return Ok(false);
        }
        rules_arr.push(Value::String(CLAUDE_PERMISSION.to_string()));
        if !dry_run {
            write_json_pretty_atomic(path, &root)?;
        }
        Ok(true)
    } else {
        let Some(perms) = obj.get_mut("permissions").and_then(|v| v.as_object_mut()) else {
            return Ok(false);
        };
        let Some(rules_arr) = perms.get_mut("allow").and_then(|a| a.as_array_mut()) else {
            return Ok(false);
        };
        let before = rules_arr.len();
        rules_arr.retain(|v| v.as_str() != Some(CLAUDE_PERMISSION));
        let changed = rules_arr.len() != before;
        if rules_arr.is_empty() {
            perms.remove("allow");
        }
        if perms.is_empty() {
            obj.remove("permissions");
        }
        if changed && !dry_run {
            write_or_remove_json(path, &root)?;
        }
        Ok(changed)
    }
}

fn copy_binary_atomic(src: &Path, dst: &Path) -> Result<(), String> {
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create `{}`: {e}", parent.display()))?;
    }
    let tmp = PathBuf::from(format!("{}.tmp.{}", dst.display(), std::process::id()));
    fs::copy(src, &tmp).map_err(|e| format!("failed to copy binary: {e}"))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o755))
            .map_err(|e| format!("failed to chmod binary: {e}"))?;
    }
    #[cfg(windows)]
    if dst
        .file_name()
        .is_some_and(|n| n.eq_ignore_ascii_case("haluz.exe"))
    {
        let icacls = haluz::sandbox::windows_system32_dir()?.join("icacls.exe");
        let out = std::process::Command::new(&icacls)
            .arg(&tmp)
            .args(["/grant", "*S-1-15-2-1:RX"])
            .output()
            .map_err(|e| {
                format!(
                    "failed to run `{}` on `{}`: {e}",
                    icacls.display(),
                    tmp.display()
                )
            })?;
        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            return Err(format!("icacls failed for `{}`: {stderr}", tmp.display()));
        }
    }
    // The parked copy keeps serving a running client until it restarts.
    let parked = if cfg!(windows) && dst.exists() {
        Some(park_binary(dst)?)
    } else {
        None
    };
    if let Err(e) = rename_with_retry(&tmp, dst) {
        if let Some(old) = &parked {
            let _ = rename_with_retry(old, dst);
        }
        let _ = fs::remove_file(&tmp);
        return Err(format!("failed to place `{}`: {e}", dst.display()));
    }
    remove_parked_binaries(dst);
    Ok(())
}

/// Retries `fs::rename` briefly on Windows `ERROR_SHARING_VIOLATION` (32), which Defender or a
/// just-spawned AppContainer launch can trigger on a freshly written executable.
fn rename_with_retry(from: &Path, to: &Path) -> std::io::Result<()> {
    const RETRIES: usize = 20;
    const DELAY_MS: u64 = 50;
    let mut attempt = 0;
    loop {
        match fs::rename(from, to) {
            Ok(()) => return Ok(()),
            Err(e) if cfg!(windows) && e.raw_os_error() == Some(32) && attempt < RETRIES => {
                attempt += 1;
                std::thread::sleep(std::time::Duration::from_millis(DELAY_MS));
            }
            Err(e) => return Err(e),
        }
    }
}

/// Renames `bin` to a unique `<name>.old.<pid>.<nanos>` beside it. Windows cannot overwrite or
/// delete a running exe (an AI client may hold haluz open) but can rename it.
fn park_binary(bin: &Path) -> Result<PathBuf, String> {
    remove_parked_binaries(bin);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or_default();
    let old = PathBuf::from(format!(
        "{}.old.{}.{nanos}",
        bin.display(),
        std::process::id()
    ));
    rename_with_retry(bin, &old)
        .map_err(|e| format!("failed to move aside `{}`: {e}", bin.display()))?;
    Ok(old)
}

/// Best effort: a parked copy that is still running stays until the next install/uninstall.
fn remove_parked_binaries(bin: &Path) {
    let (Some(dir), Some(name)) = (bin.parent(), bin.file_name()) else {
        return;
    };
    let prefix = format!("{}.old.", name.to_string_lossy());
    for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
        if entry.file_name().to_string_lossy().starts_with(&prefix) {
            let _ = fs::remove_file(entry.path());
        }
    }
}

fn write_file_atomic(path: &Path, content: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create `{}`: {e}", parent.display()))?;
    }
    let tmp = PathBuf::from(format!(
        "{}.haluz.tmp.{}",
        path.display(),
        std::process::id()
    ));
    fs::write(&tmp, content).map_err(|e| format!("failed to write `{}`: {e}", tmp.display()))?;
    rename_with_retry(&tmp, path)
        .map_err(|e| format!("failed to update `{}`: {e}", path.display()))?;
    Ok(())
}

fn write_json_pretty_atomic(path: &Path, root: &Value) -> Result<(), String> {
    let mut pretty =
        serde_json::to_string_pretty(root).map_err(|e| format!("JSON serialize failed: {e}"))?;
    pretty.push('\n');
    write_file_atomic(path, &pretty)
}

/// Uninstall leaves no empty skeleton behind: a config with nothing left (typically one that setup
/// created) is deleted instead of rewritten.
fn write_or_remove_json(path: &Path, root: &Value) -> Result<(), String> {
    if root.as_object().is_some_and(Map::is_empty) {
        fs::remove_file(path).map_err(|e| format!("failed to remove `{}`: {e}", path.display()))
    } else {
        write_json_pretty_atomic(path, root)
    }
}

fn strip_jsonc(input: &str) -> String {
    // Pass 1: strip `//` and `/* */` comments outside string literals, preserving newlines.
    let mut no_comments = String::with_capacity(input.len());
    let mut chars = input.chars().peekable();
    let mut in_str = false;
    let mut escaped = false;

    while let Some(ch) = chars.next() {
        if in_str {
            no_comments.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }

        if ch == '"' {
            in_str = true;
            no_comments.push(ch);
        } else if ch == '/' && chars.peek() == Some(&'/') {
            chars.next();
            for next in chars.by_ref() {
                if next == '\n' {
                    no_comments.push('\n');
                    break;
                }
            }
        } else if ch == '/' && chars.peek() == Some(&'*') {
            chars.next();
            while let Some(next) = chars.next() {
                if next == '\n' {
                    no_comments.push('\n');
                } else if next == '*' && chars.peek() == Some(&'/') {
                    chars.next();
                    break;
                }
            }
        } else {
            no_comments.push(ch);
        }
    }

    // Pass 2: strip trailing commas before `}` or `]` outside string literals.
    let mut out = String::with_capacity(no_comments.len());
    let mut chars = no_comments.chars().peekable();
    in_str = false;
    escaped = false;

    while let Some(ch) = chars.next() {
        if in_str {
            out.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }

        if ch == '"' {
            in_str = true;
            out.push(ch);
        } else if ch == ',' {
            let mut lookahead = chars.clone();
            let mut next_sig = None;
            for la in lookahead.by_ref() {
                if !la.is_ascii_whitespace() {
                    next_sig = Some(la);
                    break;
                }
            }
            if !matches!(next_sig, Some('}' | ']')) {
                out.push(',');
            }
        } else {
            out.push(ch);
        }
    }

    out
}

fn read_json_value(path: &Path, jsonc: bool) -> Result<Value, String> {
    if !path.exists() {
        return Ok(Value::Object(Map::new()));
    }
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    let stripped = if jsonc { strip_jsonc(&raw) } else { raw };
    if stripped.trim().is_empty() {
        return Ok(Value::Object(Map::new()));
    }
    serde_json::from_str::<Value>(&stripped)
        .map_err(|e| format!("invalid JSON in `{}`: {e}", path.display()))
}

fn upsert_json_entry(
    path: &Path,
    top_key: &str,
    entry: Value,
    jsonc: bool,
    dry_run: bool,
) -> Result<bool, String> {
    let mut root = read_json_value(path, jsonc)?;
    let obj = root
        .as_object_mut()
        .ok_or_else(|| format!("expected JSON object at root of `{}`", path.display()))?;
    let servers = obj
        .entry(top_key.to_string())
        .or_insert_with(|| Value::Object(Map::new()));
    let servers_obj = servers.as_object_mut().ok_or_else(|| {
        format!(
            "expected `{top_key}` to be a JSON object in `{}`",
            path.display()
        )
    })?;
    let existed = servers_obj.contains_key("haluz");
    servers_obj.insert("haluz".to_string(), entry);

    if !dry_run {
        write_json_pretty_atomic(path, &root)?;
    }
    Ok(existed)
}

fn remove_json_entry(
    path: &Path,
    top_key: &str,
    jsonc: bool,
    dry_run: bool,
) -> Result<bool, String> {
    let mut root = read_json_value(path, jsonc)?;
    let Some(obj) = root.as_object_mut() else {
        return Ok(false);
    };
    let Some(servers) = obj.get_mut(top_key).and_then(|v| v.as_object_mut()) else {
        return Ok(false);
    };
    let removed = servers.remove("haluz").is_some();
    if servers.is_empty() {
        obj.remove(top_key);
    }
    if removed && !dry_run {
        write_or_remove_json(path, &root)?;
    }
    Ok(removed)
}

fn format_codex_toml_section(launch: &Launch) -> String {
    let quote = |s: &str| format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""));
    let args: Vec<String> = launch.args.iter().map(|a| quote(a)).collect();
    format!(
        "[mcp_servers.haluz]\ncommand = {}\nargs = [{}]\n",
        quote(&launch.command),
        args.join(", ")
    )
}

fn upsert_codex_toml_section(path: &Path, launch: &Launch, dry_run: bool) -> Result<bool, String> {
    let existing = if path.exists() {
        fs::read_to_string(path).map_err(|e| format!("failed to read `{}`: {e}", path.display()))?
    } else {
        String::new()
    };

    let (stripped, existed) = strip_toml_section(&existing, "[mcp_servers.haluz]");
    let mut updated = stripped;
    if !updated.is_empty() && !updated.ends_with('\n') {
        updated.push('\n');
    }
    if !updated.is_empty() && !updated.ends_with("\n\n") {
        updated.push('\n');
    }
    updated.push_str(&format_codex_toml_section(launch));

    if !dry_run {
        write_file_atomic(path, &updated)?;
    }
    Ok(existed)
}

fn remove_codex_toml_section(path: &Path, dry_run: bool) -> Result<bool, String> {
    let existing = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    let (updated, existed) = strip_toml_section(&existing, "[mcp_servers.haluz]");
    if existed && !dry_run {
        if updated.trim().is_empty() {
            fs::remove_file(path)
                .map_err(|e| format!("failed to remove `{}`: {e}", path.display()))?;
        } else {
            write_file_atomic(path, &updated)?;
        }
    }
    Ok(existed)
}

fn strip_toml_section(content: &str, header: &str) -> (String, bool) {
    let mut out = String::with_capacity(content.len());
    let mut skipping = false;
    let mut found = false;

    for line in content.lines() {
        let trimmed = line.trim();
        if trimmed == header {
            skipping = true;
            found = true;
            continue;
        }
        if skipping && trimmed.starts_with('[') && trimmed.ends_with(']') {
            skipping = false;
        }
        if !skipping {
            out.push_str(line);
            out.push('\n');
        }
    }

    while out.ends_with("\n\n\n") {
        out.pop();
    }
    (out, found)
}
