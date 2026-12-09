use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::{Map, Value, json};

enum ClientFormat {
    Json {
        top_key: &'static str,
        build_entry: fn(&str) -> Value,
    },
    CodexToml,
}

struct ClientSpec {
    name: &'static str,
    config_rel: &'static str,
    detect_rel: &'static str,
    format: ClientFormat,
}

fn build_std_stdio_entry(bin: &str) -> Value {
    json!({
        "command": bin,
        "args": ["mcp"]
    })
}

fn build_claude_code_entry(bin: &str) -> Value {
    json!({
        "type": "stdio",
        "command": bin,
        "args": ["mcp"]
    })
}

fn build_opencode_entry(bin: &str) -> Value {
    json!({
        "type": "local",
        "command": [bin, "mcp"],
        "enabled": true
    })
}

fn build_zed_entry(bin: &str) -> Value {
    json!({
        "command": {
            "path": bin,
            "args": ["mcp"]
        }
    })
}

fn client_specs() -> Vec<ClientSpec> {
    let claude_desktop_rel = if cfg!(target_os = "macos") {
        "Library/Application Support/Claude/claude_desktop_config.json"
    } else if cfg!(windows) {
        "AppData/Roaming/Claude/claude_desktop_config.json"
    } else {
        ".config/Claude/claude_desktop_config.json"
    };
    let claude_desktop_detect = if cfg!(target_os = "macos") {
        "Library/Application Support/Claude"
    } else if cfg!(windows) {
        "AppData/Roaming/Claude"
    } else {
        ".config/Claude"
    };

    vec![
        ClientSpec {
            name: "Claude Code",
            config_rel: ".claude.json",
            detect_rel: ".claude",
            format: ClientFormat::Json {
                top_key: "mcpServers",
                build_entry: build_claude_code_entry,
            },
        },
        ClientSpec {
            name: "Claude Desktop",
            config_rel: claude_desktop_rel,
            detect_rel: claude_desktop_detect,
            format: ClientFormat::Json {
                top_key: "mcpServers",
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            name: "Cursor",
            config_rel: ".cursor/mcp.json",
            detect_rel: ".cursor",
            format: ClientFormat::Json {
                top_key: "mcpServers",
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            name: "Windsurf",
            config_rel: ".codeium/windsurf/mcp_config.json",
            detect_rel: ".codeium/windsurf",
            format: ClientFormat::Json {
                top_key: "mcpServers",
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            name: "Gemini CLI",
            config_rel: ".gemini/settings.json",
            detect_rel: ".gemini",
            format: ClientFormat::Json {
                top_key: "mcpServers",
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            name: "Antigravity",
            config_rel: ".gemini/antigravity/mcp_config.json",
            detect_rel: ".gemini/antigravity",
            format: ClientFormat::Json {
                top_key: "mcpServers",
                build_entry: build_std_stdio_entry,
            },
        },
        ClientSpec {
            name: "OpenCode",
            config_rel: ".config/opencode/opencode.json",
            detect_rel: ".config/opencode",
            format: ClientFormat::Json {
                top_key: "mcp",
                build_entry: build_opencode_entry,
            },
        },
        ClientSpec {
            name: "Codex CLI",
            config_rel: ".codex/config.toml",
            detect_rel: ".codex",
            format: ClientFormat::CodexToml,
        },
        ClientSpec {
            name: "Zed",
            config_rel: ".config/zed/settings.json",
            detect_rel: ".config/zed/settings.json",
            format: ClientFormat::Json {
                top_key: "context_servers",
                build_entry: build_zed_entry,
            },
        },
    ]
}

pub fn home_dir() -> Result<PathBuf, String> {
    env::var_os("HOME")
        .or_else(|| env::var_os("USERPROFILE"))
        .map(PathBuf::from)
        .ok_or_else(|| "HOME / USERPROFILE environment variable is not set".to_string())
}

fn bin_filename() -> &'static str {
    if cfg!(windows) { "haluz.exe" } else { "haluz" }
}

fn installed_bin_path(home: &Path) -> PathBuf {
    home.join(".local/bin").join(bin_filename())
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

/// Copies the `haluz` binary to `~/.local/bin/haluz` and registers it in all detected AI clients.
pub fn run_install(bin_override: Option<&Path>, dry_run: bool) -> Result<String, String> {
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

    let bin_str = target_bin.to_string_lossy().into_owned();
    register_clients(&home, &bin_str, dry_run, &mut out)?;
    Ok(out)
}

/// Registers the `haluz` binary path directly in all detected AI clients without copying.
pub fn run_setup(bin_override: Option<&Path>, dry_run: bool) -> Result<String, String> {
    let home = home_dir()?;
    let source_bin = resolve_source_haluz(bin_override)?;
    let bin_str = source_bin.to_string_lossy().into_owned();
    let mut out = String::new();
    let _ = writeln!(out, "[binary] using {bin_str}");
    register_clients(&home, &bin_str, dry_run, &mut out)?;
    Ok(out)
}

/// Removes `haluz` from all detected AI clients and deletes `~/.local/bin/haluz` if present.
pub fn run_uninstall(dry_run: bool) -> Result<String, String> {
    let home = home_dir()?;
    let mut out = String::new();

    for spec in client_specs() {
        let cfg_path = home.join(spec.config_rel);
        if !cfg_path.exists() {
            let _ = writeln!(out, "[skipped] {}: config not found", spec.name);
            continue;
        }
        let changed = match &spec.format {
            ClientFormat::Json { top_key, .. } => remove_json_entry(&cfg_path, top_key, dry_run)?,
            ClientFormat::CodexToml => remove_codex_toml_section(&cfg_path, dry_run)?,
        };
        let tag = if !changed {
            "not present"
        } else if dry_run {
            "dry-run remove"
        } else {
            "removed"
        };
        let _ = writeln!(out, "[{tag}] {}: {}", spec.name, cfg_path.display());
    }

    let target_bin = installed_bin_path(&home);
    if target_bin.exists() {
        if dry_run {
            let _ = writeln!(out, "[dry-run] would remove {}", target_bin.display());
        } else {
            fs::remove_file(&target_bin)
                .map_err(|e| format!("failed to remove `{}`: {e}", target_bin.display()))?;
            let _ = writeln!(out, "[removed] {}", target_bin.display());
        }
    }

    Ok(out)
}

fn register_clients(
    home: &Path,
    bin_path: &str,
    dry_run: bool,
    out: &mut String,
) -> Result<(), String> {
    for spec in client_specs() {
        let cfg_path = home.join(spec.config_rel);
        let detect_path = home.join(spec.detect_rel);
        if !cfg_path.exists() && !detect_path.exists() {
            let _ = writeln!(out, "[skipped] {}: not detected", spec.name);
            continue;
        }
        match &spec.format {
            ClientFormat::Json {
                top_key,
                build_entry,
            } => {
                let entry = build_entry(bin_path);
                let existed = upsert_json_entry(&cfg_path, top_key, entry, dry_run)?;
                let tag = if dry_run {
                    "dry-run"
                } else if existed {
                    "updated"
                } else {
                    "installed"
                };
                let _ = writeln!(out, "[{tag}] {}: {}", spec.name, cfg_path.display());
            }
            ClientFormat::CodexToml => {
                let existed = upsert_codex_toml_section(&cfg_path, bin_path, dry_run)?;
                let tag = if dry_run {
                    "dry-run"
                } else if existed {
                    "updated"
                } else {
                    "installed"
                };
                let _ = writeln!(out, "[{tag}] {}: {}", spec.name, cfg_path.display());
            }
        }
    }
    Ok(())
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
    fs::rename(&tmp, dst).map_err(|e| format!("failed to place `{}`: {e}", dst.display()))?;
    Ok(())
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
    fs::rename(&tmp, path).map_err(|e| format!("failed to update `{}`: {e}", path.display()))?;
    Ok(())
}

fn upsert_json_entry(
    path: &Path,
    top_key: &str,
    entry: Value,
    dry_run: bool,
) -> Result<bool, String> {
    let mut root = if path.exists() {
        let raw = fs::read_to_string(path)
            .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
        if raw.trim().is_empty() {
            Value::Object(Map::new())
        } else {
            serde_json::from_str::<Value>(&raw)
                .map_err(|e| format!("invalid JSON in `{}`: {e}", path.display()))?
        }
    } else {
        Value::Object(Map::new())
    };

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
        let mut pretty = serde_json::to_string_pretty(&root)
            .map_err(|e| format!("JSON serialize failed: {e}"))?;
        pretty.push('\n');
        write_file_atomic(path, &pretty)?;
    }
    Ok(existed)
}

fn remove_json_entry(path: &Path, top_key: &str, dry_run: bool) -> Result<bool, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    if raw.trim().is_empty() {
        return Ok(false);
    }
    let mut root: Value = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid JSON in `{}`: {e}", path.display()))?;
    let Some(obj) = root.as_object_mut() else {
        return Ok(false);
    };
    let Some(servers) = obj.get_mut(top_key).and_then(|v| v.as_object_mut()) else {
        return Ok(false);
    };
    let removed = servers.remove("haluz").is_some();
    if removed && !dry_run {
        let mut pretty = serde_json::to_string_pretty(&root)
            .map_err(|e| format!("JSON serialize failed: {e}"))?;
        pretty.push('\n');
        write_file_atomic(path, &pretty)?;
    }
    Ok(removed)
}

fn upsert_codex_toml_section(path: &Path, bin_path: &str, dry_run: bool) -> Result<bool, String> {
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
    let escaped_bin = bin_path.replace('\\', "\\\\").replace('"', "\\\"");
    let _ = writeln!(
        updated,
        "[mcp_servers.haluz]\ncommand = \"{escaped_bin}\"\nargs = [\"mcp\"]"
    );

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
        write_file_atomic(path, &updated)?;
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
