mod install;

use std::env;
use std::path::PathBuf;
use std::process;

use haluz::sandbox::{enter_installer_sandbox, enter_readonly_sandbox};

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "--help" || a == "-h") {
        print_help();
        return;
    }
    if args.iter().any(|a| a == "--version" || a == "-V") {
        println!("haluz-setup {}", env!("CARGO_PKG_VERSION"));
        return;
    }

    let cmd = args[0].as_str();
    let dry_run = args.iter().any(|a| a == "--dry-run");
    let mut bin_override: Option<PathBuf> = None;
    let mut target_spec: Option<String> = None;
    let mut positional: Vec<String> = Vec::new();

    let mut i = 1;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--dry-run" {
            i += 1;
            continue;
        }
        if arg == "--bin" {
            i += 1;
            if let Some(p) = args.get(i) {
                bin_override = Some(PathBuf::from(p));
            } else {
                eprintln!("error: --bin requires a path");
                process::exit(2);
            }
        } else if let Some(val) = arg.strip_prefix("--bin=") {
            bin_override = Some(PathBuf::from(val));
        } else if arg == "--target" {
            i += 1;
            if let Some(t) = args.get(i) {
                target_spec = Some(t.clone());
            } else {
                eprintln!("error: --target requires a value");
                process::exit(2);
            }
        } else if let Some(val) = arg.strip_prefix("--target=") {
            target_spec = Some(val.to_string());
        } else if arg.starts_with('-') {
            eprintln!("error: unknown flag `{arg}`");
            print_help();
            process::exit(2);
        } else {
            positional.push(arg.to_string());
        }
        i += 1;
    }

    if cmd == "print-config" {
        if let Err(e) = enter_readonly_sandbox(None) {
            eprintln!("error: {e}");
            process::exit(1);
        }
        let target = target_spec
            .as_deref()
            .or_else(|| positional.first().map(String::as_str))
            .unwrap_or("all");
        match install::run_print_config(target, bin_override.as_deref()) {
            Ok(out) => print!("{out}"),
            Err(e) => {
                eprintln!("error: {e}");
                process::exit(1);
            }
        }
        return;
    }

    let filter = match install::parse_target_filter(target_spec.as_deref().unwrap_or("auto")) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("error: {e}");
            process::exit(2);
        }
    };

    let home = match install::home_dir() {
        Ok(h) => h,
        Err(e) => {
            eprintln!("error: {e}");
            process::exit(1);
        }
    };
    if let Err(e) = enter_installer_sandbox(&home) {
        eprintln!("error: {e}");
        process::exit(1);
    }

    let res = match cmd {
        "install" => install::run_install(bin_override.as_deref(), &filter, dry_run),
        "setup" => install::run_setup(bin_override.as_deref(), &filter, dry_run),
        "uninstall" => install::run_uninstall(&filter, dry_run),
        other => {
            eprintln!("error: unknown command `{other}`");
            print_help();
            process::exit(2);
        }
    };

    match res {
        Ok(out) => print!("{out}"),
        Err(e) => {
            eprintln!("error: {e}");
            process::exit(1);
        }
    }
}

fn print_help() {
    eprintln!(
        "haluz-setup {} — sandboxed installer for haluz (no-network, no-exec, path-whitelisted)\n\
         Usage:\n  \
           haluz-setup install [--bin <PATH>] [--target <LIST>] [--dry-run]   Copy haluz to ~/.local/bin & register AI clients\n  \
           haluz-setup setup   [--bin <PATH>] [--target <LIST>] [--dry-run]   Register haluz path in AI clients without copying\n  \
           haluz-setup uninstall [--target <LIST>] [--dry-run]                Remove haluz from AI clients & ~/.local/bin\n  \
           haluz-setup print-config [<TARGET>] [--bin <PATH>]                 Print config snippet for a client\n\n\
         Targets (--target): auto (default), all, copilot (all GitHub Copilot variants), or comma-separated:\n  \
           claude-code, claude-desktop, vscode, vscode-insiders, copilot-cli, copilot-jetbrains,\n  \
           visual-studio, opencode, cursor, windsurf, gemini, antigravity, antigravity-legacy,\n  \
           codex, zed, junie, jetbrains-air, kiro",
        env!("CARGO_PKG_VERSION")
    );
}
