mod install;

use std::env;
use std::path::PathBuf;
use std::process;

use haluz::sandbox::enter_installer_sandbox;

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

    let dry_run = args.iter().any(|a| a == "--dry-run");
    let mut bin_override: Option<PathBuf> = None;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--bin" {
            i += 1;
            if let Some(p) = args.get(i) {
                bin_override = Some(PathBuf::from(p));
            } else {
                eprintln!("error: --bin requires a path");
                process::exit(2);
            }
        }
        i += 1;
    }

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

    let res = match args[0].as_str() {
        "install" => install::run_install(bin_override.as_deref(), dry_run),
        "setup" => install::run_setup(bin_override.as_deref(), dry_run),
        "uninstall" => install::run_uninstall(dry_run),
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
           haluz-setup install [--bin <PATH>] [--dry-run]   Copy haluz to ~/.local/bin & register AI clients\n  \
           haluz-setup setup   [--bin <PATH>] [--dry-run]   Register haluz path in AI clients without copying\n  \
           haluz-setup uninstall [--dry-run]                Remove haluz from AI clients & ~/.local/bin",
        env!("CARGO_PKG_VERSION")
    );
}
