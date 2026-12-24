use std::env;
use std::io::{self, BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::process;
use std::sync::atomic::Ordering;
use std::sync::{Mutex, mpsc};
use std::thread;

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use haluz::impact::{
    DEFAULT_DEPTH, ImpactRequest, ImpactResult, MAX_DEPTH, MAX_DIFF_BYTES,
    analyze_impact_with_ceiling, decode_diff_bytes, diff_inputs, focus_inputs, is_impact_query,
    parse_impact_query, read_diff_file, run_impact_query,
};
use haluz::resolve::{
    CODE_EXPLORE_USAGE_HINT, DEFAULT_MAX_RESULTS, ExploreRequest, ExploreResult,
    explore_structured_with_ceiling,
};
use haluz::sandbox::{
    bootstrap_windows_appcontainer, enter_readonly_sandbox, run_sandbox_self_check,
    validate_path_within_root,
};
use haluz::search::CANCELLED;
use haluz::vfs;

#[derive(Deserialize)]
struct JsonRpcRequest {
    #[allow(dead_code)]
    jsonrpc: Option<String>,
    id: Option<Value>,
    method: String,
    #[serde(default)]
    params: Value,
}

#[derive(Deserialize)]
struct CodeExploreArgs {
    query: String,
    path: Option<String>,
    max_results: Option<usize>,
    include_source: Option<bool>,
    include_calls: Option<bool>,
}

#[derive(Deserialize)]
struct NdjsonRequest {
    id: Option<Value>,
    /// A unified diff to run the impact analysis on, as `impact --diff -` reads from stdin.
    diff: Option<String>,
    #[serde(flatten)]
    explore: CodeExploreArgs,
}

/// Windows gives the main thread 1 MiB of stack, which deeply nested expressions can use up; a
/// thread gets as much as the other systems' main thread has.
#[cfg(windows)]
fn main() {
    const STACK_BYTES: usize = 8 << 20;
    let run = thread::Builder::new().stack_size(STACK_BYTES).spawn(run);
    if run.map_or(true, |t| t.join().is_err()) {
        process::exit(101);
    }
}

#[cfg(not(windows))]
fn main() {
    run();
}

fn run() {
    let args = take_excludes(env::args().skip(1).collect());

    match args.first().map(String::as_str) {
        Some("--version" | "-V") => {
            print_out(concat!("haluz ", env!("CARGO_PKG_VERSION"), "\n"));
            return;
        }
        Some("--help" | "-h") => {
            print_help();
            return;
        }
        _ => {}
    }

    let is_sandbox_check = matches!(
        args.first().map(String::as_str),
        Some("sandbox-check" | "--check-sandbox")
    );
    let is_impact_cli = matches!(args.first().map(String::as_str), Some("impact"));
    let is_cli_query = !is_sandbox_check
        && !is_impact_cli
        && !matches!(args.first().map(String::as_str), Some("json"))
        && args.iter().any(|a| a == "--query" || a == "-q");

    if !is_sandbox_check
        && !is_cli_query
        && !is_impact_cli
        && args.iter().any(|a| a == "--help" || a == "-h")
    {
        print_help();
        return;
    }

    let raw_locked_root = if is_sandbox_check || is_cli_query || is_impact_cli {
        None
    } else {
        extract_raw_root_arg(&args)
    };
    let bootstrap = bootstrap_windows_appcontainer(raw_locked_root.as_deref());
    if is_sandbox_check {
        fail_on_err(bootstrap);
    } else {
        warn_on_err(bootstrap);
    }

    if is_sandbox_check {
        let out = fail_on_err(run_sandbox_self_check());
        print_out(&out);
        return;
    }
    if is_impact_cli {
        run_impact_cli(&args[1..]);
        return;
    }
    if is_cli_query {
        run_cli(&args);
        return;
    }
    let locked_root = parse_root_arg(&args);
    if let Some(root) = &locked_root {
        vfs::set_exclude_base(root);
    }
    if matches!(args.first().map(String::as_str), Some("json")) {
        run_ndjson_stdio(locked_root.as_deref());
        return;
    }
    run_mcp_stdio(locked_root.as_deref());
}

/// The OS sandbox is best effort when serving: an old kernel or a missing permission must not
/// take the tool down. `sandbox-check` stays strict (`fail_on_err`).
fn warn_on_err(res: Result<(), String>) {
    if let Err(e) = res {
        eprintln!("warning: running WITHOUT the OS sandbox: {e}");
    }
}

/// Prints an answer. A reader that has gone away (`haluz .. | head`) ends the run quietly;
/// `print!` would panic.
fn print_out(text: &str) {
    let mut out = io::stdout().lock();
    if let Err(e) = (out.write_all(text.as_bytes())).and_then(|()| out.flush()) {
        if e.kind() == io::ErrorKind::BrokenPipe {
            process::exit(0);
        }
        eprintln!("error: cannot write to stdout: {e}");
        process::exit(1);
    }
}

/// Prints `val` as the answer of `--json`, an error as `{"error": ..}` with exit status 1.
fn print_json(val: Result<impl Serialize, String>) {
    let text = val.and_then(|v| {
        serde_json::to_string_pretty(&v).map_err(|e| format!("JSON serialization failed: {e}"))
    });
    match text {
        Ok(s) => print_out(&(s + "\n")),
        Err(err) => {
            print_out(&format!("{}\n", json!({ "error": err })));
            process::exit(1);
        }
    }
}

fn fail_on_err<T>(res: Result<T, String>) -> T {
    match res {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: {e}");
            process::exit(1);
        }
    }
}

/// Removes every `--exclude <GLOB>` / `--exclude=<GLOB>` and installs the globs process-wide,
/// so no subcommand parser mistakes a glob for its root or an impact target.
fn take_excludes(args: Vec<String>) -> Vec<String> {
    let mut rest = Vec::with_capacity(args.len());
    let mut globs = Vec::new();
    let mut it = args.into_iter();
    while let Some(arg) = it.next() {
        if arg == "--exclude" {
            let Some(glob) = it.next() else {
                eprintln!("error: --exclude requires a glob");
                process::exit(2);
            };
            globs.push(glob);
        } else if let Some(glob) = arg.strip_prefix("--exclude=") {
            globs.push(glob.to_string());
        } else {
            rest.push(arg);
        }
    }
    if let Err(e) = vfs::set_excludes(&globs) {
        eprintln!("error: {e}");
        process::exit(2);
    }
    rest
}

fn extract_raw_root_arg(args: &[String]) -> Option<PathBuf> {
    let mut i = 0;
    let mut raw: Option<PathBuf> = None;
    while i < args.len() {
        match args[i].as_str() {
            "mcp" | "--mcp" | "json" => {}
            "--root" => {
                i += 1;
                if let Some(p) = args.get(i) {
                    raw = Some(PathBuf::from(p));
                }
            }
            other if !other.starts_with('-') && raw.is_none() => {
                raw = Some(PathBuf::from(other));
            }
            _ => {}
        }
        i += 1;
    }
    raw
}

fn parse_root_arg(args: &[String]) -> Option<PathBuf> {
    extract_raw_root_arg(args).map(|p| {
        fail_on_err(
            vfs::canonicalize(&p).map_err(|e| format!("invalid root `{}`: {e}", p.display())),
        )
    })
}

fn print_help() {
    eprintln!(
        "haluz {} — strictly read-only, sandboxed ripgrep + tree-sitter MCP server\n\
         Usage:\n  \
           haluz [mcp [<ROOT>] | --mcp]                       Start sandboxed read-only MCP server\n  \
           haluz json [<ROOT>]                                 Start sandboxed NDJSON stdin/stdout API\n  \
           haluz --query <QUERY> [--path <DIR>] [--max-results N] [--no-source] [--no-calls] [--json] [--rows]\n  \
           haluz impact [<TARGET>...] [--path <DIR>] [--depth N] [--diff <FILE|->] [--json]\n  \
           haluz sandbox-check                                 Verify kernel read-only / no-net / no-exec sandbox\n\
         Any mode but sandbox-check: --exclude <GLOB> (repeatable) skips gitignore-style matches\n\
         relative to the locked <ROOT>, else the repository root, else the searched directory,\n\
         e.g. `Generated/`, `*.Designer.cs`.\n\
         To install or configure AI clients, use the separate `haluz-setup` binary.",
        env!("CARGO_PKG_VERSION")
    );
}

fn run_cli(args: &[String]) {
    warn_on_err(enter_readonly_sandbox(None));

    let mut query: Option<String> = None;
    let mut path = vfs::current_dir();
    let mut max_results = DEFAULT_MAX_RESULTS;
    let mut include_source = true;
    let mut include_calls = true;
    let mut json_mode = false;
    let mut rows = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--query" | "-q" => {
                i += 1;
                query = args.get(i).cloned();
            }
            "--path" | "-p" => {
                i += 1;
                if let Some(p) = args.get(i) {
                    path = PathBuf::from(p);
                }
            }
            "--max-results" | "-n" => {
                i += 1;
                if let Some(n) = args.get(i).and_then(|s| s.parse().ok()) {
                    max_results = n;
                }
            }
            "--no-source" => include_source = false,
            "--no-calls" => include_calls = false,
            "--json" => json_mode = true,
            "--rows" => rows = true,
            "--format" => {
                i += 1;
                if args.get(i).is_some_and(|v| v == "json") {
                    json_mode = true;
                }
            }
            _ => {}
        }
        i += 1;
    }

    let Some(query) = query else {
        eprintln!("error: --query requires a value");
        process::exit(2);
    };
    if rows && json_mode {
        eprintln!("error: --rows and --json exclude each other");
        process::exit(2);
    }
    if rows && is_impact_query(&query) {
        eprintln!("error: --rows does not apply to impact");
        process::exit(2);
    }
    if rows && !include_calls {
        eprintln!("error: --rows and --no-calls exclude each other");
        process::exit(2);
    }

    let req = ExploreRequest {
        query,
        path,
        max_results: max_results.clamp(1, 200),
        include_source: include_source && !rows,
    };
    if is_impact_query(&req.query) {
        let res = run_impact_query(&req.query, &req.path, req.max_results, None);
        print_impact_cli_result(res, json_mode, req.include_source);
        return;
    }
    if json_mode {
        print_json(explore(&req, include_calls, None));
    } else {
        match explore(&req, include_calls, None) {
            Ok(res) if rows => {
                // stdout keeps the rows alone; a script still learns that more exist.
                let (rows, notes) = res.format_rows();
                print_out(&rows);
                // `2>&1 | head` may have closed stderr too.
                let _ = io::stderr().write_all(notes.as_bytes());
            }
            Ok(res) => print_out(&res.format_text()),
            Err(err) => {
                eprintln!("error: {err}");
                process::exit(1);
            }
        }
    }
}

fn run_impact_cli(args: &[String]) {
    warn_on_err(enter_readonly_sandbox(None));

    if args.iter().any(|a| a == "--help" || a == "-h") {
        print_help();
        return;
    }

    let mut path = vfs::current_dir();
    let mut path_given = false;
    let mut depth: Option<usize> = None;
    let mut requested_depth: Option<usize> = None;
    let mut depth_note: Option<String> = None;
    let mut max_results = DEFAULT_MAX_RESULTS;
    let mut diff_file: Option<PathBuf> = None;
    let mut include_source = true;
    let mut json_mode = false;
    let mut targets: Vec<String> = Vec::new();

    let mut parse_depth_val = |raw: &str| {
        if let Ok(d) = raw.parse::<usize>() {
            if d == 0 {
                eprintln!("error: --depth must be at least 1 (max {MAX_DEPTH})");
                process::exit(2);
            }
            if d > MAX_DEPTH {
                requested_depth = Some(d);
                depth_note = Some(format!("depth clamped from {d} to max {MAX_DEPTH}"));
            } else {
                requested_depth = None;
                depth_note = None;
            }
            depth = Some(d.min(MAX_DEPTH));
        } else {
            eprintln!("error: --depth requires an integer 1..={MAX_DEPTH}");
            process::exit(2);
        }
    };

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--path" || arg == "-p" {
            i += 1;
            if let Some(p) = args.get(i) {
                path = PathBuf::from(p);
                path_given = true;
            }
        } else if let Some(val) = arg.strip_prefix("--path=") {
            path = PathBuf::from(val);
            path_given = true;
        } else if arg == "--depth" || arg == "-d" {
            i += 1;
            let raw = args.get(i).map(String::as_str).unwrap_or("");
            parse_depth_val(raw);
        } else if let Some(val) = arg.strip_prefix("--depth=") {
            parse_depth_val(val);
        } else if arg == "--max-results" || arg == "-n" {
            i += 1;
            if let Some(n) = args.get(i).and_then(|s| s.parse().ok()) {
                max_results = n;
            }
        } else if let Some(val) = arg.strip_prefix("--max-results=") {
            if let Ok(n) = val.parse() {
                max_results = n;
            }
        } else if arg == "--diff" {
            i += 1;
            if let Some(p) = args.get(i) {
                diff_file = Some(PathBuf::from(p));
            } else {
                eprintln!("error: --diff requires a file path");
                process::exit(2);
            }
        } else if let Some(val) = arg.strip_prefix("--diff=") {
            diff_file = Some(PathBuf::from(val));
        } else if arg == "--no-source" {
            include_source = false;
        } else if arg == "--json" {
            json_mode = true;
        } else if arg == "--rows" {
            eprintln!("error: --rows does not apply to impact");
            process::exit(2);
        } else if arg == "--format" {
            i += 1;
            if args.get(i).is_some_and(|v| v == "json") {
                json_mode = true;
            }
        } else if let Some(val) = arg.strip_prefix("--format=") {
            if val == "json" {
                json_mode = true;
            }
        } else {
            targets.push(arg.to_string());
        }
        i += 1;
    }

    let max_results = max_results.clamp(1, 200);
    // The flags a hint repeats, so a pasted hint analyzes the same directory as deep.
    let cli_flags = format!(
        "{}{}",
        match path_given {
            true => format!(
                " --path {}",
                shell_quote(&path.display().to_string(), cfg!(windows))
            ),
            false => String::new(),
        },
        depth.map_or(String::new(), |d| format!(" --depth {d}"))
    );
    // Targets given with `--diff` single out its targets.
    let focus = || focus_inputs(&targets, &path);
    let res = if let Some(df) = diff_file.as_ref().filter(|d| d.as_os_str() != "-") {
        let label = df.display().to_string();
        let focus = focus();
        read_diff_file(df, &label, None)
            .and_then(|text| diff_inputs(&text, &label))
            .and_then(|(mut inputs, mut notes)| {
                inputs.extend(focus?);
                notes.extend(depth_note);
                analyze_impact_with_ceiling(
                    &ImpactRequest {
                        raw_query: format!("impact --diff {label}"),
                        inputs,
                        path: path.clone(),
                        depth: depth.unwrap_or(DEFAULT_DEPTH),
                        requested_depth,
                        max_results,
                        from_diff: true,
                        notes,
                    },
                    None,
                )
                .map(|mut r| {
                    r.focus = Some(format!(
                        "haluz impact --diff {}",
                        shell_quote(&label, cfg!(windows))
                    ));
                    r
                })
            })
    } else if diff_file.is_some() {
        // Only `--diff -` reads stdin: an implicit read blocks forever on a harness that
        // leaves stdin open.
        let mut buf = Vec::new();
        if let Err(e) = io::stdin().take(MAX_DIFF_BYTES + 1).read_to_end(&mut buf) {
            Err(format!("failed reading diff from stdin: {e}"))
        } else if buf.len() as u64 > MAX_DIFF_BYTES {
            Err("diff on stdin is too large (max 64 MB)".to_string())
        } else {
            let focus = focus();
            diff_inputs(&decode_diff_bytes(buf), "stdin").and_then(|(mut inputs, mut notes)| {
                inputs.extend(focus?);
                notes.extend(depth_note);
                analyze_impact_with_ceiling(
                    &ImpactRequest {
                        raw_query: "impact <stdin diff>".to_string(),
                        inputs,
                        path: path.clone(),
                        depth: depth.unwrap_or(DEFAULT_DEPTH),
                        requested_depth,
                        max_results,
                        from_diff: true,
                        notes,
                    },
                    None,
                )
                .map(|mut r| {
                    r.focus = Some("haluz impact --diff -".to_string());
                    r
                })
            })
        }
    } else if targets.is_empty() {
        Err("impact requires a target symbol, file:lines, --diff <FILE>, or `--diff -` for a diff on stdin"
            .to_string())
    } else {
        let raw_query = format!("impact {}", targets.join(" "));
        parse_impact_query(&raw_query, &path, None).and_then(|mut parsed| {
            let eff_req_depth = if depth.is_some() {
                requested_depth
            } else {
                parsed.requested_depth
            };
            if let Some(n) = depth_note {
                parsed.notes.push(n);
            }
            analyze_impact_with_ceiling(
                &ImpactRequest {
                    raw_query,
                    inputs: parsed.inputs,
                    path,
                    depth: depth.unwrap_or(parsed.depth),
                    requested_depth: eff_req_depth,
                    max_results,
                    from_diff: parsed.from_diff,
                    notes: parsed.notes,
                },
                None,
            )
        })
    };

    let res = res.map(|mut r| {
        r.cli = Some(cli_flags);
        r
    });
    print_impact_cli_result(res, json_mode, include_source);
}

/// `s` as one shell word: quoted unless it holds only characters no shell treats specially.
/// cmd.exe takes no single quotes, so Windows gets double ones (a path cannot hold `"`).
fn shell_quote(s: &str, windows: bool) -> String {
    let plain = |c: char| {
        c.is_ascii_alphanumeric() || "_-./:@%+=,".contains(c) || (windows && "\\~".contains(c))
    };
    match (!s.is_empty() && s.chars().all(plain), windows) {
        (true, _) => s.to_string(),
        (false, true) => format!("\"{}\"", s.replace('"', "\"\"")),
        (false, false) => format!("'{}'", s.replace('\'', "'\\''")),
    }
}

fn print_impact_cli_result(
    res: Result<ImpactResult, String>,
    json_mode: bool,
    include_source: bool,
) {
    if json_mode {
        print_json(res.map(|r| {
            if include_source {
                r
            } else {
                r.without_source()
            }
        }));
    } else {
        match res {
            Ok(r) => print_out(&r.format_text_with_options(include_source)),
            Err(err) => {
                eprintln!("error: {err}");
                process::exit(1);
            }
        }
    }
}

/// The answer to `req`, without its uses where `include_calls` is false.
fn explore(
    req: &ExploreRequest,
    include_calls: bool,
    ceiling: Option<&Path>,
) -> Result<ExploreResult, String> {
    let res = explore_structured_with_ceiling(req, ceiling)?;
    Ok(match include_calls {
        true => res,
        false => res.without_calls(),
    })
}

fn build_explore_request(
    args: CodeExploreArgs,
    locked_root: Option<&Path>,
    default_root: Option<&Path>,
) -> Result<ExploreRequest, String> {
    let target =
        args.path
            .map(PathBuf::from)
            .unwrap_or_else(|| match locked_root.or(default_root) {
                Some(r) => r.to_path_buf(),
                None => vfs::current_dir(),
            });
    let root = match locked_root {
        Some(locked) => {
            let safe = validate_path_within_root(&target, locked)?;
            // Resolved, `safe` no longer tells that a link named it.
            if vfs::is_file(&safe) {
                vfs::check_named(&target, &safe, locked)?;
            }
            safe
        }
        None => target,
    };
    Ok(ExploreRequest {
        query: args.query,
        path: root,
        max_results: args
            .max_results
            .unwrap_or(DEFAULT_MAX_RESULTS)
            .clamp(1, 200),
        include_source: args.include_source.unwrap_or(true),
    })
}

/// The impact of a `diff` sent to the JSON worker, as `haluz impact --diff -` answers it.
fn impact_of_diff(
    diff: &str,
    req: &ExploreRequest,
    ceiling: Option<&Path>,
) -> Result<ImpactResult, String> {
    let (inputs, mut notes) = diff_inputs(diff, "stdin")?;
    if req.query.trim() != "impact" {
        notes.push("`query` is not read beside `diff`: the whole diff is analyzed".to_string());
    }
    analyze_impact_with_ceiling(
        &ImpactRequest {
            raw_query: "impact <stdin diff>".to_string(),
            inputs,
            path: req.path.clone(),
            depth: DEFAULT_DEPTH,
            requested_depth: None,
            max_results: req.max_results,
            from_diff: true,
            notes,
        },
        ceiling,
    )
}

fn run_ndjson_stdio(locked_root: Option<&Path>) {
    warn_on_err(enter_readonly_sandbox(locked_root));

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    // Bytes, not `lines()`: a line that is not UTF-8 is an error of its own request.
    for line in stdin.lock().split(b'\n') {
        let Ok(line) = line else { break };
        let trimmed = line.trim_ascii();
        if trimmed.is_empty() {
            continue;
        }

        let req: NdjsonRequest = match serde_json::from_slice(trimmed) {
            Ok(r) => r,
            Err(e) => {
                let mut err_val = json!({ "error": format!("Invalid JSON: {e}") });
                // A request with a field missing or of another type still has its `id`.
                let read = serde_json::from_str::<Value>(&String::from_utf8_lossy(trimmed));
                if let Some(id) = read.ok().and_then(|v| v.get("id").cloned()) {
                    err_val["id"] = id;
                }
                if write_json_line(&mut out, &err_val).is_err() {
                    break;
                }
                continue;
            }
        };

        let id = req.id;
        let include_calls = req.explore.include_calls.unwrap_or(true);
        let resp =
            match build_explore_request(req.explore, locked_root, None).and_then(|explore_req| {
                if req.diff.is_some() || is_impact_query(&explore_req.query) {
                    match &req.diff {
                        Some(diff) => impact_of_diff(diff, &explore_req, locked_root),
                        None => run_impact_query(
                            &explore_req.query,
                            &explore_req.path,
                            explore_req.max_results,
                            locked_root,
                        ),
                    }
                    .and_then(|res| {
                        let res = match explore_req.include_source {
                            true => res,
                            false => res.without_source(),
                        };
                        serde_json::to_value(res)
                            .map_err(|e| format!("JSON serialization failed: {e}"))
                    })
                } else {
                    explore(&explore_req, include_calls, locked_root).and_then(|res| {
                        serde_json::to_value(res)
                            .map_err(|e| format!("JSON serialization failed: {e}"))
                    })
                }
            }) {
                Ok(mut val) => {
                    if let (Some(req_id), Some(obj)) = (id, val.as_object_mut()) {
                        obj.insert("id".to_string(), req_id);
                    }
                    val
                }
                Err(err) => {
                    let mut err_obj = serde_json::Map::new();
                    if let Some(req_id) = id {
                        err_obj.insert("id".to_string(), req_id);
                    }
                    err_obj.insert("error".to_string(), Value::String(err));
                    Value::Object(err_obj)
                }
            };

        if write_json_line(&mut out, &resp).is_err() {
            break;
        }
    }
}

/// Requests the client cancelled (`notifications/cancelled`), and the one being answered.
struct CancelState {
    current: Option<Value>,
    cancelled: Vec<Value>,
}

static CANCEL_STATE: Mutex<CancelState> = Mutex::new(CancelState {
    current: None,
    cancelled: Vec::new(),
});

/// Reads stdin on its own thread so a cancellation arrives while a query still runs: it stops
/// the scans (`CANCELLED`) and the request gets no response. Everything else is passed on in order.
fn spawn_stdin_reader() -> mpsc::Receiver<String> {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        // Bytes, not `lines()`: a line that is not UTF-8 must not end the server.
        for line in io::stdin().lock().split(b'\n') {
            let Ok(line) = line else { break };
            let line = String::from_utf8_lossy(&line).into_owned();
            if let Ok(req) = serde_json::from_str::<JsonRpcRequest>(line.trim())
                && req.id.is_none()
                && req.method == "notifications/cancelled"
            {
                if let Some(id) = req.params.get("requestId")
                    && let Ok(mut st) = CANCEL_STATE.lock()
                {
                    if st.current.as_ref() == Some(id) {
                        CANCELLED.store(true, Ordering::Relaxed);
                    }
                    // Bounded: a client cannot grow it without limit.
                    if st.cancelled.len() >= 64 {
                        st.cancelled.remove(0);
                    }
                    st.cancelled.push(id.clone());
                }
                continue;
            }
            if tx.send(line).is_err() {
                break;
            }
        }
    });
    rx
}

fn run_mcp_stdio(locked_root: Option<&Path>) {
    warn_on_err(enter_readonly_sandbox(locked_root));

    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    let mut mcp_default_root: Option<PathBuf> = None;

    for line in spawn_stdin_reader() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        let req: JsonRpcRequest = match serde_json::from_str(trimmed) {
            Ok(r) => r,
            Err(e) => {
                let err_resp = json!({
                    "jsonrpc": "2.0",
                    "id": Value::Null,
                    "error": { "code": -32700, "message": format!("Parse error: {e}") }
                });
                if write_json_line(&mut out, &err_resp).is_err() {
                    break;
                }
                continue;
            }
        };

        // Notifications have no `id` and must not receive a response.
        let Some(id) = req.id else {
            continue;
        };

        // Cancelled before its turn: no work, no response.
        if let Ok(mut st) = CANCEL_STATE.lock() {
            if let Some(i) = st.cancelled.iter().position(|c| *c == id) {
                st.cancelled.remove(i);
                continue;
            }
            st.current = Some(id.clone());
            CANCELLED.store(false, Ordering::Relaxed);
        }

        let response = handle_request(
            id,
            &req.method,
            req.params,
            locked_root,
            &mut mcp_default_root,
        );
        if let Ok(mut st) = CANCEL_STATE.lock() {
            st.current = None;
        }
        // Cancelled while running: the answer would be partial, so none is sent.
        if CANCELLED.swap(false, Ordering::Relaxed) {
            continue;
        }
        if write_json_line(&mut out, &response).is_err() {
            break;
        }
    }
}

fn write_json_line(out: &mut impl Write, val: &Value) -> io::Result<()> {
    serde_json::to_writer(&mut *out, val)?;
    out.write_all(b"\n")?;
    out.flush()
}

fn parse_file_uri(raw: &str) -> Option<PathBuf> {
    let rest = raw
        .strip_prefix("file:///")
        .or_else(|| raw.strip_prefix("file://localhost/"));
    let path = match rest {
        Some(rest) => {
            let decoded = percent_decode(rest)?;
            if cfg!(windows) {
                decoded
            } else {
                format!("/{decoded}")
            }
        }
        // A plain `rootPath` is not a URI: `%` in it is literal.
        None if !raw.contains("://") => raw.to_string(),
        None => return None,
    };
    let p = PathBuf::from(path);
    vfs::exists(&p).then_some(p)
}

/// Decodes `%XX` escapes (`file:///c%3A/...`, UTF-8 folder names); `None` on invalid UTF-8.
fn percent_decode(s: &str) -> Option<String> {
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        let hex = b
            .get(i + 1..i + 3)
            .filter(|h| h.iter().all(u8::is_ascii_hexdigit))
            .and_then(|h| std::str::from_utf8(h).ok());
        if b[i] == b'%'
            && let Some(v) = hex.and_then(|h| u8::from_str_radix(h, 16).ok())
        {
            out.push(v);
            i += 3;
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

fn handle_request(
    id: Value,
    method: &str,
    params: Value,
    locked_root: Option<&Path>,
    mcp_default_root: &mut Option<PathBuf>,
) -> Value {
    match method {
        "initialize" => {
            if locked_root.is_none() {
                let root_uri = params
                    .get("workspaceFolders")
                    .and_then(|v| v.as_array())
                    .and_then(|a| a.first())
                    .and_then(|f| f.get("uri"))
                    .and_then(|u| u.as_str())
                    .or_else(|| params.get("rootUri").and_then(|u| u.as_str()))
                    .or_else(|| params.get("rootPath").and_then(|u| u.as_str()));
                if let Some(uri) = root_uri
                    && let Some(path) = parse_file_uri(uri)
                {
                    *mcp_default_root = Some(path);
                }
            }
            let proto = params
                .get("protocolVersion")
                .and_then(|v| v.as_str())
                .unwrap_or("2024-11-05");
            json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": {
                    "protocolVersion": proto,
                    "capabilities": { "tools": {} },
                    "serverInfo": {
                        "name": "haluz",
                        "version": env!("CARGO_PKG_VERSION")
                    },
                    "instructions": "Use `code_explore` first; grep for regex or arbitrary files."
                }
            })
        }
        "ping" => json!({ "jsonrpc": "2.0", "id": id, "result": {} }),
        "tools/list" => json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": {
                "tools": [
                    {
                        "name": "code_explore",
                        "description": "Code/config/SQL/exact-text before grep/read. Defs+numbered source (counts as read), calls, usages. Query, not prose: `Name`, `Type.method`, `Type.m(Arg)`, `A B Type.c` (<=6), `src/f.ext` (outline), `src/f.ext A B` (prefer file), `.cls`, `<tag>`, `key`/`a.b.key` (config), `dbo.Table`, `\"exact text\"` (`\"a\" \"b\"`), `impact T|f:a-b|diff:x.diff` (blast radius).",
                        "inputSchema": {
                            "type": "object",
                            "properties": {
                                "query": { "type": "string" },
                                "path": { "type": "string", "description": "Absolute repo root or subdir." },
                                "max_results": { "type": "integer", "default": 20, "maximum": 200 },
                                "include_source": {
                                    "type": "boolean",
                                    "description": "false: locations only."
                                },
                                "include_calls": { "type": "boolean", "description": "false: no callers." }
                            },
                            "required": ["query"]
                        },
                        "annotations": {
                            "title": "Explore Codebase",
                            "readOnlyHint": true,
                            "openWorldHint": false
                        },
                        "_meta": {
                            "antigravity/alwaysLoad": true,
                            "anthropic/alwaysLoad": true
                        }
                    }
                ]
            }
        }),
        "tools/call" => handle_tool_call(id, params, locked_root, mcp_default_root.as_deref()),
        _ => json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": { "code": -32601, "message": format!("Method not found: {method}") }
        }),
    }
}

fn tool_err(id: Value, msg: String) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": {
            "content": [{ "type": "text", "text": msg }],
            "isError": true
        }
    })
}

fn handle_tool_call(
    id: Value,
    params: Value,
    locked_root: Option<&Path>,
    default_root: Option<&Path>,
) -> Value {
    let name = params.get("name").and_then(|v| v.as_str()).unwrap_or("");
    if name != "code_explore" {
        return tool_err(id, format!("Unknown tool: {name}"));
    }

    let raw_args = params
        .get("arguments")
        .cloned()
        .unwrap_or_else(|| json!({}));
    let parsed: CodeExploreArgs = match serde_json::from_value(raw_args) {
        Ok(a) => a,
        Err(e) => {
            return tool_err(
                id,
                format!("Invalid arguments: {e}\n\n{CODE_EXPLORE_USAGE_HINT}"),
            );
        }
    };

    let include_calls = parsed.include_calls.unwrap_or(true);
    let req = match build_explore_request(parsed, locked_root, default_root) {
        Ok(r) => r,
        Err(e) => return tool_err(id, e),
    };

    if is_impact_query(&req.query) {
        return match run_impact_query(&req.query, &req.path, req.max_results, locked_root) {
            Ok(res) => json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": {
                    "content": [{ "type": "text", "text": res.format_text_with_options(req.include_source) }],
                    "isError": false
                }
            }),
            Err(err) => tool_err(id, err),
        };
    }

    match explore(&req, include_calls, locked_root) {
        Ok(res) => json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": {
                "content": [{ "type": "text", "text": res.format_text() }],
                "isError": false
            }
        }),
        Err(err) => tool_err(id, err),
    }
}

#[cfg(test)]
mod tests {
    use super::{percent_decode, shell_quote};

    #[test]
    fn shell_quote_double_quotes_on_windows() {
        assert_eq!(shell_quote(r"C:\repo\a.diff", true), r"C:\repo\a.diff");
        assert_eq!(shell_quote(r"C:\RUNNER~1\x", true), r"C:\RUNNER~1\x");
        assert_eq!(shell_quote(r"C:\My Repo", true), r#""C:\My Repo""#);
        assert_eq!(shell_quote("/my repo/it's", false), r"'/my repo/it'\''s'");
        assert_eq!(shell_quote("/repo", false), "/repo");
    }

    #[test]
    fn percent_decode_handles_drive_letters_utf8_and_stray_percent() {
        assert_eq!(
            percent_decode("c%3A/My%20Dir").as_deref(),
            Some("c:/My Dir")
        );
        assert_eq!(
            percent_decode("/p%C5%99%C3%ADklad").as_deref(),
            Some("/příklad")
        );
        assert_eq!(percent_decode("/100%/x%2").as_deref(), Some("/100%/x%2"));
        assert_eq!(percent_decode("/bad%FF"), None);
        assert_eq!(percent_decode("/x%+5").as_deref(), Some("/x%+5"));
    }
}
