use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process;

use serde::Deserialize;
use serde_json::{Value, json};

use haluz::resolve::{ExploreRequest, explore, explore_structured};
use haluz::sandbox::{enter_readonly_sandbox, run_sandbox_self_check, validate_path_within_root};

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
}

#[derive(Deserialize)]
struct NdjsonRequest {
    id: Option<Value>,
    #[serde(flatten)]
    explore: CodeExploreArgs,
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();

    match args.first().map(String::as_str) {
        Some("--version" | "-V") => {
            println!("haluz {}", env!("CARGO_PKG_VERSION"));
            return;
        }
        Some("--help" | "-h") => {
            print_help();
            return;
        }
        Some("sandbox-check" | "--check-sandbox") => {
            let out = fail_on_err(run_sandbox_self_check());
            print!("{out}");
            return;
        }
        Some("json") => {
            let locked_root = parse_root_arg(&args);
            run_ndjson_stdio(locked_root.as_deref());
            return;
        }
        _ => {}
    }

    if args.iter().any(|a| a == "--query" || a == "-q") {
        run_cli(&args);
        return;
    }
    if args.iter().any(|a| a == "--help" || a == "-h") {
        print_help();
        return;
    }

    let locked_root = parse_root_arg(&args);
    run_mcp_stdio(locked_root.as_deref());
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

fn parse_root_arg(args: &[String]) -> Option<PathBuf> {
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
    raw.map(|p| {
        fail_on_err(
            fs::canonicalize(&p).map_err(|e| format!("invalid root `{}`: {e}", p.display())),
        )
    })
}

fn print_help() {
    eprintln!(
        "haluz {} — strictly read-only, sandboxed ripgrep + tree-sitter MCP server\n\
         Usage:\n  \
           haluz [mcp [<ROOT>] | --mcp]                       Start sandboxed read-only MCP server\n  \
           haluz json [<ROOT>]                                 Start sandboxed NDJSON stdin/stdout API\n  \
           haluz --query <QUERY> [--path <DIR>] [--max-results N] [--no-source] [--json]\n  \
           haluz sandbox-check                                 Verify kernel read-only / no-net / no-exec sandbox\n\
         To install or configure AI clients, use the separate `haluz-setup` binary.",
        env!("CARGO_PKG_VERSION")
    );
}

fn run_cli(args: &[String]) {
    fail_on_err(enter_readonly_sandbox(None));

    let mut query: Option<String> = None;
    let mut path = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut max_results = 20usize;
    let mut include_source = true;
    let mut json_mode = false;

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
            "--json" => json_mode = true,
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

    let req = ExploreRequest {
        query,
        path,
        max_results: max_results.clamp(1, 200),
        include_source,
    };
    if json_mode {
        match explore_structured(&req) {
            Ok(res) => match serde_json::to_string_pretty(&res) {
                Ok(s) => println!("{s}"),
                Err(e) => {
                    println!(
                        "{}",
                        json!({ "error": format!("JSON serialization failed: {e}") })
                    );
                    process::exit(1);
                }
            },
            Err(err) => {
                println!("{}", json!({ "error": err }));
                process::exit(1);
            }
        }
    } else {
        match explore(&req) {
            Ok(out) => print!("{out}"),
            Err(err) => {
                eprintln!("error: {err}");
                process::exit(1);
            }
        }
    }
}

fn build_explore_request(
    args: CodeExploreArgs,
    locked_root: Option<&Path>,
) -> Result<ExploreRequest, String> {
    let target = args
        .path
        .map(PathBuf::from)
        .unwrap_or_else(|| match locked_root {
            Some(r) => r.to_path_buf(),
            None => env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
        });
    let root = match locked_root {
        Some(locked) => validate_path_within_root(&target, locked)?,
        None => target,
    };
    Ok(ExploreRequest {
        query: args.query,
        path: root,
        max_results: args.max_results.unwrap_or(20).clamp(1, 200),
        include_source: args.include_source.unwrap_or(true),
    })
}

fn run_ndjson_stdio(locked_root: Option<&Path>) {
    fail_on_err(enter_readonly_sandbox(locked_root));

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        let req: NdjsonRequest = match serde_json::from_str(trimmed) {
            Ok(r) => r,
            Err(e) => {
                let err_val = json!({ "error": format!("Invalid JSON: {e}") });
                if write_json_line(&mut out, &err_val).is_err() {
                    break;
                }
                continue;
            }
        };

        let id = req.id;
        let resp = match build_explore_request(req.explore, locked_root)
            .and_then(|explore_req| explore_structured(&explore_req))
            .and_then(|res| {
                serde_json::to_value(res).map_err(|e| format!("JSON serialization failed: {e}"))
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

fn run_mcp_stdio(locked_root: Option<&Path>) {
    fail_on_err(enter_readonly_sandbox(locked_root));

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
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
                let _ = write_json_line(&mut out, &err_resp);
                continue;
            }
        };

        // Notifications have no `id` and must not receive a response.
        let Some(id) = req.id else {
            continue;
        };

        let response = handle_request(id, &req.method, req.params, locked_root);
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

fn handle_request(id: Value, method: &str, params: Value, locked_root: Option<&Path>) -> Value {
    match method {
        "initialize" => {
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
                    "instructions": "haluz is a stateless, zero-index, type-aware code search tool (23 languages, including SQL/T-SQL, HTML/Angular/Vue/Svelte templates, and CSS/SCSS/Less). Call `code_explore` before reading files or grepping to locate symbol definitions (with line-numbered source), verified call sites, callees, type usages, and web selectors/hooks in one round-trip. Keep grep for plain-text/string searches."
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
                        "description": "Call FIRST to find where a symbol or web selector is defined and used without reading whole files. Zero-index (always live). Returns line-numbered definition source (treat shown lines as read), type/overload-filtered call sites and type usages with enclosing functions, callees, HTML/CSS selectors/custom elements/data-test hooks, or file outline when given a file path. Query with symbol names, selectors, or file path: `Symbol`, `Type.method`, `Type.method(ArgType)`, `.css-class`, `<gov-button>`, `path/to/file.ext`.",
                        "inputSchema": {
                            "type": "object",
                            "properties": {
                                "query": {
                                    "type": "string",
                                    "description": "Symbol name(s), CSS/HTML selector, or relative file path, not sentences: 'Symbol', 'Type.method', 'Type::method', 'Type.method(Arg1, Arg2)', '.class', '<custom-tag>', 'data-test', 'src/foo.rs', or space-separated terms."
                                },
                                "path": {
                                    "type": "string",
                                    "description": "Absolute path to the project root directory (always pass the workspace root unless server is locked to a root)."
                                },
                                "max_results": {
                                    "type": "integer",
                                    "description": "Max defs/calls to return (1-200, default 20).",
                                    "default": 20
                                },
                                "include_source": {
                                    "type": "boolean",
                                    "description": "Include line-numbered definition source (default true; set false for call-site-only sweeps).",
                                    "default": true
                                }
                            },
                            "required": ["query"]
                        },
                        "annotations": {
                            "title": "Explore Codebase",
                            "readOnlyHint": true,
                            "destructiveHint": false,
                            "idempotentHint": true,
                            "openWorldHint": false
                        }
                    }
                ]
            }
        }),
        "tools/call" => handle_tool_call(id, params, locked_root),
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

fn handle_tool_call(id: Value, params: Value, locked_root: Option<&Path>) -> Value {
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
        Err(e) => return tool_err(id, format!("Invalid arguments: {e}")),
    };

    let req = match build_explore_request(parsed, locked_root) {
        Ok(r) => r,
        Err(e) => return tool_err(id, e),
    };

    match explore(&req) {
        Ok(text) => json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": {
                "content": [{ "type": "text", "text": text }],
                "isError": false
            }
        }),
        Err(err) => tool_err(id, err),
    }
}
