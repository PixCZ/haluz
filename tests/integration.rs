#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use haluz::resolve::{ExploreRequest, explore};
use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

fn haluz_bin() -> &'static str {
    let bin = env!("CARGO_BIN_EXE_haluz");
    #[cfg(target_os = "windows")]
    {
        static ACL_INIT: std::sync::Once = std::sync::Once::new();
        ACL_INIT.call_once(|| {
            let icacls = haluz::sandbox::windows_system32_dir()
                .expect("resolve system32")
                .join("icacls.exe");
            let out = Command::new(&icacls)
                .arg(bin)
                .args(["/grant", "*S-1-15-2-1:RX"])
                .output()
                .expect("run icacls for AppContainer RX");
            assert!(
                out.status.success(),
                "icacls failed on {bin}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
        });
    }
    bin
}

struct TempFixture {
    dir: PathBuf,
}

impl TempFixture {
    fn new(prefix: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("haluz_test_{prefix}_{}_{}", std::process::id(), id));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp fixture dir");
        Self { dir }
    }

    fn write(&self, rel: &str, content: &str) {
        let full = self.dir.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dir");
        }
        fs::write(full, content).expect("write fixture file");
    }

    fn path(&self) -> &Path {
        &self.dir
    }
}

impl Drop for TempFixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

/// Whether `out` lists a row containing `row` under a `[confidence: reason]` line starting
/// with `tag`.
fn tagged(out: &str, tag: &str, row: &str) -> bool {
    let mut cur = "";
    out.lines().any(|l| {
        if l.starts_with('[') {
            cur = l;
        }
        l.starts_with("- ") && l.contains(row) && cur.starts_with(tag)
    })
}

fn run_explore(dir: &Path, query: &str) -> String {
    explore(&ExploreRequest {
        query: query.to_string(),
        path: dir.to_path_buf(),
        max_results: 50,
        include_source: true,
    })
    .expect("explore succeeds")
}

#[test]
fn java_type_inference_overloading_and_interface_dispatch() {
    let fx = TempFixture::new("java");
    fx.write(
        "IUserService.java",
        r#"
public interface IUserService {
    void save(User u);
}
"#,
    );
    fx.write(
        "UserService.java",
        r#"
public class UserService implements IUserService {
    public void save(User u) {
        System.out.println(u);
    }
    public void save(String name, int flags) {
        System.out.println(name);
    }
}
"#,
    );
    fx.write(
        "OrderService.java",
        r#"
public class OrderService {
    public void save(Order o) {}
}
"#,
    );
    fx.write(
        "ServiceFactory.java",
        r#"
public class ServiceFactory {
    public UserService getUserService() {
        return new UserService();
    }
}
"#,
    );
    fx.write(
        "Controller.java",
        r#"
public class Controller {
    private UserService userService;
    private OrderService orderService;

    public void handle(User u, Order o, ServiceFactory factory, IUserService iface) {
        userService.save(u);
        var svc = factory.getUserService();
        svc.save(u);
        iface.save(u);
        userService.save("alice", 1);
        orderService.save(o);
    }
}
"#,
    );

    // Querying UserService.save should exclude OrderService.save(o).
    let out_all = run_explore(fx.path(), "UserService.save");
    assert!(
        out_all.contains("Controller.java:7"),
        "field call missing:\n{out_all}"
    );
    assert!(
        out_all.contains("Controller.java:9"),
        "var inferred call missing:\n{out_all}"
    );
    assert!(
        out_all.contains("Controller.java:10"),
        "interface call missing:\n{out_all}"
    );
    assert!(
        out_all.contains("Controller.java:11"),
        "second overload missing:\n{out_all}"
    );
    assert!(
        !out_all.contains("orderService.save(o)"),
        "OrderService call leaked:\n{out_all}"
    );
    assert!(
        out_all.contains("filtered 1 other 'save'"),
        "filter count missing:\n{out_all}"
    );

    // Overload-specific query: UserService.save(User)
    let out_overload = run_explore(fx.path(), "UserService.save(User)");
    assert!(
        out_overload.contains("void save(User u)"),
        "expected User overload def:\n{out_overload}"
    );
    assert!(
        !out_overload.contains("void save(String name, int flags)"),
        "wrong overload def leaked:\n{out_overload}"
    );
    assert!(
        out_overload.contains("Controller.java:7"),
        "User call missing:\n{out_overload}"
    );
    assert!(
        out_overload.contains("Controller.java:9"),
        "inferred User call missing:\n{out_overload}"
    );
    assert!(
        !out_overload.contains("Controller.java:11"),
        "String,int overload call leaked:\n{out_overload}"
    );

    // Overload-specific query: UserService.save(String, int)
    let out_overload2 = run_explore(fx.path(), "UserService.save(String, int)");
    assert!(
        out_overload2.contains("Controller.java:11"),
        "String,int call missing:\n{out_overload2}"
    );
    assert!(
        !out_overload2.contains("Controller.java:7"),
        "User call leaked into String,int:\n{out_overload2}"
    );
}

#[test]
fn typescript_ctor_props_return_inference_and_import_alias() {
    let fx = TempFixture::new("ts");
    fx.write(
        "services.ts",
        r#"
export class UserService {
    save(name: string): void {}
}

export class OrderService {
    save(id: number): void {}
}

export async function createUserService(): Promise<UserService> {
    return new UserService();
}
"#,
    );
    fx.write(
        "handler.ts",
        r#"
import { UserService as US, OrderService, createUserService } from './services';

export class Handler {
    constructor(private svc: US) {}

    async run(): Promise<void> {
        this.svc.save("ok");
        const inferred = await createUserService();
        inferred.save("from-factory");
        const ord = new OrderService();
        ord.save(42);
    }
}
"#,
    );

    let out = run_explore(fx.path(), "UserService.save");
    assert!(
        out.contains("handler.ts:8"),
        "this.svc.save missing:\n{out}"
    );
    assert!(
        out.contains("handler.ts:10"),
        "inferred Promise<UserService> call missing:\n{out}"
    );
    assert!(
        !out.contains("ord.save(42)"),
        "OrderService call leaked:\n{out}"
    );
    assert!(
        out.contains("filtered 1 other 'save'"),
        "filter count missing:\n{out}"
    );
}

#[test]
fn javascript_class_and_new_inference() {
    let fx = TempFixture::new("js");
    fx.write(
        "app.js",
        r#"
class UserService {
    save(user) { return user; }
}

class OrderService {
    save(order) { return order; }
}

function main() {
    const u = new UserService();
    u.save("u1");
    const o = new OrderService();
    o.save("o1");
}
"#,
    );

    let out = run_explore(fx.path(), "UserService.save");
    assert!(
        out.contains("app.js:12"),
        "UserService.save missing:\n{out}"
    );
    assert!(
        !out.contains("o.save(\"o1\")"),
        "OrderService.save leaked:\n{out}"
    );
}

#[test]
fn csharp_var_inference_overloads_and_interface() {
    let fx = TempFixture::new("cs");
    fx.write(
        "Services.cs",
        r#"
namespace App;

public interface IUserService {
    void Save(User u);
}

public class UserService : IUserService {
    public void Save(User u) {}
    public void Save(string name, int count) {}
}

public class OrderService {
    public void Save(Order o) {}
}
"#,
    );
    fx.write(
        "Runner.cs",
        r#"
namespace App;

public class Runner {
    private UserService GetUserService() => new UserService();

    public void Run(User u, Order o, IUserService iface) {
        var svc = GetUserService();
        svc.Save(u);
        svc.Save("bob", 3);
        iface.Save(u);
        var ord = new OrderService();
        ord.Save(o);
    }
}
"#,
    );

    let out = run_explore(fx.path(), "UserService.Save(User)");
    assert!(
        out.contains("Runner.cs:9"),
        "var inferred Save(u) missing:\n{out}"
    );
    assert!(
        out.contains("Runner.cs:11"),
        "interface Save(u) missing:\n{out}"
    );
    assert!(
        !out.contains("Runner.cs:10"),
        "Save(string, int) leaked:\n{out}"
    );
    assert!(
        !out.contains("ord.Save(o)"),
        "OrderService.Save leaked:\n{out}"
    );
}

#[test]
fn rust_impl_trait_inference_and_filtering() {
    let fx = TempFixture::new("rs");
    fx.write(
        "services.rs",
        r#"
pub struct User;
pub struct Order;

pub trait Storage {
    fn save(&self, u: User);
}

pub struct UserService;
impl UserService {
    pub fn new() -> Self { UserService }
}
impl Storage for UserService {
    fn save(&self, _u: User) {}
}

pub struct OrderService;
impl OrderService {
    pub fn new() -> Self { OrderService }
    pub fn save(&self, _o: Order) {}
}

fn make_service() -> Result<UserService, ()> {
    Ok(UserService)
}

pub fn run(u: User, o: Order) -> Result<(), ()> {
    let svc = make_service()?;
    svc.save(u);
    let ord = OrderService::new();
    ord.save(o);
    Ok(())
}
"#,
    );

    let out = run_explore(fx.path(), "UserService::save");
    assert!(
        out.contains("services.rs:29"),
        "UserService save call missing:\n{out}"
    );
    assert!(
        !out.contains("ord.save(o)"),
        "OrderService save leaked:\n{out}"
    );
    assert!(
        out.contains("filtered 1 other 'save'"),
        "filter count missing:\n{out}"
    );
}

#[test]
fn go_short_var_multi_return_and_receiver_matching() {
    let fx = TempFixture::new("go");
    fx.write(
        "services.go",
        r#"
package app

type User struct{}
type Order struct{}
type UserService struct{}
type OrderService struct{}

func NewUserService() (*UserService, error) {
    return &UserService{}, nil
}

func (s *UserService) Save(u User) error {
    return nil
}

func (o *OrderService) Save(ord Order) error {
    return nil
}

func Run(u User, ord Order) {
    svc, _ := NewUserService()
    svc.Save(u)
    o := &OrderService{}
    o.Save(ord)
}
"#,
    );

    let out = run_explore(fx.path(), "UserService.Save");
    assert!(
        out.contains("services.go:23"),
        "Go inferred svc.Save missing:\n{out}"
    );
    assert!(
        !out.contains("o.Save(ord)"),
        "OrderService.Save leaked:\n{out}"
    );
    assert!(
        out.contains("filtered 1 other 'Save'"),
        "filter count missing:\n{out}"
    );
}

#[test]
fn module_calls_c_headers_test_blocks_and_php_static_factory() {
    let fx = TempFixture::new("review_fixes");
    // Two Go packages both define `New`: `cache.New()` must not take `server.New`'s type.
    fx.write("go.mod", "module example.com/app\n");
    fx.write(
        "cache/cache.go",
        r#"package cache

type Cache struct{}

func New() *Cache { return &Cache{} }

func (c *Cache) Get(k string) string { return k }
"#,
    );
    fx.write(
        "server/server.go",
        r#"package server

import "example.com/app/cache"

type Server struct{}

func New() *Server { return &Server{} }

func (s *Server) Get(k string) string { return k }

func Run() {
    c := cache.New()
    c.Get("go-module")
}
"#,
    );
    // Rust: `storage::open()` must not take `File::open`'s type.
    fx.write(
        "src/storage.rs",
        "pub struct Store;\nimpl Store { pub fn put(&self) {} }\npub fn open() -> Store { Store }\n",
    );
    fx.write(
        "src/file.rs",
        r#"pub struct File;
impl File {
    pub fn open() -> File { File }
    pub fn put(&self) {}
}
fn run() {
    let s = storage::open();
    s.put(); // rust-module
}
"#,
    );
    // A pure C header with C++ keywords as names still yields its functions.
    fx.write(
        "include/list.h",
        "struct node { struct node *next; };\nstatic inline int list_insert(struct node *new, struct node *head) { return 0; }\n",
    );
    // TS test blocks are named by their title; `describe.each` callbacks count as tests.
    fx.write(
        "web/store.ts",
        "export class Box {\n  fill(n: number) {}\n}\nexport function test() {}\n",
    );
    fx.write(
        "web/box.spec.ts",
        r#"import { Box } from './store';
describe('box', () => { it('fills', () => {}); });
describe.each([1])('each %i', (n) => {
  const b = new Box();
  b.fill(n);
});
"#,
    );
    // PHP `return new static()` builds the enclosing class.
    fx.write(
        "php/Repo.php",
        r#"<?php
class Repo {
    public static function make() { return new static(); }
    public function find($id) {}
}
function run() {
    $r = Repo::make();
    $r->find(7);
}
"#,
    );

    let out = run_explore(fx.path(), "Cache.Get");
    assert!(
        out.contains("c.Get(\"go-module\")"),
        "Go cache.New() call lost:\n{out}"
    );
    let out = run_explore(fx.path(), "Server.Get");
    assert!(
        !out.contains("go-module"),
        "Go cache.New() took server.New's type:\n{out}"
    );

    let out = run_explore(fx.path(), "Store.put");
    assert!(
        out.contains("rust-module"),
        "Rust storage::open() call lost:\n{out}"
    );
    let out = run_explore(fx.path(), "File.put");
    assert!(
        !out.contains("rust-module"),
        "Rust storage::open() took File::open's type:\n{out}"
    );

    let out = run_explore(fx.path(), "list_insert");
    assert!(
        out.contains("list.h:2"),
        "pure C header lost its function:\n{out}"
    );

    let out = run_explore(fx.path(), "test");
    assert!(
        out.contains("store.ts:4"),
        "real `test` function missing:\n{out}"
    );
    assert!(
        !out.contains("box.spec.ts:2"),
        "test block listed as a definition:\n{out}"
    );
    let out = run_explore(fx.path(), "Box.fill");
    assert!(
        tagged(&out, "[exact: Box", "in `each %i`"),
        "describe.each callback is not a resolved test scope:\n{out}"
    );

    let out = run_explore(fx.path(), "Repo.find");
    assert!(
        out.contains("$r->find(7)"),
        "PHP `new static()` factory not resolved:\n{out}"
    );
}

#[test]
fn rust_module_paths_test_code_multi_terms_and_outline_truncation() {
    let fx = TempFixture::new("rs_paths");
    fx.write(
        "src/storage.rs",
        r#"pub struct ProfileStorage;

pub fn write_atomic(path: &str) {}
pub fn load_json(path: &str) {}
pub fn save_json(path: &str) {
    write_atomic(path);
}
"#,
    );
    fx.write(
        "src/presets.rs",
        r#"pub fn save_preset(storage: &crate::storage::ProfileStorage, path: &str) {
    crate::storage::write_atomic(path);
    crate::storage::load_json(path);
}
"#,
    );
    fx.write(
        "src/limiter.rs",
        r#"pub struct PeakLimiter;
impl PeakLimiter {
    pub fn process(&mut self) {}
}
pub fn soft_limit(x: f32) -> f32 { x }
pub fn run(l: &mut PeakLimiter) {
    l.process();
}

#[cfg(test)]
mod tests {
    use super::*;
    fn helper(l: &mut PeakLimiter) {
        l.process();
    }
}
#[cfg(not(test))]
pub fn prod_only(l: &mut PeakLimiter) {
    l.process();
}
#[test]
fn top_level_test(l: &mut PeakLimiter) {
    l.process();
}
"#,
    );

    // A module path is not a receiver, even when a parameter shares the module's name.
    let out = run_explore(fx.path(), "write_atomic");
    assert!(
        tagged(
            &out,
            "[exact: direct call]",
            "presets.rs:2 in `save_preset`"
        ),
        "module-qualified call misresolved:\n{out}"
    );

    // Every term gets the exact lookup it would get alone.
    let out = run_explore(fx.path(), "load_json save_json");
    assert!(
        tagged(
            &out,
            "[exact: direct call]",
            "presets.rs:3 in `save_preset`"
        ) && out.contains("`pub fn save_json(path: &str)`"),
        "multi-term query lost exact results:\n{out}"
    );
    let out = run_explore(fx.path(), "PeakLimiter.process soft_limit");
    assert!(
        out.contains("[PeakLimiter] `pub fn process(&mut self)`")
            && out.contains("`pub fn soft_limit(x: f32) -> f32`"),
        "qualified term dropped from multi-term query:\n{out}"
    );

    // Two capitalized names that are not owner + member are two independent terms.
    let out = run_explore(fx.path(), "PeakLimiter ProfileStorage");
    assert!(
        out.contains("struct PeakLimiter") && out.contains("struct ProfileStorage"),
        "two type names not both found:\n{out}"
    );

    // Calls from `#[cfg(test)]` and `#[test]` code list as tests; `cfg(not(test))` is production.
    let out = run_explore(fx.path(), "PeakLimiter.process");
    let tests_at = out.find("## Tests & examples").expect("test section");
    let at = |needle: &str| {
        out.find(needle)
            .unwrap_or_else(|| panic!("{needle}:\n{out}"))
    };
    assert!(
        at("limiter.rs:14 in `helper`") > tests_at
            && at("limiter.rs:23 in `top_level_test`") > tests_at
            && at("limiter.rs:7 in `run`") < tests_at
            && at("limiter.rs:19 in `prod_only`") < tests_at,
        "test code not separated:\n{out}"
    );

    // Overlapping terms list each call once.
    let out = run_explore(fx.path(), "process PeakLimiter.process");
    assert_eq!(
        out.matches("limiter.rs:7 in `run`").count(),
        1,
        "overlapping terms repeated a call:\n{out}"
    );

    // An outline lists the whole file whatever max_results asks, up to 200, and says when cut.
    let fns: String = (0..205).map(|i| format!("fn f{i}() {{}}\n")).collect();
    fx.write("src/many.rs", &fns);
    let out = explore(&ExploreRequest {
        query: "src/many.rs".to_string(),
        path: fx.path().to_path_buf(),
        max_results: 2,
        include_source: false,
    })
    .expect("explore succeeds");
    // Locations only: the heading names the file, a row its lines, kind and name.
    assert!(
        out.starts_with("# src/many.rs — ")
            && out.contains("\n- 200 function f199\n")
            && out.contains("(5 more defs truncated by max_results=200)"),
        "outline truncation not reported:\n{out}"
    );
    // With source the row keeps its signature; a file's name alone still heads its full path.
    let out = run_explore(fx.path(), "many.rs");
    assert!(
        out.starts_with("# src/many.rs — ") && out.contains("\n- 200 `fn f199()`\n"),
        "outline rows:\n{out}"
    );
    // Where a line is the content (a selector, an index), a locations-only outline keeps it.
    fx.write("src/a.css", ".content main { color: red; }\n");
    fx.write(
        "db/m.sql",
        "CREATE TABLE t (c INT);\nCREATE UNIQUE INDEX idx_a ON t (c);\n",
    );
    for (file, row) in [
        ("src/a.css", "\n- 1 `.content main`\n"),
        ("db/m.sql", "\n- 2 `CREATE UNIQUE INDEX idx_a ON t (c)`\n"),
    ] {
        let out = explore(&ExploreRequest {
            query: file.to_string(),
            path: fx.path().to_path_buf(),
            max_results: 50,
            include_source: false,
        })
        .expect("explore succeeds");
        assert!(out.contains(row), "{file}:\n{out}");
    }

    // `include_calls=false`: definitions and source alone, the uses only counted; a text
    // search keeps its matches.
    let defs_only = |query: &str| {
        haluz::resolve::explore_structured(&ExploreRequest {
            query: query.to_string(),
            path: fx.path().to_path_buf(),
            max_results: 50,
            include_source: true,
        })
        .expect("explore succeeds")
        .without_calls()
        .format_text()
    };
    let out = defs_only("write_atomic");
    assert!(
        out.contains("2 call(s)")
            && out.contains("## Defs")
            && out.contains("## Source")
            && !out.contains("## Calls")
            && !out.contains("## Callees"),
        "defs only:\n{out}"
    );
    let out = defs_only("\"write_atomic\"");
    assert!(out.contains("## Matches"), "text matches dropped:\n{out}");

    // A missing source path is an error, not a fuzzy text search.
    let err = explore(&ExploreRequest {
        query: "src/nope.rs".to_string(),
        path: fx.path().to_path_buf(),
        max_results: 50,
        include_source: false,
    })
    .expect_err("missing file must fail");
    assert!(err.contains("file not found"), "unexpected error: {err}");
}

#[test]
fn natural_query_and_mcp_stdio_end_to_end() {
    let fx = TempFixture::new("mcp");
    fx.write(
        "Main.java",
        r#"
public class UserController {
    private UserService userService;
    public void createUser(User u) {
        userService.save(u);
    }
}
public class UserService {
    public void save(User u) {}
}
"#,
    );

    // Natural query test
    let nat = run_explore(fx.path(), "how does UserController call UserService save");
    assert!(
        nat.contains("UserController") && nat.contains("save"),
        "natural query missing info:\n{nat}"
    );

    // Spawn compiled `haluz` binary and speak MCP JSON-RPC over stdio.
    let bin = haluz_bin();
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz binary");

    let mut stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let reader = BufReader::new(stdout);

    let requests = [
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": { "name": "test", "version": "1.0" } }
        }),
        json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }),
        json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "code_explore",
                "arguments": {
                    "query": "UserService.save",
                    "path": fx.path().to_string_lossy(),
                    "include_source": false,
                    // Below the range: the server clamps it, the schema need not say so.
                    "max_results": 0
                }
            }
        }),
    ];

    for req in &requests {
        writeln!(stdin, "{req}").expect("write json line");
    }
    stdin.flush().expect("flush");
    drop(stdin);

    let mut responses = Vec::new();
    for line in reader.lines() {
        let line = line.expect("read stdout line");
        if !line.trim().is_empty() {
            let v: Value = serde_json::from_str(&line).expect("valid json-rpc response");
            responses.push(v);
        }
    }

    let status = child.wait().expect("wait child");
    assert!(status.success(), "mcp process failed");
    assert_eq!(
        responses.len(),
        3,
        "expected 3 responses (no response for notification): {responses:?}"
    );

    // Verify initialize
    assert_eq!(responses[0]["id"], 1);
    assert_eq!(responses[0]["result"]["serverInfo"]["name"], "haluz");
    let instructions = responses[0]["result"]["instructions"]
        .as_str()
        .expect("initialize instructions");
    assert!(
        instructions.contains("code_explore")
            && instructions.contains("regex")
            && instructions.contains("arbitrary files")
            && !instructions.contains("before grep/read")
            && !instructions.contains("only for plain text"),
        "unexpected initialize instructions: {instructions}"
    );

    // Verify single dense tool
    let tools = responses[1]["result"]["tools"]
        .as_array()
        .expect("tools array");
    assert_eq!(tools.len(), 1, "expected exactly 1 MCP tool");
    assert_eq!(tools[0]["name"], "code_explore");
    assert_eq!(tools[0]["annotations"]["readOnlyHint"], true);
    assert_eq!(tools[0]["annotations"]["openWorldHint"], false);
    assert_eq!(tools[0]["_meta"]["antigravity/alwaysLoad"], true);
    assert_eq!(tools[0]["_meta"]["anthropic/alwaysLoad"], true);
    let desc = tools[0]["description"].as_str().expect("tool description");
    assert!(
        desc.contains("before grep/read")
            && desc.contains("config")
            && desc.contains("exact-text")
            && desc.contains("`key`/`a.b.key`")
            && desc.contains("\"exact text\"")
            && desc.contains("\"a\" \"b\"")
            && desc.contains("(prefer file)")
            && desc.contains("(counts as read)"),
        "unexpected tool description: {desc}"
    );
    let path_desc = tools[0]["inputSchema"]["properties"]["path"]["description"]
        .as_str()
        .expect("path description");
    assert!(
        path_desc.contains("Absolute") && path_desc.contains("subdir"),
        "unexpected path description: {path_desc}"
    );
    assert_eq!(
        tools[0]["inputSchema"]["properties"]["max_results"]["maximum"],
        200
    );
    assert_eq!(
        tools[0]["inputSchema"]["properties"]["include_calls"]["type"],
        "boolean"
    );
    // Measured on Haiku: "false: defs only." beside "false: locations only." made it skip
    // `include_source`; this wording keeps both parameters in use.
    assert_eq!(
        tools[0]["inputSchema"]["properties"]["include_calls"]["description"],
        "false: no callers."
    );

    // Verify tools/call output
    assert_eq!(responses[2]["id"], 3);
    assert_eq!(responses[2]["result"]["isError"], false);
    let text = responses[2]["result"]["content"][0]["text"]
        .as_str()
        .expect("text content");
    assert!(
        text.contains("Main.java:5"),
        "expected call site in MCP output:\n{text}"
    );
    assert!(
        !text.contains("## Source"),
        "include_source=false should omit source:\n{text}"
    );
}

#[test]
fn closures_js_prototype_and_java_class_literal() {
    // 1. Go closure param: `func(c *Context) { c.JSON(...) }`
    let fx_go = TempFixture::new("go_closure");
    fx_go.write(
        "ctx.go",
        r#"
package app
type Context struct{}
func (c *Context) JSON(code int, v any) {}

func Middleware() func(*Context) {
    return func(c *Context) {
        c.JSON(200, "ok")
    }
}
"#,
    );
    let out_go = run_explore(fx_go.path(), "Context.JSON");
    assert!(
        out_go.contains("ctx.go:8"),
        "Go closure param call missing:\n{out_go}"
    );

    // 2. JS `Axios.prototype[m] = function() { return this.request(); }`
    let fx_js = TempFixture::new("js_proto");
    fx_js.write(
        "axios.js",
        r#"
class Axios {
    request(cfg) { return cfg; }
}
['get', 'post'].forEach(function(m) {
    Axios.prototype[m] = function(url) {
        return this.request({ method: m, url });
    };
});
"#,
    );
    let out_js = run_explore(fx_js.path(), "Axios.request");
    assert!(
        out_js.contains("axios.js:7"),
        "JS prototype method call missing:\n{out_js}"
    );

    // 3. Java `String.class` filtered out when querying `Gson.toJson(JsonElement)`
    let fx_java = TempFixture::new("java_class_lit");
    fx_java.write(
        "Gson.java",
        r#"
public class Gson {
    public String toJson(JsonElement el) { return ""; }
    public String toJson(Object obj) { return ""; }
}
class Caller {
    void run(Gson gson, JsonElement el) {
        gson.toJson(el);
        gson.toJson(String.class);
    }
}
"#,
    );
    let out_java = run_explore(fx_java.path(), "Gson.toJson(JsonElement)");
    assert!(
        out_java.contains("Gson.java:8"),
        "JsonElement call missing:\n{out_java}"
    );
    assert!(
        !out_java.contains("String.class"),
        "String.class leaked into JsonElement overload:\n{out_java}"
    );
}

fn assert_lang_disambiguation(
    prefix: &str,
    files: &[(&str, &str)],
    query: &str,
    expected_hit: &str,
    excluded_snippet: &str,
) {
    let fx = TempFixture::new(prefix);
    for (name, content) in files {
        fx.write(name, content);
    }
    let out = run_explore(fx.path(), query);
    assert!(
        out.contains(expected_hit),
        "[{prefix}] expected `{expected_hit}` for `{query}` in:\n{out}"
    );
    assert!(
        !out.contains(excluded_snippet),
        "[{prefix}] unexpected `{excluded_snippet}` leaked for `{query}` in:\n{out}"
    );
}

#[test]
fn all_14_additional_languages_type_filtering() {
    // 1. C
    assert_lang_disambiguation(
        "c",
        &[(
            "svc.c",
            r#"
struct UserService { int id; };
struct OrderService { int id; };
void run(struct UserService* u, struct OrderService* o) {
    u->save();
    o->save();
}
"#,
        )],
        "UserService.save",
        "svc.c:5",
        "o->save()",
    );

    // 2. C++ (auto return type inference + out-of-line method def)
    assert_lang_disambiguation(
        "cpp",
        &[(
            "svc.cpp",
            r#"
class UserService { public: void save(int x); };
class OrderService { public: void save(int x) {} };
void UserService::save(int x) {}
UserService* make_user_svc() { return new UserService(); }
void handle() {
    auto s = make_user_svc();
    s->save(1);
    OrderService* o = new OrderService();
    o->save(2);
}
"#,
        )],
        "UserService::save",
        "svc.cpp:8",
        "o->save(2)",
    );

    // 3. Python (self.field + return type inference)
    assert_lang_disambiguation(
        "py",
        &[(
            "svc.py",
            r#"
class UserService:
    def save(self, u: str) -> None:
        pass
class OrderService:
    def save(self, o: str) -> None:
        pass
def make_user_svc() -> UserService:
    return UserService()
def run():
    s = make_user_svc()
    s.save("alice")
    o = OrderService()
    o.save("ord1")
"#,
        )],
        "UserService.save",
        "svc.py:12",
        "o.save(\"ord1\")",
    );

    // 4. PHP (property promotion + return inference)
    assert_lang_disambiguation(
        "php",
        &[(
            "svc.php",
            r#"<?php
class UserService { public function save(string $u): void {} }
class OrderService { public function save(string $o): void {} }
function make_svc(): UserService { return new UserService(); }
function run(): void {
    $s = make_svc();
    $s->save("u1");
    $o = new OrderService();
    $o->save("o1");
}
"#,
        )],
        "UserService.save",
        "svc.php:7",
        "$o->save(\"o1\")",
    );

    // 5. Kotlin
    assert_lang_disambiguation(
        "kt",
        &[(
            "Svc.kt",
            r#"
class UserService {
    fun save(u: String) {}
}
class OrderService {
    fun save(o: String) {}
}
fun makeSvc(): UserService = UserService()
fun run() {
    val s = makeSvc()
    s.save("u1")
    val o = OrderService()
    o.save("o1")
}
"#,
        )],
        "UserService.save",
        "Svc.kt:11",
        "o.save(\"o1\")",
    );

    // 6. Scala
    assert_lang_disambiguation(
        "scala",
        &[(
            "Svc.scala",
            r#"
class UserService { def save(u: String): Unit = () }
class OrderService { def save(o: String): Unit = () }
object App {
  def makeSvc(): UserService = new UserService()
  def run(): Unit = {
    val s = makeSvc()
    s.save("u1")
    val o = new OrderService()
    o.save("o1")
  }
}
"#,
        )],
        "UserService.save",
        "Svc.scala:8",
        "o.save(\"o1\")",
    );

    // 7. Pascal
    assert_lang_disambiguation(
        "pas",
        &[(
            "Svc.pas",
            r#"
unit Svc;
interface
type
  TUserService = class
    procedure Save(u: Integer);
  end;
  TOrderService = class
    procedure Save(o: Integer);
  end;
implementation
procedure TUserService.Save(u: Integer);
begin
end;
procedure Run;
var
  s: TUserService;
  o: TOrderService;
begin
  s.Save(1);
  o.Save(2);
end;
end.
"#,
        )],
        "TUserService.Save",
        "Svc.pas:20",
        "o.Save(2)",
    );

    // 8. Visual Basic .NET
    assert_lang_disambiguation(
        "vb",
        &[(
            "Svc.vb",
            r#"
Public Class UserService
    Public Sub Save(u As String)
    End Sub
End Class
Public Class OrderService
    Public Sub Save(o As String)
    End Sub
End Class
Public Module Runner
    Public Sub Run(s As UserService, o As OrderService)
        s.Save("u1")
        o.Save("o1")
    End Sub
End Module
"#,
        )],
        "UserService.Save",
        "Svc.vb:12",
        "o.Save(\"o1\")",
    );

    // 9. Ruby
    assert_lang_disambiguation(
        "rb",
        &[(
            "svc.rb",
            r#"
class UserService
  def save(u)
  end
end
class OrderService
  def save(o)
  end
end
def run
  s = UserService.new
  s.save("u1")
  o = OrderService.new
  o.save("o1")
end
"#,
        )],
        "UserService.save",
        "svc.rb:12",
        "o.save(\"o1\")",
    );

    // 10. Swift
    assert_lang_disambiguation(
        "swift",
        &[(
            "Svc.swift",
            r#"
class UserService {
    func save(u: String) {}
}
class OrderService {
    func save(o: String) {}
}
func run() {
    let s = UserService()
    s.save(u: "u1")
    let o = OrderService()
    o.save(o: "o1")
}
"#,
        )],
        "UserService.save",
        "Svc.swift:10",
        "o.save(o: \"o1\")",
    );

    // 11. Dart
    assert_lang_disambiguation(
        "dart",
        &[(
            "svc.dart",
            r#"
class UserService {
  void save(String u) {}
}
class OrderService {
  void save(String o) {}
}
void run() {
  final s = UserService();
  s.save("u1");
  final o = OrderService();
  o.save("o1");
}
"#,
        )],
        "UserService.save",
        "svc.dart:10",
        "o.save(\"o1\")",
    );

    // 12. Lua
    assert_lang_disambiguation(
        "lua",
        &[(
            "svc.lua",
            r#"
local UserService = {}
function UserService:save(u) end
local OrderService = {}
function OrderService:save(o) end
function run()
  local s = UserService.new()
  s:save("u1")
  local o = OrderService.new()
  o:save("o1")
end
"#,
        )],
        "UserService.save",
        "svc.lua:8",
        "o:save(\"o1\")",
    );

    // 13. Elixir
    assert_lang_disambiguation(
        "ex",
        &[(
            "svc.ex",
            r#"
defmodule UserService do
  def save(u), do: u
end
defmodule OrderService do
  def save(o), do: o
end
defmodule Runner do
  alias App.UserService, as: US
  def run(u) do
    US.save(u)
    OrderService.save(u)
  end
end
"#,
        )],
        "UserService.save",
        "svc.ex:11",
        "OrderService.save",
    );

    // 14. Zig
    assert_lang_disambiguation(
        "zig",
        &[(
            "svc.zig",
            r#"
pub const UserService = struct {
    pub fn save(self: *UserService) void {}
};
pub const OrderService = struct {
    pub fn save(self: *OrderService) void {}
};
pub fn run(s: *UserService, o: *OrderService) void {
    s.save();
    o.save();
}
"#,
        )],
        "UserService.save",
        "svc.zig:9",
        "o.save()",
    );
}

#[test]
fn sandbox_enforces_readonly_no_network_no_exec() {
    let bin = haluz_bin();
    let out = Command::new(bin)
        .arg("sandbox-check")
        .output()
        .expect("run sandbox-check");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "sandbox-check failed: stdout={stdout} stderr={stderr}"
    );
    assert!(
        stdout.contains("read: PASS"),
        "missing read pass:\n{stdout}"
    );
    if cfg!(target_os = "macos") {
        assert!(
            stdout.contains("write: DENIED (PASS)"),
            "missing write deny:\n{stdout}"
        );
        assert!(
            stdout.contains("network: DENIED (PASS)"),
            "missing network deny:\n{stdout}"
        );
        assert!(
            stdout.contains("exec: DENIED (PASS)"),
            "missing exec deny:\n{stdout}"
        );
    } else if cfg!(target_os = "linux") {
        assert!(
            stdout.contains("write: DENIED (PASS)"),
            "missing write deny:\n{stdout}"
        );
        assert!(
            stdout.contains("network: DENIED (PASS)") || stdout.contains("network: UNSUPPORTED"),
            "unexpected network probe output:\n{stdout}"
        );
        assert!(
            stdout.contains("exec: DENIED (PASS)"),
            "missing exec deny:\n{stdout}"
        );
    } else if cfg!(target_os = "windows") {
        assert!(
            stdout.contains("write: DENIED (PASS)"),
            "missing write deny:\n{stdout}"
        );
        assert!(
            stdout.contains("network: DENIED (PASS)"),
            "missing network deny:\n{stdout}"
        );
        assert!(
            stdout.contains("exec: DENIED (PASS)"),
            "missing exec deny:\n{stdout}"
        );
        assert!(
            stdout.contains("appcontainer=ACTIVE"),
            "appcontainer not active:\n{stdout}"
        );
        // Policies available on every supported Windows must report APPLIED, so a silent
        // SKIPPED (e.g. a wrong struct size read as ERROR_INVALID_PARAMETER) fails CI.
        for policy in ["dynamic_code", "ext_points", "child_process"] {
            assert!(
                stdout.contains(&format!("{policy}=APPLIED")),
                "mitigation {policy} not applied:\n{stdout}"
            );
        }
    }
}

/// `notifications/cancelled` for a request the server has not started yet drops it without a
/// response, and the requests around it are still answered in order.
#[test]
fn mcp_cancelled_request_gets_no_response() {
    let fx = TempFixture::new("cancel_mcp");
    fx.write("App.java", "class UserService { void save(String u) {} }\n");

    let mut child = Command::new(haluz_bin())
        .arg("mcp")
        .arg(fx.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz mcp <root>");
    let mut stdin = child.stdin.take().expect("stdin");
    let reader = BufReader::new(child.stdout.take().expect("stdout"));

    let call = |id: u32| {
        json!({
            "jsonrpc": "2.0", "id": id, "method": "tools/call",
            "params": { "name": "code_explore", "arguments": { "query": "UserService.save" } }
        })
    };
    let requests = [
        call(1),
        json!({ "jsonrpc": "2.0", "method": "notifications/cancelled",
                "params": { "requestId": 2, "reason": "test" } }),
        call(2),
        call(3),
    ];
    for req in &requests {
        writeln!(stdin, "{req}").expect("write");
    }
    drop(stdin);

    let ids: Vec<Value> = reader
        .lines()
        .map(|l| serde_json::from_str::<Value>(&l.expect("line")).expect("json")["id"].clone())
        .collect();
    assert!(child.wait().expect("wait").success());
    assert_eq!(ids, [json!(1), json!(3)]);
}

#[test]
fn mcp_locked_root_blocks_path_traversal() {
    let fx = TempFixture::new("locked_mcp");
    let outside = TempFixture::new("outside");
    fx.write(
        "App.java",
        r#"
public class UserService {
    public void save(String u) {}
}
class App {
    void run(UserService svc) { svc.save("a"); }
}
"#,
    );

    let bin = haluz_bin();
    let mut child = Command::new(bin)
        .arg("mcp")
        .arg(fx.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz mcp <root>");

    let mut stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let reader = BufReader::new(stdout);

    let requests = [
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "protocolVersion": "2024-11-05" }
        }),
        // Attempt path escape outside locked root -> MUST be rejected!
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "code_explore",
                "arguments": { "query": "UserService.save", "path": outside.path().to_string_lossy() }
            }
        }),
        // Valid query without explicit path (uses locked root) inside kernel sandbox -> MUST work!
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "code_explore",
                "arguments": { "query": "UserService.save", "include_source": false }
            }
        }),
    ];
    for req in &requests {
        writeln!(stdin, "{req}").expect("write");
    }
    stdin.flush().expect("flush");
    drop(stdin);

    let responses: Vec<Value> = reader
        .lines()
        .map(|l| serde_json::from_str(&l.expect("line")).expect("json"))
        .collect();
    let status = child.wait().expect("wait");
    assert!(status.success(), "locked mcp exited with error");
    assert_eq!(responses.len(), 3);

    // Path traversal blocked
    assert_eq!(responses[1]["result"]["isError"], true);
    let err_txt = responses[1]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        err_txt.contains("access denied"),
        "expected access denied, got: {err_txt}"
    );

    // Valid call inside sandbox succeeded
    assert_eq!(responses[2]["result"]["isError"], false);
    let ok_txt = responses[2]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        ok_txt.contains("App.java:6"),
        "expected App.java:6 in:\n{ok_txt}"
    );
}

#[test]
fn unc_paths_blocked_and_no_existence_oracle_outside_root() {
    let fx = TempFixture::new("unc_oracle");
    fx.write("App.java", "class UserService { void save(String u) {} }\n");
    let outside = TempFixture::new("unc_outside");
    outside.write("secret.java", "class Secret { void leak() {} }\n");
    let existing_outside = outside.path().join("secret.java");
    let missing_outside = outside.path().join("does_not_exist.java");
    let unc_path = r"\\127.0.0.1\C$\Windows\win.ini";

    let bin = haluz_bin();

    // 1. Locked MCP: UNC path blocked + existing vs missing outside paths return identical error.
    let mut locked = Command::new(bin)
        .arg("mcp")
        .arg(fx.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz mcp <root>");
    {
        let mut stdin = locked.stdin.take().expect("stdin");
        for req in [
            json!({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": { "protocolVersion": "2024-11-05" }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "code_explore",
                    "arguments": { "query": "save", "path": unc_path }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "code_explore",
                    "arguments": { "query": "leak", "path": existing_outside.to_string_lossy() }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "code_explore",
                    "arguments": { "query": "leak", "path": missing_outside.to_string_lossy() }
                }
            }),
        ] {
            writeln!(stdin, "{req}").expect("write");
        }
    }
    let locked_out = locked.wait_with_output().expect("wait locked");
    assert!(locked_out.status.success());
    let locked_resps: Vec<Value> = String::from_utf8_lossy(&locked_out.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).expect("json"))
        .collect();
    assert_eq!(locked_resps.len(), 4);
    assert_eq!(locked_resps[1]["result"]["isError"], true);
    assert!(
        locked_resps[1]["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or("")
            .contains("access denied")
    );
    assert_eq!(locked_resps[2]["result"]["isError"], true);
    assert_eq!(locked_resps[3]["result"]["isError"], true);
    let err_existing = locked_resps[2]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    let err_missing = locked_resps[3]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert_eq!(
        err_existing, err_missing,
        "existence oracle leak: existing={err_existing:?} missing={err_missing:?}"
    );
    assert!(err_existing.contains("access denied"));
    assert!(
        !err_existing.contains(existing_outside.to_string_lossy().as_ref()),
        "leaked path in error: {err_existing}"
    );

    // 2. Unlocked MCP (`haluz mcp` without root): UNC path is STILL blocked before OS I/O.
    let mut unlocked = Command::new(bin)
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz mcp");
    {
        let mut stdin = unlocked.stdin.take().expect("stdin");
        for req in [
            json!({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": { "protocolVersion": "2024-11-05" }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "code_explore",
                    "arguments": { "query": "save", "path": unc_path }
                }
            }),
        ] {
            writeln!(stdin, "{req}").expect("write");
        }
    }
    let unlocked_out = unlocked.wait_with_output().expect("wait unlocked");
    assert!(unlocked_out.status.success());
    let unlocked_resps: Vec<Value> = String::from_utf8_lossy(&unlocked_out.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).expect("json"))
        .collect();
    assert_eq!(unlocked_resps.len(), 2);
    assert_eq!(unlocked_resps[1]["result"]["isError"], true);
    let unlocked_err = unlocked_resps[1]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    if cfg!(target_os = "windows") {
        assert!(
            unlocked_err.contains("access denied"),
            "expected UNC access denied on Windows, got: {unlocked_err}"
        );
    } else {
        // POSIX has no UNC: `\\127.0.0.1\...` is an ordinary non-existent relative path.
        assert!(
            unlocked_err.contains("path does not exist"),
            "expected missing path error on POSIX, got: {unlocked_err}"
        );
    }
}

#[test]
fn setup_without_args_and_terminal_prints_help() {
    // The Windows double-click prompt must never trigger for scripts/CI (non-terminal stdin).
    let out = Command::new(env!("CARGO_BIN_EXE_haluz-setup"))
        .stdin(Stdio::null())
        .output()
        .expect("run haluz-setup");
    assert!(out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("Usage:"), "{stderr}");
    assert!(!stderr.contains("[Y/n]"), "{stderr}");
}

#[test]
fn reinstall_replaces_binary_while_it_runs() {
    // Windows locks a running exe against overwrite; an AI client may be running haluz during an update.
    let fake_home = TempFixture::new("running_home");
    let h = fake_home.path();
    let bin_name = if cfg!(windows) { "haluz.exe" } else { "haluz" };
    let installed = h.join(".local/bin").join(bin_name);
    let install = || {
        let out = Command::new(env!("CARGO_BIN_EXE_haluz-setup"))
            .args(["install", "--target", "claude-code"])
            .env("HOME", h)
            .env("USERPROFILE", h)
            .env("APPDATA", h.join("AppData/Roaming"))
            .env("LOCALAPPDATA", h.join("AppData/Local"))
            .output()
            .expect("run haluz-setup");
        assert!(
            out.status.success(),
            "install failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    let parked = || {
        fs::read_dir(installed.parent().unwrap())
            .unwrap()
            .filter(|e| {
                let name = e.as_ref().unwrap().file_name();
                name.to_string_lossy().contains(".old.")
            })
            .count()
    };

    install();
    let mut running = Command::new(&installed)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn installed haluz");
    install();
    assert!(installed.is_file());
    assert!(
        running.try_wait().unwrap().is_none(),
        "haluz exited early, so the lock was not exercised"
    );

    running.kill().unwrap();
    running.wait().unwrap();
    // Defender may hold the just-exited exe briefly; cleanup is best effort, so retry.
    let mut left = usize::MAX;
    for _ in 0..10 {
        install();
        left = parked();
        if left == 0 {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(200));
    }
    assert_eq!(left, 0, "parked old binary was not cleaned up");
}

#[test]
fn setup_npx_registers_launcher_and_checks_prerequisites() {
    let fake_home = TempFixture::new("npx_home");
    let h = fake_home.path();
    fake_home.write(".config/opencode/opencode.json", r#"{"mcp":{}}"#);
    fake_home.write(".codex/config.toml", "");
    let (npx, git) = if cfg!(windows) {
        ("tools/npx.cmd", "tools/git.exe")
    } else {
        ("tools/npx", "tools/git")
    };
    fake_home.write(npx, "");
    let run = |args: &[&str], path: &Path| {
        Command::new(env!("CARGO_BIN_EXE_haluz-setup"))
            .args(args)
            .env("HOME", h)
            .env("USERPROFILE", h)
            .env("APPDATA", h.join("AppData/Roaming"))
            .env("LOCALAPPDATA", h.join("AppData/Local"))
            .env_remove("XDG_CONFIG_HOME")
            .env("PATH", path)
            .output()
            .expect("run haluz-setup")
    };
    let targets = ["setup", "--npx", "--target", "claude-code,opencode,codex"];

    // git is missing: refuse instead of writing configs clients cannot start.
    let out = run(&targets, &h.join("tools"));
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("git") && !err.contains("npx)"), "{err}");
    assert!(!h.join(".claude.json").exists());

    fake_home.write(git, "");
    let out = run(&targets, &h.join("tools"));
    assert!(
        out.status.success(),
        "setup --npx failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let (command, args) = if cfg!(windows) {
        (
            "cmd",
            json!(["/c", "npx", "-y", "github:PixCZ/haluz#stable", "mcp"]),
        )
    } else {
        ("npx", json!(["-y", "github:PixCZ/haluz#stable", "mcp"]))
    };
    let claude: Value =
        serde_json::from_str(&fs::read_to_string(h.join(".claude.json")).unwrap()).unwrap();
    assert_eq!(claude["mcpServers"]["haluz"]["command"], command);
    assert_eq!(claude["mcpServers"]["haluz"]["args"], args);
    let opencode: Value = serde_json::from_str(
        &fs::read_to_string(h.join(".config/opencode/opencode.json")).unwrap(),
    )
    .unwrap();
    let mut oc_command = vec![json!(command)];
    oc_command.extend(args.as_array().unwrap().iter().cloned());
    assert_eq!(opencode["mcp"]["haluz"]["command"], json!(oc_command));
    let codex = fs::read_to_string(h.join(".codex/config.toml")).unwrap();
    assert!(
        codex.contains(&format!("command = \"{command}\"\n"))
            && codex.contains("\"github:PixCZ/haluz#stable\", \"mcp\"]"),
        "{codex}"
    );

    let printed = run(&["print-config", "cursor", "--npx"], &h.join("tools"));
    assert!(printed.status.success());
    assert!(String::from_utf8_lossy(&printed.stdout).contains("github:PixCZ/haluz#stable"));

    let install = run(&["install", "--npx"], &h.join("tools"));
    assert_eq!(install.status.code(), Some(2));
    let both = run(&["setup", "--npx", "--bin", "x"], &h.join("tools"));
    assert_eq!(both.status.code(), Some(2));
}

#[test]
fn uninstall_restores_configs_and_removes_files_it_created() {
    let fake_home = TempFixture::new("restore_home");
    let h = fake_home.path();
    // Unsorted keys, in the writer's own pretty format, so a round trip must be byte-identical.
    let settings =
        "{\n  \"model\": \"x\",\n  \"env\": {\n    \"B\": \"1\",\n    \"A\": \"2\"\n  }\n}\n";
    fake_home.write(".claude/settings.json", settings);
    fake_home.write(".claude.json", r#"{"zeta":1,"alpha":2}"#);
    fs::create_dir_all(h.join(".cursor")).unwrap();
    fake_home.write(".codex/config.toml", "");
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_haluz-setup"))
            .args(args)
            .env("HOME", h)
            .env("USERPROFILE", h)
            .env("APPDATA", h.join("AppData/Roaming"))
            .env("LOCALAPPDATA", h.join("AppData/Local"))
            .output()
            .expect("run haluz-setup");
        assert!(
            out.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let targets = "claude-code,cursor,codex";
    let haluz_bin = env!("CARGO_BIN_EXE_haluz");
    let installed = run(&["setup", "--bin", haluz_bin, "--target", targets]);
    assert!(h.join(".cursor/mcp.json").is_file(), "{installed}");
    let claude = fs::read_to_string(h.join(".claude.json")).unwrap();
    assert!(
        claude.find("zeta").unwrap() < claude.find("alpha").unwrap(),
        "key order lost: {claude}"
    );
    if cfg!(windows) {
        assert!(
            installed.contains(r".claude\settings.json"),
            "mixed separators: {installed}"
        );
    }

    run(&["uninstall", "--target", targets]);
    assert_eq!(
        fs::read_to_string(h.join(".claude/settings.json")).unwrap(),
        settings
    );
    assert!(!h.join(".cursor/mcp.json").exists());
    assert!(!h.join(".codex/config.toml").exists());
    let claude: Value =
        serde_json::from_str(&fs::read_to_string(h.join(".claude.json")).unwrap()).unwrap();
    assert_eq!(claude, json!({"zeta": 1, "alpha": 2}));
}

#[test]
fn install_setup_uninstall_in_isolated_home() {
    let fake_home = TempFixture::new("fake_home");
    let h = fake_home.path();

    // Populate mock configs for detected AI clients.
    fake_home.write(
        ".claude.json",
        r#"{"mcpServers":{"other":{"type":"stdio","command":"other-bin"}}}"#,
    );
    fake_home.write(
        ".claude/settings.json",
        r#"{"permissions":{"allow":["Read"]}}"#,
    );
    let (claude_desktop_rel, vscode_rel, insiders_rel, copilot_jb_rel) =
        if cfg!(target_os = "macos") {
            (
                "Library/Application Support/Claude/claude_desktop_config.json",
                "Library/Application Support/Code/User/mcp.json",
                "Library/Application Support/Code - Insiders/User/mcp.json",
                ".config/github-copilot/intellij/mcp.json",
            )
        } else if cfg!(windows) {
            (
                "AppData/Roaming/Claude/claude_desktop_config.json",
                "AppData/Roaming/Code/User/mcp.json",
                "AppData/Roaming/Code - Insiders/User/mcp.json",
                "AppData/Local/github-copilot/intellij/mcp.json",
            )
        } else {
            (
                ".config/Claude/claude_desktop_config.json",
                ".config/Code/User/mcp.json",
                ".config/Code - Insiders/User/mcp.json",
                ".config/github-copilot/intellij/mcp.json",
            )
        };
    fake_home.write(claude_desktop_rel, r#"{"mcpServers":{}}"#);
    fake_home.write(vscode_rel, r#"{"servers":{}}"#);
    fake_home.write(insiders_rel, r#"{"servers":{}}"#);
    fake_home.write(".copilot/mcp-config.json", r#"{"mcpServers":{}}"#);
    fake_home.write(copilot_jb_rel, r#"{"servers":{}}"#);
    fake_home.write(".cursor/mcp.json", r#"{"mcpServers":{}}"#);
    fake_home.write(".codeium/windsurf/mcp_config.json", r#"{"mcpServers":{}}"#);
    fake_home.write(".gemini/settings.json", r#"{"mcpServers":{}}"#);
    fake_home.write(".gemini/config/mcp_config.json", r#"{"mcpServers":{}}"#);
    fake_home.write(
        ".gemini/antigravity/mcp_config.json",
        r#"{"mcpServers":{}}"#,
    );
    fake_home.write(".config/opencode/opencode.json", r#"{"mcp":{}}"#);
    fake_home.write(
        ".codex/config.toml",
        "# user comment\n[mcp_servers.other]\ncommand = \"other\"\nargs = [\"mcp\"]\n",
    );
    fake_home.write(".config/zed/settings.json", r#"{"context_servers":{}}"#);
    fake_home.write(".junie/mcp/mcp.json", r#"{"mcpServers":{}}"#);
    fake_home.write(".jetbrains/mcp/mcp.json", r#"{"mcpServers":{}}"#);
    fake_home.write(".kiro/settings/mcp.json", r#"{"mcpServers":{}}"#);

    let setup_bin = env!("CARGO_BIN_EXE_haluz-setup");
    let haluz_bin = env!("CARGO_BIN_EXE_haluz");
    let bin_rel = if cfg!(windows) {
        ".local/bin/haluz.exe"
    } else {
        ".local/bin/haluz"
    };

    let run_setup_cmd = |args: &[&str]| {
        Command::new(setup_bin)
            .args(args)
            .env("HOME", h)
            .env("USERPROFILE", h)
            .env("APPDATA", h.join("AppData/Roaming"))
            .env("LOCALAPPDATA", h.join("AppData/Local"))
            .env_remove("XDG_CONFIG_HOME")
            .env_remove("COPILOT_HOME")
            .output()
            .expect("run haluz-setup")
    };

    // 1. Dry-run must NOT create binary or modify configs.
    let dry = run_setup_cmd(&["install", "--dry-run"]);
    assert!(
        dry.status.success(),
        "dry-run failed: {}",
        String::from_utf8_lossy(&dry.stderr)
    );
    assert!(!h.join(bin_rel).exists(), "dry-run wrote binary!");
    let claude_after_dry = fs::read_to_string(h.join(".claude.json")).unwrap();
    assert!(
        !claude_after_dry.contains("haluz"),
        "dry-run modified .claude.json!"
    );

    // 2. Real install (under kernel path-whitelisted sandbox) -> copies sibling `haluz` + configures all clients.
    let inst = run_setup_cmd(&["install"]);
    assert!(
        inst.status.success(),
        "install failed: stdout={} stderr={}",
        String::from_utf8_lossy(&inst.stdout),
        String::from_utf8_lossy(&inst.stderr)
    );
    let installed_bin = h.join(bin_rel);
    assert!(installed_bin.exists(), "installed binary missing");

    // Installed `haluz` passes its own sandbox-check!
    let check_installed = Command::new(&installed_bin)
        .arg("sandbox-check")
        .output()
        .expect("run installed sandbox-check");
    assert!(
        check_installed.status.success(),
        "installed haluz failed sandbox-check: stdout={} stderr={}",
        String::from_utf8_lossy(&check_installed.stdout),
        String::from_utf8_lossy(&check_installed.stderr),
    );

    // Idempotent 2nd install must not duplicate Codex TOML sections or Claude allow rules.
    let inst2 = run_setup_cmd(&["install"]);
    assert!(inst2.status.success());

    // `setup --bin` registers the explicit binary path without copying.
    let haluz_bin_str = haluz_bin.to_string();
    let setup_out = run_setup_cmd(&["setup", "--bin", &haluz_bin_str]);
    assert!(
        setup_out.status.success(),
        "setup --bin failed: {}",
        String::from_utf8_lossy(&setup_out.stderr)
    );
    let claude_setup: Value =
        serde_json::from_str(&fs::read_to_string(h.join(".claude.json")).unwrap()).unwrap();
    assert_eq!(
        claude_setup["mcpServers"]["haluz"]["command"].as_str(),
        Some(
            fs::canonicalize(haluz_bin)
                .unwrap()
                .to_string_lossy()
                .as_ref()
        )
    );

    let claude_settings: Value =
        serde_json::from_str(&fs::read_to_string(h.join(".claude/settings.json")).unwrap())
            .unwrap();
    let allow = claude_settings["permissions"]["allow"].as_array().unwrap();
    assert_eq!(
        allow
            .iter()
            .filter(|v| v.as_str() == Some("mcp__haluz__code_explore"))
            .count(),
        1,
        "Claude allow rule missing or duplicated: {claude_settings}"
    );
    assert!(allow.iter().any(|v| v.as_str() == Some("Read")));

    let codex_toml = fs::read_to_string(h.join(".codex/config.toml")).unwrap();
    assert!(codex_toml.contains("# user comment"), "comment lost");
    assert!(
        codex_toml.contains("[mcp_servers.other]"),
        "other server lost"
    );
    assert_eq!(
        codex_toml.matches("[mcp_servers.haluz]").count(),
        1,
        "duplicate TOML section:\n{codex_toml}"
    );

    for json_rel in [
        ".claude.json",
        claude_desktop_rel,
        vscode_rel,
        insiders_rel,
        ".copilot/mcp-config.json",
        copilot_jb_rel,
        ".cursor/mcp.json",
        ".codeium/windsurf/mcp_config.json",
        ".gemini/settings.json",
        ".gemini/config/mcp_config.json",
        ".gemini/antigravity/mcp_config.json",
        ".config/zed/settings.json",
        ".junie/mcp/mcp.json",
        ".jetbrains/mcp/mcp.json",
        ".kiro/settings/mcp.json",
    ] {
        let raw = fs::read_to_string(h.join(json_rel)).unwrap();
        assert!(raw.contains("haluz"), "{json_rel} missing haluz:\n{raw}");
    }

    let vscode: Value =
        serde_json::from_str(&fs::read_to_string(h.join(vscode_rel)).unwrap()).unwrap();
    assert_eq!(vscode["servers"]["haluz"]["type"], "stdio");

    let copilot_cli: Value =
        serde_json::from_str(&fs::read_to_string(h.join(".copilot/mcp-config.json")).unwrap())
            .unwrap();
    assert_eq!(copilot_cli["mcpServers"]["haluz"]["type"], "stdio");
    assert_eq!(copilot_cli["mcpServers"]["haluz"]["tools"], json!(["*"]));

    let copilot_jb: Value =
        serde_json::from_str(&fs::read_to_string(h.join(copilot_jb_rel)).unwrap()).unwrap();
    assert_eq!(copilot_jb["servers"]["haluz"]["type"], "stdio");

    let opencode: Value = serde_json::from_str(
        &fs::read_to_string(h.join(".config/opencode/opencode.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(opencode["mcp"]["haluz"]["type"], "local");
    assert_eq!(opencode["mcp"]["haluz"]["enabled"], true);

    // 3. Uninstall -> removes haluz from all clients and deletes ~/.local/bin/haluz, preserving others.
    let uninst = run_setup_cmd(&["uninstall"]);
    assert!(uninst.status.success());
    assert!(!installed_bin.exists(), "binary was not deleted");

    let claude_after: Value =
        serde_json::from_str(&fs::read_to_string(h.join(".claude.json")).unwrap()).unwrap();
    assert!(claude_after["mcpServers"].get("haluz").is_none());
    assert_eq!(claude_after["mcpServers"]["other"]["command"], "other-bin");

    let claude_settings_after: Value =
        serde_json::from_str(&fs::read_to_string(h.join(".claude/settings.json")).unwrap())
            .unwrap();
    let allow_after = claude_settings_after["permissions"]["allow"]
        .as_array()
        .unwrap();
    assert!(!allow_after.iter().any(|v| v == "mcp__haluz__code_explore"));
    assert!(allow_after.iter().any(|v| v == "Read"));

    let codex_after = fs::read_to_string(h.join(".codex/config.toml")).unwrap();
    assert!(!codex_after.contains("[mcp_servers.haluz]"));
    assert!(codex_after.contains("[mcp_servers.other]"));

    for emptied_rel in [
        vscode_rel,
        ".copilot/mcp-config.json",
        copilot_jb_rel,
        ".gemini/config/mcp_config.json",
        ".config/opencode/opencode.json",
    ] {
        // These held nothing but haluz, so uninstall deletes them instead of leaving `{}`.
        assert!(
            !h.join(emptied_rel).exists(),
            "{emptied_rel} was left behind"
        );
    }
}

#[test]
fn installer_copilot_opencode_jsonc_targets_and_resilience() {
    let fake_home = TempFixture::new("fake_home_jsonc");
    let h = fake_home.path();
    let xdg = h.join("custom_xdg");
    let copilot_custom = h.join("custom_copilot");

    fake_home.write(
        "custom_xdg/opencode/opencode.jsonc",
        r#"{
  // Keep URL inside string intact:
  "$schema": "https://opencode.ai/config.json",
  /* block comment */
  "mcp": {
    "other": { "type": "local", "command": ["other"], },
  },
}"#,
    );
    fake_home.write(
        "custom_xdg/github-copilot/intellij/mcp.json",
        r#"{
  // reference: https://docs.github.com/en/copilot
  "servers": {
    "spring-docs": { "type": "stdio", "command": "npx", "args": [] },
  },
}"#,
    );
    fake_home.write(".cursor/mcp.json", "{ broken json");

    let setup_bin = env!("CARGO_BIN_EXE_haluz-setup");
    let haluz_bin = env!("CARGO_BIN_EXE_haluz");

    // 1. --target copilot writes all platform-supported Copilot variants (even if VS Code dir didn't exist yet)
    // and respects COPILOT_HOME + XDG_CONFIG_HOME.
    let copilot_out = Command::new(setup_bin)
        .args(["setup", "--bin", haluz_bin, "--target", "copilot"])
        .env("HOME", h)
        .env("USERPROFILE", h)
        .env("APPDATA", h.join("AppData/Roaming"))
        .env("LOCALAPPDATA", h.join("AppData/Local"))
        .env("XDG_CONFIG_HOME", &xdg)
        .env("COPILOT_HOME", &copilot_custom)
        .output()
        .expect("setup --target copilot");
    assert!(
        copilot_out.status.success(),
        "copilot target failed: {}",
        String::from_utf8_lossy(&copilot_out.stderr)
    );

    let cli_cfg: Value =
        serde_json::from_str(&fs::read_to_string(copilot_custom.join("mcp-config.json")).unwrap())
            .unwrap();
    assert_eq!(cli_cfg["mcpServers"]["haluz"]["tools"], json!(["*"]));

    let jb_cfg: Value = serde_json::from_str(
        &fs::read_to_string(xdg.join("github-copilot/intellij/mcp.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(jb_cfg["servers"]["haluz"]["type"], "stdio");
    assert_eq!(jb_cfg["servers"]["spring-docs"]["command"], "npx");

    // 2. Broken Cursor JSON must NOT block OpenCode JSONC setup!
    let auto_out = Command::new(setup_bin)
        .args(["setup", "--bin", haluz_bin])
        .env("HOME", h)
        .env("USERPROFILE", h)
        .env("APPDATA", h.join("AppData/Roaming"))
        .env("LOCALAPPDATA", h.join("AppData/Local"))
        .env("XDG_CONFIG_HOME", &xdg)
        .env("COPILOT_HOME", &copilot_custom)
        .output()
        .expect("setup with broken cursor");
    assert!(auto_out.status.success());
    let stdout = String::from_utf8_lossy(&auto_out.stdout);
    assert!(
        stdout.contains("[error] Cursor:"),
        "expected cursor error:\n{stdout}"
    );

    let opencode: Value =
        serde_json::from_str(&fs::read_to_string(xdg.join("opencode/opencode.jsonc")).unwrap())
            .unwrap();
    assert_eq!(opencode["$schema"], "https://opencode.ai/config.json");
    assert_eq!(opencode["mcp"]["haluz"]["type"], "local");
    assert_eq!(opencode["mcp"]["haluz"]["enabled"], true);
    assert_eq!(opencode["mcp"]["other"]["command"], json!(["other"]));

    // 3. print-config works inside read-only sandbox for opencode and copilot variants.
    let print_out = Command::new(setup_bin)
        .args(["print-config", "copilot", "--bin", haluz_bin])
        .env("HOME", h)
        .env("USERPROFILE", h)
        .env("XDG_CONFIG_HOME", &xdg)
        .env("COPILOT_HOME", &copilot_custom)
        .output()
        .expect("print-config copilot");
    assert!(print_out.status.success());
    let printed = String::from_utf8_lossy(&print_out.stdout);
    assert!(printed.contains("VS Code (Copilot)"), "{printed}");
    assert!(printed.contains("GitHub Copilot CLI"), "{printed}");
    assert!(printed.contains("GitHub Copilot (JetBrains)"), "{printed}");

    let print_oc = Command::new(setup_bin)
        .args(["print-config", "opencode", "--bin", haluz_bin])
        .env("HOME", h)
        .env("USERPROFILE", h)
        .env("XDG_CONFIG_HOME", &xdg)
        .output()
        .expect("print-config opencode");
    assert!(print_oc.status.success());
    let printed_oc = String::from_utf8_lossy(&print_oc.stdout);
    assert!(printed_oc.contains("opencode.jsonc"), "{printed_oc}");
    assert!(printed_oc.contains("\"enabled\": true"), "{printed_oc}");

    // 4. Uninstall with --target opencode removes haluz from opencode.jsonc cleanly.
    let uninst = Command::new(setup_bin)
        .args(["uninstall", "--target", "opencode"])
        .env("HOME", h)
        .env("USERPROFILE", h)
        .env("XDG_CONFIG_HOME", &xdg)
        .output()
        .expect("uninstall opencode");
    assert!(uninst.status.success());
    let opencode_after: Value =
        serde_json::from_str(&fs::read_to_string(xdg.join("opencode/opencode.jsonc")).unwrap())
            .unwrap();
    assert!(opencode_after["mcp"].get("haluz").is_none());
    assert!(opencode_after["mcp"].get("other").is_some());
}

#[test]
fn cli_json_and_ndjson_app_mode() {
    let fx = TempFixture::new("json_api");
    let outside = TempFixture::new("json_outside");
    fx.write(
        "Svc.java",
        r#"
public class UserService {
    public void save(User u) {}
    public void save(String s, int n) {}
}
public class OrderService {
    public void save(Order o) {}
}
class Caller {
    void run(UserService us, OrderService os, User u, Order o) {
        us.save(u);
        us.save("x", 1);
        os.save(o);
    }
}
"#,
    );

    let bin = haluz_bin();

    // 1. One-shot `--query ... --json` with source
    let out1 = Command::new(bin)
        .args(["--query", "UserService.save(User)", "--path"])
        .arg(fx.path())
        .arg("--json")
        .output()
        .expect("run --json");
    assert!(
        out1.status.success(),
        "--json failed: {}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let parsed1: Value = serde_json::from_slice(&out1.stdout).expect("valid JSON");
    assert_eq!(parsed1["total_defs"], 1);
    assert_eq!(parsed1["total_calls"], 1);
    assert_eq!(parsed1["filtered_out"], 2);
    assert_eq!(parsed1["defs"][0]["name"], "save");
    assert_eq!(parsed1["defs"][0]["owner_type"], "UserService");
    assert!(parsed1["defs"][0]["source"].as_str().is_some());
    assert_eq!(parsed1["calls"][0]["line"], 11);
    assert_eq!(parsed1["calls"][0]["confidence"], "exact");

    // 2. `--no-source --json` omits `source`
    let out2 = Command::new(bin)
        .args(["--query", "UserService.save(User)", "--path"])
        .arg(fx.path())
        .args(["--no-source", "--json"])
        .output()
        .expect("run --no-source --json");
    assert!(out2.status.success());
    let parsed2: Value = serde_json::from_slice(&out2.stdout).expect("valid JSON");
    assert!(parsed2["defs"][0].get("source").is_none());

    // 3. `haluz json <ROOT>` NDJSON streaming mode (sandboxed + locked root)
    let mut child = Command::new(bin)
        .arg("json")
        .arg(fx.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz json");

    let mut stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let reader = BufReader::new(stdout);

    writeln!(
        stdin,
        "{}",
        json!({ "id": "req-1", "query": "UserService.save(User)", "include_source": false })
    )
    .expect("write 1");
    writeln!(
        stdin,
        "{}",
        json!({ "id": 2, "query": "UserService.save", "path": outside.path().to_string_lossy() })
    )
    .expect("write 2");
    writeln!(stdin, "{{not-valid-json").expect("write 3");
    writeln!(
        stdin,
        "{}",
        json!({ "id": 4, "query": "OrderService.save" })
    )
    .expect("write 4");
    stdin.flush().expect("flush");
    drop(stdin);

    let responses: Vec<Value> = reader
        .lines()
        .map(|l| serde_json::from_str(&l.expect("line")).expect("json line"))
        .collect();
    let status = child.wait().expect("wait");
    assert!(status.success(), "haluz json exited with failure");
    assert_eq!(responses.len(), 4);

    assert_eq!(responses[0]["id"], "req-1");
    assert_eq!(responses[0]["total_calls"], 1);
    assert!(responses[0].get("error").is_none());

    assert_eq!(responses[1]["id"], 2);
    assert!(
        responses[1]["error"]
            .as_str()
            .unwrap_or("")
            .contains("access denied")
    );

    assert!(
        responses[2]["error"]
            .as_str()
            .unwrap_or("")
            .contains("Invalid JSON")
    );

    assert_eq!(responses[3]["id"], 4);
    assert_eq!(responses[3]["total_calls"], 1);
    assert_eq!(responses[3]["calls"][0]["line"], 13);
}

#[test]
fn cli_rows_and_locations_only_snippets() {
    let fx = TempFixture::new("cli_rows");
    fx.write(
        "Use.java",
        "class Item { void run() {} }\nclass Box { Item getOnly() { return null; } }\nclass Use {\n    void go(Item i) {\n        i.run();\n        unknown().getOnly().run();\n    }\n}\n",
    );
    fx.write(
        "src/test/java/ItemTest.java",
        "class ItemTest {\n    void t(Item i) {\n        i.run();\n    }\n}\n",
    );
    let run = |args: &[&str]| {
        let out = Command::new(haluz_bin())
            .args(args)
            .arg("--path")
            .arg(fx.path())
            .output()
            .expect("run haluz");
        assert!(out.status.success(), "{args:?} failed: {out:?}");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };

    // The rows alone, the tests' among them.
    assert_eq!(
        run(&["-q", "Item.run", "--rows"]),
        "Use.java:5 in `Use.go` [exact: Item (param)]\n\
         Use.java:6 in `Use.go` [probable: Item (inferred via getOnly())]\n\
         src/test/java/ItemTest.java:3 in `ItemTest.t` [exact: Item (param)]\n"
    );
    assert_eq!(run(&["-q", "Use.go", "--rows"]), "");

    // Locations only: a snippet under the probable row only; with source, under every row.
    let exact = "[exact: Item (param)]\n- Use.java:5 in `Use.go`\n[probable";
    let probable = "[probable: Item (inferred via getOnly())]\n- Use.java:6 in `Use.go`\n  unknown().getOnly().run();\n";
    let locations = run(&["-q", "Item.run", "--no-source"]);
    assert!(
        locations.contains(exact)
            && locations.contains(probable)
            && locations.ends_with(
                "[exact: Item (param)]\n- src/test/java/ItemTest.java:3 in `ItemTest.t`\n"
            ),
        "{locations}"
    );
    // A literal match's line is the answer.
    let literal = run(&["-q", "\"getOnly().run\"", "--no-source"]);
    assert!(
        literal.contains(
            "[exact: literal match]\n- Use.java:6 in `Use.go`\n  unknown().getOnly().run();\n"
        ),
        "{literal}"
    );
    let full = run(&["-q", "Item.run"]);
    assert!(
        full.contains("[exact: Item (param)]\n- Use.java:5 in `Use.go`\n  i.run();\n[probable")
            && full.contains(probable)
            && full.contains("- src/test/java/ItemTest.java:3 in `ItemTest.t`\n  i.run();\n"),
        "{full}"
    );
    // Definitions only: the uses are counted in the heading, not listed.
    let defs = run(&["-q", "Item.run", "--no-calls", "--no-source"]);
    assert!(
        defs.contains("## Defs") && defs.contains("call(s)") && !defs.contains("Use.java:5"),
        "{defs}"
    );

    let both = Command::new(haluz_bin())
        .args(["-q", "Item.run", "--rows", "--json", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    assert_eq!(both.status.code(), Some(2));
    assert!(both.stdout.is_empty());
}

#[test]
fn a_cut_list_keeps_calls_before_reads_of_a_variable_of_the_name() {
    let fx = TempFixture::new("cut_calls_first");
    fx.write(
        "a.js",
        "const request = require('@pkg/request');\nregister(request);\nregister(request);\n",
    );
    fx.write("z.js", "function request() {}\nrequest();\n");
    let out = Command::new(haluz_bin())
        .args(["-q", "request", "--rows", "--max-results", "1", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.starts_with("z.js:2 "), "{stdout}");
}

#[test]
fn cli_rows_truncation_impact_and_config_lines() {
    let fx = TempFixture::new("cli_rows_more");
    fx.write(
        "Use.java",
        "class Item { void run() {} }\nclass Use {\n    void go(Item i) {\n        i.run();\n        i.run();\n        i.run();\n    }\n}\n",
    );
    fx.write(
        "application.yml",
        "spring:\n  datasource:\n    url: jdbc:h2\napp:\n  db: ${spring.datasource.url}\n",
    );
    let run = |args: &[&str]| {
        Command::new(haluz_bin())
            .args(args)
            .arg("--path")
            .arg(fx.path())
            .output()
            .expect("run haluz")
    };

    // stdout keeps the rows alone; stderr says that more exist.
    let out = run(&["-q", "Item.run", "--rows", "--max-results", "1"]);
    assert!(out.status.success(), "{out:?}");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(stdout, "Use.java:4 in `Use.go` [exact: Item (param)]\n");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("2 more calls truncated by max_results=1"),
        "{stderr}"
    );

    // Impact has no rows-only form.
    let out = run(&["-q", "impact Item.run", "--rows"]);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("--rows"));

    // A configuration file's use of a key keeps its line, as a literal match does.
    let out = run(&["-q", "spring.datasource.url", "--no-source"]);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        text.contains("[exact: config reference]\n")
            && text.contains("\n  db: ${spring.datasource.url}\n"),
        "{text}"
    );
}

#[test]
fn type_usages_show_implementations_fields_params_locals_and_clean_source() {
    let fx = TempFixture::new("type_usages");
    fx.write(
        "src/data/TaskRepository.kt",
        r#"
package data

interface TaskRepository {
    fun getTasks(): List<String>
    fun createTask(title: String): String
}
"#,
    );
    fx.write(
        "src/data/DefaultTaskRepository.kt",
        r#"
package data

// TaskRepository comment that must not appear in usages
class DefaultTaskRepository : TaskRepository {
    override fun getTasks(): List<String> = emptyList()
    override fun createTask(title: String): String = title
}
"#,
    );
    fx.write(
        "src/ui/TasksViewModel.kt",
        r#"
package ui

import data.TaskRepository as RepoAlias

class TasksViewModel(private val repo: RepoAlias) {
    fun load(extra: TaskRepository): RepoAlias {
        val localRepo: TaskRepository = extra
        return localRepo
    }
}
"#,
    );
    fx.write(
        "src/test/TasksViewModelTest.kt",
        r#"
package test

import data.TaskRepository

class FakeRepo : TaskRepository {
    override fun getTasks(): List<String> = emptyList()
    override fun createTask(title: String): String = title
}
"#,
    );

    let out = run_explore(fx.path(), "TaskRepository");
    assert!(out.contains("## Usages"), "missing Usages section:\n{out}");
    assert!(
        out.contains("DefaultTaskRepository.kt:5"),
        "implements missing:\n{out}"
    );
    assert!(
        out.contains("[exact: implements]"),
        "implements reason missing:\n{out}"
    );
    assert!(
        out.contains("TasksViewModel.kt:6"),
        "field injection missing:\n{out}"
    );
    assert!(
        out.contains("[exact: field]"),
        "field reason missing:\n{out}"
    );
    assert!(
        out.contains("TasksViewModel.kt:7"),
        "param/return missing:\n{out}"
    );
    assert!(
        out.contains("TasksViewModel.kt:8"),
        "local binding missing:\n{out}"
    );
    assert!(out.contains("## Tests"), "test section missing:\n{out}");
    assert!(
        out.contains("TasksViewModelTest.kt:6"),
        "test impl missing:\n{out}"
    );
    assert!(
        !out.contains("TaskRepository comment that must not appear"),
        "comment noise leaked:\n{out}"
    );
    assert!(
        !out.contains("import data.TaskRepository as RepoAlias"),
        "import noise leaked:\n{out}"
    );
    assert!(
        out.contains("interface TaskRepository {"),
        "clean interface source missing:\n{out}"
    );
}

#[test]
fn rust_macro_calls_and_tests_section_split() {
    let fx = TempFixture::new("rust_macros");
    fx.write(
        "crates/globset/src/lib.rs",
        r#"
pub struct GlobSet;

impl GlobSet {
    pub fn is_match(&self, path: &str) -> bool {
        !path.is_empty()
    }
}

pub fn check_prod(globs: &GlobSet, p: &str) -> bool {
    globs.is_match(p)
}
"#,
    );
    fx.write(
        "crates/globset/tests/serde_impl_test.rs",
        r#"
use globset::GlobSet;

fn make_set() -> GlobSet {
    GlobSet
}

#[test]
fn glob_set_deserialize() {
    let set: GlobSet = make_set();
    assert!(set.is_match("src/lib.rs"));
    assert!(!set.is_match("Cargo.lock"));
}
"#,
    );

    let out = run_explore(fx.path(), "GlobSet.is_match");
    assert!(out.contains("## Calls"), "missing prod Calls:\n{out}");
    assert!(out.contains("lib.rs:11"), "missing prod call:\n{out}");
    assert!(out.contains("## Tests"), "missing Tests section:\n{out}");
    assert!(
        out.contains("serde_impl_test.rs:11"),
        "missing first macro test call:\n{out}"
    );
    assert!(
        out.contains("serde_impl_test.rs:12"),
        "missing second macro test call:\n{out}"
    );
    assert!(
        out.contains("[exact: GlobSet (local)]"),
        "macro call receiver not resolved:\n{out}"
    );
}

#[test]
fn vb_dotnet_real_world_bom_region_implements_with_and_rem_safety() {
    let fx = TempFixture::new("vb_real");
    fx.write(
        "UserDataBase.vb",
        "\u{feff}' Header comment
Imports System.Threading
Imports UStates = App.UserMedia.States

Namespace API.Base
    Friend MustInherit Class UserDataBase : Implements IUserData, IThrower
#Region \"Events\"
        Private ReadOnly Responser As MyClient
        Friend Sub RemoveHandlers()
            RemoveHandler SomeObj.Changed, AddressOf OnChanged
        End Sub
#End Region
        Protected Sub DownloadData()
            DownloadContent(CancellationToken.None)
        End Sub
        Protected MustOverride Sub DownloadContent(ByVal Token As CancellationToken)
        Protected Sub DownloadContentDefault(ByVal Token As CancellationToken)
        End Sub
    End Class

    Friend Class TwitterUser : Inherits UserDataBase
        Protected Overrides Sub DownloadContent(ByVal Token As CancellationToken)
            With Responser : .Mode = 1 : .ResetStatus() : End With
            DownloadContentDefault(Token)
            DoBar()
        End Sub
        Private Sub DoBar()
        End Sub
    End Class
End Namespace
",
    );

    let udb = run_explore(fx.path(), "UserDataBase");
    assert!(
        udb.contains("type UserDataBase : IUserData, IThrower"),
        "UserDataBase type or supertypes missing:\n{udb}"
    );
    assert!(
        udb.contains("TwitterUser") && udb.contains("[exact: implements]"),
        "TwitterUser inheritance missing:\n{udb}"
    );
    assert!(
        udb.contains("RemoveHandlers"),
        "RemoveHandlers truncated by REM rule:\n{udb}"
    );

    let dc = run_explore(fx.path(), "DownloadContent");
    assert!(
        dc.contains("UserDataBase.vb:16") && dc.contains("UserDataBase.vb:22"),
        "DownloadContent defs missing:\n{dc}"
    );
    assert!(
        dc.contains("UserDataBase.vb:14 in `UserDataBase.DownloadData`"),
        "DownloadContent bare call missing:\n{dc}"
    );
    assert!(
        dc.contains("- this file: DownloadContentDefault():17"),
        "DownloadContentDefault mangled:\n{dc}"
    );
    assert!(
        !dc.contains(".wnloadContent") && !dc.contains("- wnloadContent"),
        "Do prefix stripped from DownloadContentDefault:\n{dc}"
    );

    let db = run_explore(fx.path(), "DoBar");
    assert!(
        db.contains("UserDataBase.vb:25 in `TwitterUser.DownloadContent`"),
        "bare DoBar() call missing:\n{db}"
    );

    let db_ci = run_explore(fx.path(), "dobar");
    // VB names match in any case: `dobar` finds `DoBar` and its call directly.
    assert!(
        db_ci.contains("[TwitterUser] `Private Sub DoBar()`")
            && db_ci.contains("UserDataBase.vb:25 in `TwitterUser.DownloadContent`"),
        "case-insensitive match for DoBar not followed:\n{db_ci}"
    );
}

#[test]
fn windows_1250_legacy_encoding_fallback() {
    let fx = TempFixture::new("cp1250");
    // Write raw Windows-1250 bytes: "' Příliš žluťoučký kůň\r\n" + VB class
    let mut bytes: Vec<u8> = Vec::new();
    bytes.extend_from_slice(b"' P\xF8\xEDli\x9A \x9Elu\x9Dou\xE8k\xFD k\xF9\xF2\r\n");
    bytes.extend_from_slice(
        b"Public Class LegacyService\r\n    Public Sub Run()\r\n        Process()\r\n    End Sub\r\n    Public Sub Process()\r\n    End Sub\r\nEnd Class\r\n",
    );
    fs::write(fx.path().join("Legacy.vb"), bytes).expect("write cp1250 file");

    let out = run_explore(fx.path(), "LegacyService.Process");
    assert!(
        out.contains("Legacy.vb:6-7 [LegacyService]"),
        "CP1250 file def missing:\n{out}"
    );
    assert!(
        out.contains("Legacy.vb:4 in `LegacyService.Run`"),
        "CP1250 file call missing:\n{out}"
    );
    // A line range reads the file the same way.
    let out = run_explore(fx.path(), "Legacy.vb:1-2");
    assert!(
        out.contains("   1: ' Příliš žluťoučký kůň\n   2: Public Class LegacyService\n"),
        "CP1250 line range:\n{out}"
    );
}

/// A capitalized stop word is searched where the rest of the query was: a definition outside
/// the directory asked for stays out, and so does a merely similar name.
#[test]
fn a_stop_word_is_searched_in_the_scope_of_its_query() {
    let fx = TempFixture::new("stop_scope");
    fx.write(".git/HEAD", "ref: refs/heads/main\n");
    fx.write(
        "sub/s.go",
        "package s\n\nfunc Store() {}\n\nfunc GetUser() {}\n",
    );
    fx.write("other/o.go", "package o\n\nfunc Find() {}\n");
    let out = run_explore(&fx.path().join("sub"), "Store Find");
    assert!(
        out.contains("`func Store()`")
            && !out.contains("other/o.go")
            && out.contains("read as filler: `Find`"),
        "outside the scope:\n{out}"
    );
    let out = run_explore(&fx.path().join("sub"), "Store Get");
    assert!(
        !out.contains("GetUser()`") && out.contains("read as filler: `Get`"),
        "a similar name:\n{out}"
    );
    let out = run_explore(fx.path(), "Store Find");
    assert!(
        out.contains("`func Store()`")
            && out.contains("`func Find()`")
            && !out.contains("read as filler"),
        "inside the scope:\n{out}"
    );
    // Beside its type the word is that type's member, not every definition of the name.
    fx.write(
        "sub/r.go",
        "package s\n\ntype Repo struct{}\n\nfunc (r *Repo) Find() {}\n\nfunc use(r *Repo) { r.Find() }\n",
    );
    let out = run_explore(fx.path(), "Repo Find");
    assert!(
        out.contains("sub/r.go:7 in `use`")
            && !out.contains("other/o.go")
            && !out.contains("read as filler"),
        "a member of the listed type:\n{out}"
    );
}

/// What a client meets: an outline's owner once per run, a line range, a name dropped as a
/// filler word, a component's other spelling, two unknown receivers on one line.
#[test]
fn outline_runs_line_ranges_and_notes_on_how_a_query_was_read() {
    let fx = TempFixture::new("client_notes");
    fx.write(
        "src/Svc.java",
        "class Svc {\n    void save(int n) {}\n    void find(int n) {}\n    void run() {\n        save(1);\n        find(2);\n    }\n}\n\nvoid helper() {}\n",
    );
    fx.write(
        "src/shapes.ts",
        "class Sq { area() { return 1; } }\nclass Tri { area() { return 2; } }\nexport function sum(a, b) { return a.area() + b.area(); }\nexport function one(q: Sq) { return q.area(); }\n",
    );
    fx.write(
        "web/UserCard.vue",
        "<template><div>x</div></template>\n<script setup lang=\"ts\">\nconst n = 1\n</script>\n",
    );
    fx.write(
        "web/Page.vue",
        "<template><UserCard /></template>\n<script setup lang=\"ts\">\nimport UserCard from \"./UserCard.vue\"\n</script>\n",
    );
    let locations = |query: &str| {
        explore(&ExploreRequest {
            query: query.to_string(),
            path: fx.path().to_path_buf(),
            max_results: 50,
            include_source: false,
        })
        .expect("explore succeeds")
    };

    // The owner on its own line, once per run; `[top-level]` ends an owner's run; one line
    // of a definition is one number.
    let out = locations("src/Svc.java");
    assert!(
        out.contains(
            "\n- 1-8 `type Svc`\n[Svc]\n- 2 method save\n- 3 method find\n- 4-7 method run\n[top-level]\n- 10 method helper\n"
        ),
        "outline runs:\n{out}"
    );
    // Outside an outline the owner stays on the row, beside the path.
    let out = locations("Svc.save");
    assert!(
        out.contains("src/Svc.java:2 [Svc] `void save(int n)`"),
        "{out}"
    );

    // A line range, which an outline's rows invite, gives the definitions on those lines.
    let out = locations("src/Svc.java:3-5");
    assert!(
        out.starts_with("# src/Svc.java — 3 def(s)")
            && out.contains("> Note: lines 3-5: the definitions there")
            && out.contains("\n- 3 method find\n- 4-7 method run\n")
            && !out.contains("method save")
            && !out.contains("helper"),
        "line range:\n{out}"
    );
    let out = locations("src/Svc.java:10");
    assert!(
        out.contains("> Note: line 10: ") && out.contains("\n- 10 method helper\n"),
        "one line:\n{out}"
    );
    // A file that is not there says so, as it does without the lines.
    let missing = explore(&ExploreRequest {
        query: "src/Nope.java:3".to_string(),
        path: fx.path().to_path_buf(),
        max_results: 50,
        include_source: false,
    });
    assert_eq!(
        missing.err().as_deref(),
        Some("file not found: `src/Nope.java`")
    );
    // `:0` is the first line, a reversed range is read in order.
    let out = locations("src/Svc.java:5-0");
    assert!(
        out.contains("> Note: lines 1-5: ") && out.contains("method save"),
        "range edges:\n{out}"
    );
    // With source the lines themselves follow, and a long range says where it goes on.
    let read = |query: &str| {
        explore(&ExploreRequest {
            query: query.to_string(),
            path: fx.path().to_path_buf(),
            max_results: 50,
            include_source: true,
        })
        .expect("explore succeeds")
    };
    let out = read("src/Svc.java:2-3");
    assert!(
        out.contains("## Source\n### src/Svc.java\n   2: ")
            && out.contains("\n   3: ")
            && !out.contains("\n   4: ")
            && !out.contains("> Note"),
        "lines read:\n{out}"
    );
    let out = read("src/Svc.java:900-901");
    assert!(
        out.contains("> Note: lines 900-901: `src/Svc.java` has ") && !out.contains("## Source"),
        "past the end:\n{out}"
    );
    // A template's tag is one row of its file's outline, whatever spellings it answers to.
    let out = locations("web/Page.vue");
    assert!(out.contains(", 1 call(s)"), "one row a tag:\n{out}");
    let rows: String = (0..300).map(|i| format!("fn g{i}() {{}}\n")).collect();
    fx.write("src/long.rs", &rows);
    let out = read("src/long.rs:10-290");
    assert!(
        out.contains("> Note: lines 10-290: 10-209 shown; the rest is `src/long.rs:210-290`")
            && out.contains("\n 209: fn g208() {}\n")
            && !out.contains("\n 210: "),
        "a long range:\n{out}"
    );

    // In a list of names a capitalized stop word that names a definition is searched like the
    // rest; a lower-case one, one that names nothing and the word a request opens with are
    // said to be left out.
    fx.write("src/q.go", "package q\n\nfunc Find() {}\n");
    let out = locations("save Find");
    assert!(
        out.starts_with("# save Find — 2 def(s)")
            && out.contains("`void save(int n)`")
            && out.contains("`func Find()`")
            && !out.contains("read as filler"),
        "a stop word that is a name:\n{out}"
    );
    let out = locations("save find");
    assert!(
        out.contains("> Note: not searched, read as filler: `find`; ask for one alone")
            && out.contains("`void save(int n)`")
            && !out.contains("`void find(int n)`"),
        "a lower-case stop word:\n{out}"
    );
    let out = locations("save Show");
    assert!(
        out.contains("read as filler: `Show`"),
        "no such name:\n{out}"
    );
    let out = locations("save show");
    assert!(
        out.contains("> Note: not searched, read as filler: `show`; ask for one alone")
            && out.contains("`void save(int n)`"),
        "filler note:\n{out}"
    );
    let out = locations("find save");
    assert!(
        out.contains("> Note: not searched, read as filler: `find`; ask for one alone")
            && !out.contains("`void find(int n)`"),
        "a request:\n{out}"
    );
    // Past the outline's 200 rows too: the lines are picked before the cut.
    let fns: String = (0..300).map(|i| format!("fn f{i}() {{}}\n")).collect();
    fx.write("src/big.rs", &fns);
    let out = locations("src/big.rs:250-251");
    assert!(
        out.contains("\n- 250 function f249\n- 251 function f250\n") && out.contains("2 def(s)"),
        "range past the outline's cut:\n{out}"
    );

    // A word the answer lists was searched (a single name beside its file).
    for quiet in [
        "where is save used",
        "Svc.find",
        "find",
        "\"find\"",
        "src/Svc.java find",
    ] {
        let out = locations(quiet);
        assert!(!out.contains("read as filler"), "`{quiet}`:\n{out}");
    }

    // Vue: `<user-card>` is `<UserCard>`.
    let out = locations("<user-card>");
    assert!(
        out.starts_with("# UserCard — ")
            && out.contains("> Note: no `user-card`; showing `UserCard`")
            && out.contains("web/Page.vue:1"),
        "kebab tag:\n{out}"
    );

    // No component: a class `MaxResults` is not what `max-results` spells.
    fx.write("src/MaxResults.java", "class MaxResults {}\n");
    let out = locations("max-results");
    assert!(out.contains("0 def(s)") && !out.contains("> Note"), "{out}");

    // Two calls on one line count twice in the header and say so on the row.
    let out = locations("Sq.area");
    assert!(
        out.contains("2 on a receiver of unknown type") && out.contains("src/shapes.ts:3 x2\n"),
        "unknown receivers:\n{out}"
    );
}

#[test]
fn file_outline_did_you_mean_and_path_traversal_guard() {
    let fx = TempFixture::new("outline_suggest");
    let outside = TempFixture::new("outline_outside");
    outside.write("Secret.java", "public class Secret { void leak() {} }\n");
    fx.write(
        "src/UserService.java",
        r#"
public class UserService {
    public void saveUser(String name) {}
    public String loadUser(int id) { return ""; }
}
"#,
    );

    // 1. File outline
    let outline = run_explore(fx.path(), "src/UserService.java");
    assert!(
        outline.contains("type UserService")
            && outline.contains("saveUser")
            && outline.contains("loadUser"),
        "outline missing members:\n{outline}"
    );
    assert!(
        !outline.contains("## Source"),
        "outline should stay compact without Source block:\n{outline}"
    );

    // 2. The only name a partial query starts: answered directly, not just suggested
    let partial = run_explore(fx.path(), "saveUse");
    assert!(
        partial.contains("showing `saveUser`, the only similar name found")
            && partial.contains("UserService.java:3 [UserService]")
            && !partial.contains("## Did you mean"),
        "single prefix match not followed:\n{partial}"
    );
    // Several names start with it: still only suggested
    let ambiguous = run_explore(fx.path(), "User");
    assert!(
        ambiguous.contains("## Did you mean") && !ambiguous.contains("showing `"),
        "ambiguous prefix must not be followed:\n{ambiguous}"
    );

    // 2b. A long file's outline is not cut at the default max_results (20)
    let methods: String = (0..30)
        .map(|i| format!("    void m{i:02}() {{}}\n"))
        .collect();
    fx.write("src/Big.java", &format!("class Big {{\n{methods}}}\n"));
    let big = run_explore(fx.path(), "src/Big.java");
    assert!(
        big.contains("m29") && !big.contains("truncated by max_results"),
        "outline truncated:\n{big}"
    );

    // 3. Path traversal rejection
    let err = explore(&ExploreRequest {
        query: format!(
            "../{}/Secret.java",
            outside.path().file_name().unwrap().to_string_lossy()
        ),
        path: fx.path().to_path_buf(),
        max_results: 20,
        include_source: true,
    });
    assert!(err.is_err(), "traversal query should fail: {err:?}");
}

#[test]
fn angular_html_css_and_e2e_navigation() {
    let fx = TempFixture::new("angular_web");
    fx.write(
        "src/app/cit-header/cit-header.component.ts",
        r#"
export class CitHeaderComponent {
    onToggleMenu(ev: unknown): void {}
    removeGeneratedSubmenuAriaLabels(root: Element): void {
        const items = root.querySelectorAll('.js-deferred-items-container > gov-button');
        console.log(items);
    }
}
"#,
    );
    fx.write(
        "src/app/cit-header/cit-header.component.html",
        r#"<nav class="gov-navigation">
    <gov-button
        data-test="more-btn"
        aria-label="Další"
        class="js-deferred-items-container"
        (gov-click)="onToggleMenu($event)">
        Další
    </gov-button>
</nav>
"#,
    );
    fx.write(
        "src/app/cit-header/cit-header.component.scss",
        r#":root {
    --gov-primary: #005;
}
.gov-navigation {
    &__item {
        color: var(--gov-primary);
    }
}
.js-deferred-items-container {
    display: flex;
}
gov-button {
    cursor: pointer;
}
"#,
    );
    fx.write(
        "e2e/header.spec.ts",
        r#"
test('more button works', async ({ page }) => {
    await page.locator('[data-test="more-btn"]').click();
    await page.locator('gov-button').first().waitFor();
});
"#,
    );

    // 1. Companion Angular TS + HTML binding
    let toggle = run_explore(fx.path(), "CitHeaderComponent.onToggleMenu");
    assert!(
        toggle.contains("cit-header.component.ts:3 [CitHeaderComponent]"),
        "TS method def missing:\n{toggle}"
    );
    assert!(
        toggle.contains("cit-header.component.html:6"),
        "HTML (gov-click) binding missing:\n{toggle}"
    );

    // 2. Custom element `<gov-button>` across CSS, HTML, TS selector, and E2E tests
    for q in ["gov-button", "<gov-button>"] {
        let out = run_explore(fx.path(), q);
        assert!(
            out.contains("cit-header.component.scss:12-14"),
            "CSS rule missing for {q}:\n{out}"
        );
        assert!(
            out.contains("cit-header.component.html:2"),
            "HTML tag usage missing for {q}:\n{out}"
        );
        assert!(
            out.contains("cit-header.component.ts:5") && out.contains("selector/string"),
            "TS selector match missing for {q}:\n{out}"
        );
        assert!(
            out.contains("## Tests") && out.contains("header.spec.ts:4"),
            "E2E test locator missing for {q}:\n{out}"
        );
    }

    // 3. CSS class `.gov-navigation`
    let nav = run_explore(fx.path(), ".gov-navigation");
    assert!(
        nav.contains("cit-header.component.scss:4-8"),
        "SCSS rule missing:\n{nav}"
    );
    assert!(
        nav.contains("cit-header.component.html:1"),
        "HTML class usage missing:\n{nav}"
    );

    // 4. CSS custom property `--gov-primary`
    let var_out = run_explore(fx.path(), "--gov-primary");
    assert!(
        var_out.contains("cit-header.component.scss:2 "),
        "CSS custom prop def missing:\n{var_out}"
    );
    assert!(
        var_out.contains("cit-header.component.scss:6"),
        "var(--gov-primary) usage missing:\n{var_out}"
    );

    // 5. `data-test`, `more-btn`, and `aria-label`
    let dt = run_explore(fx.path(), "data-test");
    assert!(
        dt.contains("cit-header.component.html:3") && dt.contains("header.spec.ts:3"),
        "data-test matches missing:\n{dt}"
    );

    let more = run_explore(fx.path(), "more-btn");
    assert!(
        more.contains("cit-header.component.html:3 ") && more.contains("header.spec.ts:3"),
        "more-btn def or E2E test missing:\n{more}"
    );

    let aria = run_explore(fx.path(), "aria-label");
    assert!(
        aria.contains("cit-header.component.html:4"),
        "aria-label usage missing:\n{aria}"
    );

    // 6. HTML file outline
    let outline = run_explore(fx.path(), "src/app/cit-header/cit-header.component.html");
    assert!(
        outline.contains("more-btn"),
        "HTML outline missing data-test symbol:\n{outline}"
    );
}

#[test]
fn vue_sfc_script_template_and_style() {
    let fx = TempFixture::new("vue_sfc");
    fx.write(
        "src/components/Counter.vue",
        r#"<template>
  <gov-button class="counter-btn" @click="increment">Count</gov-button>
</template>

<script setup lang="ts">
function increment() {
  console.log('inc');
}
</script>

<style scoped>
.counter-btn {
  color: red;
}
</style>
"#,
    );

    let inc = run_explore(fx.path(), "increment");
    assert!(
        inc.contains("Counter.vue:6-8") && inc.contains("Counter.vue:2"),
        "Vue script def or template @click call missing:\n{inc}"
    );

    let btn = run_explore(fx.path(), ".counter-btn");
    assert!(
        btn.contains("Counter.vue:12-14") && btn.contains("Counter.vue:2"),
        "Vue style rule or template class missing:\n{btn}"
    );
}

#[test]
fn sql_tsql_tables_views_procedures_and_exec_calls() {
    let fx = TempFixture::new("sql_tsql");
    fx.write(
        "schema.sql",
        r#"
CREATE TABLE dbo.Users (
    Id INT PRIMARY KEY,
    Email NVARCHAR(255) NOT NULL
);

CREATE TABLE dbo.Orders (
    Id INT PRIMARY KEY,
    UserId INT REFERENCES dbo.Users(Id)
);

CREATE VIEW dbo.ActiveOrders AS
SELECT o.Id, u.Email
FROM dbo.Orders o
JOIN dbo.Users u ON u.Id = o.UserId;
"#,
    );
    fx.write(
        "procs.sql",
        r#"
CREATE PROCEDURE dbo.GetUserOrders(@UserId INT)
AS
BEGIN
    SELECT Id FROM dbo.Orders WHERE UserId = @UserId;
    EXEC dbo.AuditLog @UserId;
END
GO

CREATE PROCEDURE dbo.AuditLog(@UserId INT)
AS
BEGIN
    INSERT INTO dbo.Users (Id, Email) VALUES (@UserId, 'a@b.cz');
END
GO

CREATE FUNCTION dbo.CalcTotal(@Amount DECIMAL(10, 2))
RETURNS DECIMAL(10, 2)
AS
BEGIN
    RETURN @Amount;
END
GO

EXEC dbo.GetUserOrders 42;
"#,
    );

    // 1. Table usages (`Users`: CREATE TABLE + FK REFERENCES + VIEW JOIN + PROC INSERT)
    let users = run_explore(fx.path(), "Users");
    assert!(
        users.contains("schema.sql:2-5 `type Users`"),
        "Users table def missing:\n{users}"
    );
    assert!(
        users.contains("schema.sql:9")
            && users.contains("schema.sql:15")
            && users.contains("procs.sql:13"),
        "Users FK/JOIN/INSERT usages missing:\n{users}"
    );
    assert!(
        users.contains("Id INT PRIMARY KEY"),
        "Users DDL source missing:\n{users}"
    );

    // 2. Stored procedure definition + EXEC call + callees
    let proc = run_explore(fx.path(), "GetUserOrders");
    assert!(
        proc.contains("procs.sql:2-7 [dbo]"),
        "GetUserOrders def missing:\n{proc}"
    );
    assert!(
        proc.contains("procs.sql:25") && proc.contains("EXEC dbo.GetUserOrders 42"),
        "EXEC GetUserOrders call missing:\n{proc}"
    );
    assert!(
        proc.contains("Orders()") && proc.contains("AuditLog()"),
        "GetUserOrders callees missing:\n{proc}"
    );

    let proc_qual = run_explore(fx.path(), "dbo.GetUserOrders");
    assert!(
        proc_qual.contains("procs.sql:2-7 [dbo]") && proc_qual.contains("procs.sql:25"),
        "schema-qualified dbo.GetUserOrders failed:\n{proc_qual}"
    );

    // 3. Function definition
    let func = run_explore(fx.path(), "CalcTotal");
    assert!(
        func.contains("procs.sql:17-22 [dbo]"),
        "CalcTotal function def missing:\n{func}"
    );

    // 4. SQL file outline
    let outline = run_explore(fx.path(), "schema.sql");
    assert!(
        outline.contains("type Users")
            && outline.contains("type Orders")
            && outline.contains("type ActiveOrders"),
        "SQL file outline missing objects:\n{outline}"
    );
}

#[test]
fn test_tsql_unparenthesized_and_create_or_alter() {
    let fx = TempFixture::new("tsql_proc");
    fx.write(
        "blitz.sql",
        r#"
ALTER PROCEDURE [dbo].[sp_Blitz]
    @Help TINYINT = 0,
    @OutputType VARCHAR(20) = 'TABLE'
AS
BEGIN
    SELECT 1;
END
GO

CREATE OR ALTER PROCEDURE dbo.GetReport
    @Top INT = 10
AS
BEGIN
    SELECT * FROM dbo.Orders;
END
GO
"#,
    );

    let blitz = run_explore(fx.path(), "sp_Blitz");
    assert!(
        blitz.contains("# sp_Blitz — 1 def(s)") && blitz.contains("blitz.sql:2-8 [dbo]"),
        "sp_Blitz def missing:\n{blitz}"
    );
    assert!(
        run_explore(fx.path(), "VARCHAR").contains("0 def(s)"),
        "VARCHAR must not be indexed as procedure name"
    );

    let report = run_explore(fx.path(), "GetReport");
    assert!(
        report.contains("# GetReport — 1 def(s)")
            && report.contains("blitz.sql:11-16 [dbo]")
            && report.contains("Orders()"),
        "CREATE OR ALTER GetReport failed:\n{report}"
    );
}

#[test]
fn test_scss_comments_and_outline_dedup() {
    let fx = TempFixture::new("scss_cmt");
    fx.write(
        "nav.scss",
        r#"
.outer {
  // Comment mentioning .fake-class and .other
  .real-nav {
    &.active { color: red; }
  }
}
"#,
    );

    let fake = run_explore(fx.path(), ".fake-class");
    assert!(
        fake.contains("0 def(s)"),
        "commented selector leaked into defs:\n{fake}"
    );

    let real_nav = run_explore(fx.path(), ".real-nav");
    assert!(
        real_nav.contains("# .real-nav — 2 def(s)")
            && !real_nav.contains("fake-class")
            && real_nav.contains(".outer .real-nav")
            && real_nav.contains(".outer .real-nav.active"),
        "clean nested SCSS selector failed:\n{real_nav}"
    );

    let outline = run_explore(fx.path(), "nav.scss");
    assert_eq!(
        outline.matches(".outer .real-nav.active").count(),
        1,
        "multi-class selector rule should appear once in outline:\n{outline}"
    );
}

#[test]
fn test_html_file_outline() {
    let fx = TempFixture::new("html_out");
    fx.write(
        "template.html",
        r#"
<div class="wrapper">
  <gov-button (govClick)="handleSave()" data-test="save-btn">Save</gov-button>
</div>
"#,
    );

    let outline = run_explore(fx.path(), "template.html");
    assert!(
        outline.contains("template.html:3")
            && outline.contains("<gov-button")
            && outline.contains("handleSave"),
        "HTML file outline missing components/bindings:\n{outline}"
    );
}

#[test]
fn windows_backslash_non_prod_paths_detected() {
    use haluz::search::is_non_prod_path;
    use std::path::Path;

    assert!(is_non_prod_path(Path::new(
        r"src\test\TasksViewModelTest.kt"
    )));
    assert!(is_non_prod_path(Path::new(r"tests\unit.rs")));
    assert!(is_non_prod_path(Path::new(r"app\e2e\login.ts")));
    assert!(!is_non_prod_path(Path::new(r"src\data\TaskRepository.kt")));
}

#[test]
fn deterministic_candidate_scan_and_thread_cap() {
    use haluz::search::{MAX_WORKER_THREADS, find_candidate_files, worker_threads};

    let wt = worker_threads();
    assert!((1..=MAX_WORKER_THREADS).contains(&wt));

    let fx = TempFixture::new("det_scan");
    for i in 0..10 {
        fx.write(
            &format!("src/mod_{i:02}.rs"),
            "pub fn f() { let _ = MARKER_TOKEN; }\n",
        );
        fx.write(
            &format!("tests/test_{i:02}.rs"),
            "fn t() { let _ = MARKER_TOKEN; }\n",
        );
    }

    let first =
        find_candidate_files(fx.path(), r"\bMARKER_TOKEN\b", &["rs"], 5).expect("scan succeeds");
    assert_eq!(first.total_matched, 20);
    assert_eq!(first.files.len(), 5);
    assert!(
        first
            .files
            .iter()
            .all(|p| p.to_string_lossy().contains("src")),
        "prod paths should precede tests: {:?}",
        first.files
    );

    for _ in 0..4 {
        let again = find_candidate_files(fx.path(), r"\bMARKER_TOKEN\b", &["rs"], 5)
            .expect("repeat scan succeeds");
        assert_eq!(again.total_matched, 20);
        assert_eq!(again.files, first.files);
    }
}

#[test]
fn phrase_text_query_finds_exact_string_match() {
    let fx = TempFixture::new("phrase_q");
    fx.write(
        "globals.py",
        r#"
def get_ctx():
    raise RuntimeError("Working outside of application context.")

def connect():
    raise ConnectionError("Connection refused by upstream")

def fail_disk():
    return "ERR_DISK_FULL"
"#,
    );
    fx.write(
        "other.py",
        r#"
def context():
    pass

def application():
    pass
"#,
    );
    fx.write(
        "i18n/messages.json",
        "{\n  \"auth_expired\": \"Session expired please sign in\"\n}\n",
    );

    for q in [
        "Working outside of application context",
        "\"Working outside of application context\"",
    ] {
        let out = run_explore(fx.path(), q);
        assert!(
            out.contains("## Matches")
                && tagged(&out, "[exact: literal match]", "globals.py:3 in `get_ctx`")
                && !out.contains("other.py"),
            "phrase query `{q}` failed:\n{out}"
        );
    }

    // 2-word capitalized error phrase falls back cleanly from `Qualified` to literal match.
    let two_word = run_explore(fx.path(), "Connection refused");
    assert!(
        two_word.contains("## Matches")
            && tagged(
                &two_word,
                "[exact: literal match]",
                "globals.py:6 in `connect`"
            ),
        "two-word phrase query failed:\n{two_word}"
    );

    // Literal text inside config/i18n files (e.g. `.json`), reported inside the key it sits in.
    let json_match = run_explore(fx.path(), "Session expired please sign in");
    assert!(
        json_match.contains("## Matches")
            && tagged(
                &json_match,
                "[exact: literal match]",
                "i18n/messages.json:2 in `auth_expired`"
            ),
        "JSON literal text query failed:\n{json_match}"
    );

    // Single-word quoted literal finds exact match without breaking unquoted SingleIdent.
    let quoted_err = run_explore(fx.path(), "\"ERR_DISK_FULL\"");
    assert!(
        quoted_err.contains("## Matches")
            && tagged(
                &quoted_err,
                "[exact: literal match]",
                "globals.py:9 in `fail_disk`"
            ),
        "quoted single token query failed:\n{quoted_err}"
    );
}

#[test]
fn path_scope_expands_file_and_empty_subdir_and_rejects_broad_dirs() {
    let fx = TempFixture::new("scope_exp");
    fx.write(".git/HEAD", "ref: refs/heads/main\n");
    fx.write(
        "src/a.go",
        r#"
package main

type Command struct{}

func (c *Command) Execute() {}

func fromA() {
    c := &Command{}
    c.Execute()
}
"#,
    );
    fx.write(
        "src/b.go",
        r#"
package main

func fromB() {
    c := &Command{}
    c.Execute()
}
"#,
    );
    fx.write("doc/notes.md", "# Documentation\n");

    // 1. Passing a file path expands to repo root and prioritizes matches from that file.
    let file_out = run_explore(&fx.path().join("src/b.go"), "Command.Execute");
    assert!(
        file_out.contains("> Scope: expanded from file `b.go`")
            && file_out.contains("2 call(s)")
            && file_out.contains("src/a.go:10")
            && file_out.contains("src/b.go:6"),
        "file path expansion failed:\n{file_out}"
    );
    let pos_b = file_out.find("src/b.go:6").unwrap_or(usize::MAX);
    let pos_a = file_out.find("src/a.go:10").unwrap_or(usize::MAX);
    assert!(
        pos_b < pos_a,
        "expected passed file `b.go` to be boosted first:\n{file_out}"
    );

    // 2. Passing a non-empty subdir keeps repo-root-relative paths in results.
    let src_sub_out = run_explore(&fx.path().join("src"), "Command.Execute");
    assert!(
        src_sub_out.contains("> Scope: searched subdirectory `src`")
            && src_sub_out.contains("src/a.go:10")
            && src_sub_out.contains("src/b.go:6")
            && !src_sub_out.contains("- a.go:")
            && !src_sub_out.contains("- b.go:"),
        "subdir query must return repo-root-relative paths:\n{src_sub_out}"
    );

    // 3. Passing an empty/unrelated subdir auto-expands to repo root when nothing matches there.
    let sub_out = run_explore(&fx.path().join("doc"), "Command.Execute");
    assert!(
        sub_out.contains("> Scope: no matches in subdirectory `doc`, expanded to repository root")
            && sub_out.contains("2 call(s)"),
        "empty subdir expansion failed:\n{sub_out}"
    );

    // 3. Filesystem root is rejected.
    let broad = if cfg!(windows) {
        PathBuf::from(r"C:\")
    } else {
        PathBuf::from("/")
    };
    let err = haluz::resolve::explore(&haluz::resolve::ExploreRequest {
        query: "Command.Execute".to_string(),
        path: broad,
        max_results: 20,
        include_source: false,
    })
    .expect_err("broad root directory should be rejected");
    assert!(
        err.contains("refusing to scan broad directory"),
        "unexpected broad dir error: {err}"
    );
}

#[test]
fn multilevel_java_hierarchy_and_generic_bounds() {
    let fx = TempFixture::new("java_hier");
    fx.write(
        "src/JRDataSource.java",
        r#"
public interface JRDataSource {
    boolean next();
}
"#,
    );
    fx.write(
        "src/MidDataSource.java",
        r#"
public abstract class MidDataSource implements JRDataSource {
}
"#,
    );
    fx.write(
        "src/LeafCsvDataSource.java",
        r#"
public class LeafCsvDataSource extends MidDataSource {
    public boolean next() { return false; }
}
"#,
    );
    fx.write(
        "src/DataSourceCollection.java",
        r#"
public class DataSourceCollection<D extends JRDataSource> {
    protected D cur;
    public boolean step() {
        return cur.next();
    }
}
"#,
    );
    fx.write(
        "src/Runner.java",
        r#"
public class Runner {
    void go() {
        LeafCsvDataSource ds = new LeafCsvDataSource();
        ds.next();
    }
}
"#,
    );

    let out = run_explore(fx.path(), "JRDataSource.next");
    assert!(
        out.contains("LeafCsvDataSource")
            && out.contains("src/Runner.java:5")
            && out.contains("src/DataSourceCollection.java:5"),
        "multi-level hierarchy or generic bound missed:\n{out}"
    );
}

#[test]
fn kotlin_hierarchy_walks_open_intermediates_and_skips_siblings() {
    let fx = TempFixture::new("kt_hier");
    fx.write(
        "Shape.kt",
        "abstract class Shape { abstract fun area(): Int }\n",
    );
    // `Mid2` mentions neither `Shape` nor `area`; only a walk below the `open` `Mid` finds it.
    // The annotation repeats the name, which must not hide the `open` modifier.
    fx.write("Mid.kt", "@Tag(\"Mid\") open class Mid : Shape()\n");
    fx.write("Mid2.kt", "open class Mid2 : Mid()\n");
    fx.write(
        "Leaf.kt",
        "class Leaf : Mid2() { override fun area() = 1 }\n",
    );
    fx.write("UseLeaf.kt", "fun useLeaf(l: Leaf) = l.area()\n");
    fx.write(
        "Circle.kt",
        "class Circle : Shape() { override fun area() = 2 }\n",
    );
    fx.write(
        "Square.kt",
        "class Square : Shape() { override fun area() = 3 }\n",
    );
    fx.write("UseSquare.kt", "fun useSquare(s: Square) = s.area()\n");
    fx.write("UseShape.kt", "fun useShape(s: Shape) = s.area()\n");

    let down = run_explore(fx.path(), "Shape.area");
    assert!(
        down.contains("Leaf.kt:1") && down.contains("UseLeaf.kt:1"),
        "descendant behind open intermediates missed:\n{down}"
    );

    let up = run_explore(fx.path(), "Circle.area");
    assert!(
        up.contains("UseShape.kt:1") && !up.contains("Square.kt") && !up.contains("UseSquare.kt"),
        "ancestor call missed or sibling leaked into hierarchy:\n{up}"
    );
}

#[test]
fn kotlin_one_line_bodies_and_modified_interfaces_keep_defs() {
    let fx = TempFixture::new("kt_oneline");
    // tree-sitter-kotlin-ng wraps this whole file in one ERROR node without the reparse fallback.
    fx.write(
        "Shapes.kt",
        "interface Area { fun area(): Int }\nclass Disk : Area { override fun area() = 1 }\n",
    );
    // `public interface` must stay an interface, or nothing below it is walked.
    fx.write("Named.kt", "interface Named { fun label(): String }\n");
    fx.write("Named2.kt", "public interface Named2 : Named\n");
    fx.write("Named3.kt", "public interface Named3 : Named2\n");
    fx.write(
        "Leaf.kt",
        "class Leaf : Named3 { override fun label() = \"l\" }\n",
    );

    let area = run_explore(fx.path(), "Area.area");
    assert!(
        area.contains("Shapes.kt:1") && area.contains("Shapes.kt:2"),
        "one-line Kotlin bodies lost their defs:\n{area}"
    );
    let label = run_explore(fx.path(), "Named.label");
    assert!(
        label.contains("Leaf.kt:1"),
        "implementor below a `public interface` missed:\n{label}"
    );
}

#[test]
fn generic_bounds_and_hierarchy_in_csharp_ts_kotlin() {
    // Interface -> abstract class -> leaf, a holder bounded by the interface, and an unrelated
    // `Other.area` whose calls must stay excluded.
    // (file, code, query, call lines, excluded line, def lines)
    let cases = [
        (
            "a.cs",
            r#"interface IShape { double Area(); }
abstract class Base : IShape { public abstract double Area(); }
class Circle : Base { public override double Area() { return 1; } }
class Holder<T> where T : IShape {
    T item;
    double Run() { return item.Area(); }
}
class User {
    void Go() {
        Circle c = new Circle();
        var d = new Circle();
        c.Area();
        d.Area();
    }
}
class Other { double Area() { return 0; } void X() { Area(); } }
"#,
            "IShape.Area",
            &[6, 12, 13][..],
            16,
            &[1, 2, 3][..],
        ),
        (
            "a.ts",
            r#"interface Shape { area(): number }
abstract class Base implements Shape { abstract area(): number }
class Circle extends Base { area(): number { return 1 } }
class Holder<T extends Shape> {
  constructor(private item: T) {}
  run() { return this.item.area() }
}
function go() {
  const c = new Circle()
  const d: Circle = new Circle()
  c.area()
  d.area()
}
class Other { area() { return 0 } x() { return this.area() } }
"#,
            "Shape.area",
            &[6, 11, 12][..],
            14,
            // Line 2 is the `abstract area()` declaration in the intermediate class.
            &[1, 2, 3][..],
        ),
        (
            "a.kt",
            r#"interface Shape {
    fun area(): Double
}

abstract class Base : Shape

class Circle : Base() {
    override fun area(): Double = 1.0
}

class Holder<T : Shape>(val item: T) {
    fun run() = item.area()
}

fun go() {
    val c = Circle()
    val d: Circle = Circle()
    c.area()
    d.area()
}

class Other {
    fun area() = 0.0
    fun x() = area()
}
"#,
            "Shape.area",
            &[12, 18, 19][..],
            24,
            &[2, 8][..],
        ),
    ];
    for (file, code, query, want, other, defs) in cases {
        let fx = TempFixture::new("generic_bounds");
        fx.write(file, code);
        let out = run_explore(fx.path(), query);
        for line in want {
            assert!(
                out.contains(&format!("{file}:{line} ")),
                "{file}:{line} missing:\n{out}"
            );
        }
        assert!(
            !out.contains(&format!("{file}:{other}")),
            "unrelated Other call leaked:\n{out}"
        );
        for line in defs {
            assert!(
                out.contains(&format!("{file}:{line} ["))
                    || out.contains(&format!("{file}:{line}-")),
                "{file}:{line} def missing:\n{out}"
            );
        }
    }
}

#[test]
fn identifier_like_natural_query_prefers_definitions_over_comment_text() {
    let fx = TempFixture::new("natural_vs_literal");
    fx.write(
        "ctx.py",
        "class Request:\n    def context(self):\n        pass\n\n# the request context is pushed per request\n",
    );
    let out = run_explore(fx.path(), "request context");
    assert!(
        out.contains("ctx.py:2") && !out.contains("## Matches"),
        "natural query was hijacked by a literal comment match:\n{out}"
    );
}

#[test]
fn file_path_scope_ranks_that_file_before_truncation() {
    let fx = TempFixture::new("file_priority");
    fx.write("lib.py", "def save():\n    pass\n");
    for name in ["a1", "a2", "a3", "a4", "a5"] {
        fx.write(&format!("{name}.py"), "from lib import save\nsave()\n");
    }
    fx.write("zz.py", "from lib import save\nsave()\n");
    let out = explore(&ExploreRequest {
        query: "save".to_string(),
        path: fx.path().join("zz.py"),
        max_results: 2,
        include_source: false,
    })
    .expect("explore succeeds");
    assert!(
        out.contains("zz.py:2"),
        "file passed in `path` was truncated away:\n{out}"
    );
}

#[test]
fn file_path_under_hidden_dir_keeps_its_own_results() {
    let fx = TempFixture::new("hidden_file_scope");
    fx.write(".git/HEAD", "ref: refs/heads/main\n");
    fx.write(".config/tool.py", "def save():\n    pass\n\nsave()\n");
    fx.write("app.py", "def other():\n    pass\n");
    let out = explore(&ExploreRequest {
        query: "save".to_string(),
        path: fx.path().join(".config").join("tool.py"),
        max_results: 20,
        include_source: false,
    })
    .expect("explore succeeds");
    assert!(
        out.contains("tool.py:1"),
        "file under a hidden dir lost its own defs:\n{out}"
    );
}

#[test]
fn compact_type_query_members_and_source_preview() {
    let fx = TempFixture::new("compact_ty");
    let mut code = String::from("class BigService {\n");
    for i in 0..35 {
        code.push_str(&format!("    fun m{i:02}() {{}}\n"));
    }
    code.push_str("}\n");
    fx.write("BigService.kt", &code);
    fx.write("Caller.kt", "fun use(s: BigService) {}\n");

    let out = haluz::resolve::explore(&haluz::resolve::ExploreRequest {
        query: "BigService".to_string(),
        path: fx.path().to_path_buf(),
        max_results: 20,
        include_source: true,
    })
    .expect("explore succeeds");

    assert!(
        out.contains("## Members")
            && out.contains("m00:2, m01:3")
            && out.contains("more members)")
            && out.contains("more lines: read BigService.kt:16-37"),
        "compact type output missing expected summary/truncation:\n{out}"
    );
}

#[test]
fn concept_word_suggests_names_sharing_a_token() {
    let fx = TempFixture::new("concept_token");
    fx.write(
        "svc/AntivirServices.java",
        "class AntivirServices { void scan() {} }\n",
    );
    fx.write("svc/AuthController.java", "class AuthController {}\n");
    // Noise: more files mentioning the word than the candidate cap, sorted before the real one.
    for i in 0..80 {
        fx.write(
            &format!("a/N{i:02}.java"),
            "// antivirus authentication\nclass N {}\n",
        );
    }
    for q in ["antivirus", "authentication"] {
        let out = run_explore(fx.path(), q);
        let want = if q == "antivirus" {
            "AntivirServices"
        } else {
            "AuthController"
        };
        assert!(
            out.contains("## Did you mean") && out.contains(want),
            "`{q}` should suggest {want}:\n{out}"
        );
    }
    let exact = run_explore(fx.path(), "AuthController");
    assert!(
        !exact.contains("## Did you mean"),
        "exact hit must not suggest:\n{exact}"
    );
}

#[test]
fn typo_suggestion_levenshtein_and_unresolved_receiver_label() {
    let fx = TempFixture::new("typo_unres");
    fx.write(
        "app.py",
        r#"
class Blueprint:
    pass

def run():
    unknown().ping()
"#,
    );

    let typo = run_explore(fx.path(), "Blueprnt");
    assert!(
        typo.contains("## Did you mean") && typo.contains("Blueprint"),
        "Levenshtein typo suggestion failed:\n{typo}"
    );

    let unres = run_explore(fx.path(), "ping");
    assert!(
        unres.contains("[unresolved receiver]") && !unres.contains("[exact: unresolved receiver]"),
        "unresolved receiver label wrong:\n{unres}"
    );
}

#[test]
fn callees_prioritize_known_over_unresolved_and_report_truncation() {
    let fx = TempFixture::new("callees_prio");
    let mut chain = String::from("a");
    for i in 1..=22 {
        chain.push_str(&format!(".m{i:02}()"));
    }
    fx.write(
        "src/lib.rs",
        &format!(
            r#"
use crate::ext::imported_helper;
pub struct Service;
impl Service {{
    pub fn commit(&self) {{}}
}}
pub fn important_helper() {{}}
pub fn orchestrate(svc: Service, s: String, a: i32) {{
    let _ = {chain};
    let _: Result<(), ()> = Err(());
    let _ = Some(1);
    let _ = s.trim();
    let _ = a.to_string();
    imported_helper();
    important_helper();
    svc.commit();
}}
"#
        ),
    );
    fx.write(
        "app.py",
        r#"
def run(repo):
    repo.save()
    repo.flush()
"#,
    );

    let structured = |q: &str| {
        haluz::resolve::explore_structured(&ExploreRequest {
            query: q.to_string(),
            path: fx.path().to_path_buf(),
            max_results: 50,
            include_source: true,
        })
        .expect("explore succeeds")
    };
    // The full list keeps every callee, repository and imported ones first.
    let res = structured("orchestrate");
    let pos = |label: &str| res.callees.iter().position(|c| c == label);
    let helper_pos = pos("important_helper()");
    let commit_pos = pos("Service.commit()");
    let imported_pos = pos("imported_helper()");
    let err_pos = pos("Err()");
    let some_pos = pos("Some()");
    let trim_pos = pos("String.trim()");
    let first_unknown = res.callees.iter().position(|c| c.starts_with("?."));
    assert!(
        helper_pos.is_some()
            && commit_pos.is_some()
            && imported_pos.is_some()
            && err_pos.is_some()
            && some_pos.is_some()
            && trim_pos.is_some()
            && first_unknown.is_some()
            && helper_pos < err_pos
            && commit_pos < err_pos
            && imported_pos < err_pos
            && helper_pos < some_pos
            && helper_pos < trim_pos
            && err_pos < first_unknown,
        "repo/imported callees should precede stdlib noise and `?.` entries: {:?}",
        res.callees
    );
    // The text lists the repository's callees and only counts builtin and unknown-receiver ones.
    let out = res.format_text();
    let callees_section = out.split("## Callees").nth(1).unwrap_or("");
    let callees_section = callees_section.split("\n## ").next().unwrap_or("");
    assert!(
        callees_section.contains("important_helper()")
            && callees_section.contains("commit()")
            && callees_section.contains("imported_helper()")
            && !callees_section.contains("String.trim()")
            && !callees_section.contains("?."),
        "text callees should drop builtin and unknown-receiver calls:\n{out}"
    );
    assert!(
        out.contains("- ... (+") && out.contains("more callees)"),
        "callees truncation note missing:\n{out}"
    );

    let py = structured("run");
    assert!(
        py.callees.contains(&"?.save()".to_string())
            && py.callees.contains(&"?.flush()".to_string()),
        "dynamic language unresolved callees should still be kept: {:?}",
        py.callees
    );
    let py_out = py.format_text();
    assert!(
        py_out.contains("## Callees\n- 2 call(s) on builtin types or receivers of unknown type"),
        "unknown-receiver callees should be counted in text:\n{py_out}"
    );
}

#[test]
fn type_usages_reports_truncated_type_defs() {
    let fx = TempFixture::new("type_trunc");
    fx.write(
        "src/a.rs",
        "pub struct Config;\nimpl Config { pub fn a(&self) {} pub fn b(&self) {} }\n",
    );
    fx.write("src/b.rs", "pub struct Config;\n");
    fx.write("src/c.rs", "pub struct Config;\n");
    fx.write("src/d.rs", "pub struct Config;\n");

    let out = explore(&ExploreRequest {
        query: "Config".to_string(),
        path: fx.path().to_path_buf(),
        max_results: 2,
        include_source: false,
    })
    .expect("explore succeeds");

    assert!(
        out.contains("## Defs") && out.contains("(2 more defs truncated by max_results=2)"),
        "truncated type defs note missing:\n{out}"
    );
    assert!(
        !out.contains("more members)"),
        "truncated types must not inflate member count:\n{out}"
    );
}

#[cfg(target_os = "macos")]
#[test]
fn sandbox_best_effort_fallback_when_nested_in_seatbelt() {
    let sandbox_exec = Path::new("/usr/bin/sandbox-exec");
    if !sandbox_exec.exists() {
        return;
    }
    let haluz_bin = env!("CARGO_BIN_EXE_haluz");
    let fx = TempFixture::new("nested_sb");
    fx.write("src/lib.rs", "pub fn ping_nested() {}\n");

    // 1. `sandbox-check` must remain strict and fail when nested Seatbelt refuses `sandbox_init`.
    let chk = Command::new(sandbox_exec)
        .args([
            "-p",
            "(version 1)(allow default)",
            haluz_bin,
            "sandbox-check",
        ])
        .output()
        .expect("run nested sandbox-check");
    assert!(
        !chk.status.success(),
        "nested sandbox-check unexpectedly succeeded:\n{}",
        String::from_utf8_lossy(&chk.stdout)
    );

    // 2. CLI `-q` warns on stderr and still serves results.
    let cli = Command::new(sandbox_exec)
        .args([
            "-p",
            "(version 1)(allow default)",
            haluz_bin,
            "-q",
            "ping_nested",
            "--path",
        ])
        .arg(fx.path())
        .arg("--no-source")
        .output()
        .expect("run nested cli");
    assert!(
        cli.status.success(),
        "nested CLI failed: {}",
        String::from_utf8_lossy(&cli.stderr)
    );
    let cli_stderr = String::from_utf8_lossy(&cli.stderr);
    let cli_stdout = String::from_utf8_lossy(&cli.stdout);
    assert!(
        cli_stderr.contains("warning: running WITHOUT the OS sandbox:"),
        "expected sandbox warning on CLI stderr:\n{cli_stderr}"
    );
    assert!(
        cli_stdout.contains("src/lib.rs:1"),
        "expected query result on CLI stdout:\n{cli_stdout}"
    );

    // 3. MCP `--root` warns on stderr, answers inside root, and still enforces workspace lock.
    let mut mcp = Command::new(sandbox_exec)
        .args(["-p", "(version 1)(allow default)", haluz_bin, "--root"])
        .arg(fx.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn nested mcp");
    {
        let mut stdin = mcp.stdin.take().expect("stdin");
        for req in [
            json!({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": { "protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": { "name": "test", "version": "1.0" } }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "code_explore",
                    "arguments": { "query": "ping_nested", "include_source": false }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "code_explore",
                    "arguments": { "query": "ping_nested", "path": "/etc", "include_source": false }
                }
            }),
        ] {
            writeln!(stdin, "{req}").expect("write json line");
        }
    }
    let out = mcp.wait_with_output().expect("wait nested mcp");
    assert!(
        out.status.success(),
        "nested MCP failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mcp_stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        mcp_stderr.contains("warning: running WITHOUT the OS sandbox:"),
        "expected sandbox warning on MCP stderr:\n{mcp_stderr}"
    );
    let resps: Vec<Value> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid json-rpc response"))
        .collect();
    assert_eq!(resps.len(), 3, "expected 3 MCP responses: {resps:?}");
    assert_eq!(resps[1]["result"]["isError"], false);
    assert!(
        resps[1]["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or("")
            .contains("src/lib.rs:1")
    );
    assert_eq!(resps[2]["result"]["isError"], true);
    assert!(
        resps[2]["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or("")
            .contains("outside locked workspace")
    );
}

#[test]
fn batch_query_attributes_filtered_out_and_truncation_per_term() {
    let fx = TempFixture::new("batch_attr");
    fx.write(
        "app.py",
        r#"
def verify_output_tokens():
    return 1

def _verify_output_tokens():
    return 2

class Owner:
    def owns(self):
        return True
    def save(self):
        return True

class Other:
    def owns(self):
        return False
    def save(self):
        return False

class Client:
    def _lombok_hits(self):
        return []

def run():
    verify_output_tokens()
    verify_output_tokens()
    verify_output_tokens()
    verify_output_tokens()
    verify_output_tokens()
    _verify_output_tokens()
    Owner().owns()
    Other().owns()
    Other().owns()
    Owner().save()
    Owner().save()
    Other().save()
    Client()._lombok_hits()
"#,
    );

    let out = explore(&ExploreRequest {
        query: "verify_output_tokens _verify_output_tokens Owner.owns Client._lombok_hits"
            .to_string(),
        path: fx.path().to_path_buf(),
        max_results: 2,
        include_source: false,
    })
    .expect("batch explore succeeds");

    let header = out.lines().next().unwrap_or("");
    assert!(
        header.contains("filtered 2 other 'owns' call(s)")
            && !header.contains("'verify_output_tokens'"),
        "header should attribute filtered_out only to 'owns':\n{out}"
    );
    assert!(
        out.contains("3 more calls truncated by max_results=2: 'verify_output_tokens'"),
        "truncation footer should name only 'verify_output_tokens':\n{out}"
    );

    let two_filtered = run_explore(fx.path(), "Owner.owns Other.save");
    let two_header = two_filtered.lines().next().unwrap_or("");
    assert!(
        two_header.contains("filtered 4 other call(s): 2 'owns', 2 'save'"),
        "two filtering terms should each report their count:\n{two_filtered}"
    );
}

#[test]
fn batch_query_shares_source_budget_fairly_and_lists_omitted() {
    let fx = TempFixture::new("batch_source");
    let make_fn = |name: &str, body_lines: usize| {
        let mut s = format!("def {name}():\n");
        for i in 0..body_lines {
            s.push_str(&format!("    v{i} = {i}\n"));
        }
        s.push_str("    return 0\n\n");
        s
    };
    let names = ["fn_a", "fn_b", "fn_c", "fn_d", "fn_e", "fn_f"];
    let mut six = String::new();
    for name in names {
        six.push_str(&make_fn(name, 68));
    }
    fx.write("six.py", &six);
    fx.write(
        "caller.py",
        "from six import fn_a\n\n\ndef use():\n    fn_a()\n",
    );

    let out = run_explore(fx.path(), &names.join(" "));
    let src_section = out.split("## Source").nth(1).unwrap_or("");
    for name in names.map(|n| format!("def {n}():")) {
        assert!(
            src_section.contains(&name),
            "fair-share source starved `{name}`:\n{out}"
        );
    }
    assert!(
        src_section.contains("more lines: read six.py:") && !src_section.contains("omitted:"),
        "expected per-def truncation without omitted blocks:\n{out}"
    );
    // Definitions asked for by name come before call snippets, and each cut says how to see more.
    assert!(
        out.contains("- caller.py:5 in `use`")
            && !out.contains("\n  fn_a()")
            && out.contains("- (call snippets left out for the source below)")
            && src_section.contains("or ask for `fn_a` alone)"),
        "{out}"
    );

    let mut many = String::new();
    for i in 0..5 {
        many.push_str(&format!("class D{i}:\n"));
        many.push_str(&make_fn("delta_fn", 23).replace('\n', "\n    "));
        many.push('\n');
        many.push_str(&format!("class A{i}:\n"));
        many.push_str(&make_fn("alpha_fn", 23).replace('\n', "\n    "));
        many.push('\n');
        many.push_str(&format!("class B{i}:\n"));
        many.push_str(&make_fn("beta_fn", 23).replace('\n', "\n    "));
        many.push('\n');
        many.push_str(&format!("class C{i}:\n"));
        many.push_str(&make_fn("gamma_fn", 23).replace('\n', "\n    "));
        many.push('\n');
    }
    fx.write("many.py", &many);

    let many_out = run_explore(fx.path(), "alpha_fn beta_fn gamma_fn delta_fn");
    assert!(
        many_out.contains("... (source truncated; omitted: ") && many_out.contains("many.py:"),
        "expected omitted source ranges when >200 lines budget exhausted:\n{many_out}"
    );
}

/// A cut definition with homonyms is asked for by `Owner.name`, a free function by `path name`;
/// definitions the source budget leaves without any source are counted.
#[test]
fn source_cuts_name_homonyms_and_count_unsourced_defs() {
    let fx = TempFixture::new("homonym_cut");
    let body = |indent: &str| -> String {
        (0..100)
            .map(|j| format!("{indent}int x{j} = {j};\n"))
            .collect()
    };
    for i in 1..=6 {
        let code = format!(
            "class C{i} {{\n    void m1() {{\n{}    }}\n}}\n",
            body("        ")
        );
        fx.write(&format!("C{i}.java"), &code);
    }
    for f in ["g", "h"] {
        let code = format!("def m2():\n{}", body("    ").replace("int ", ""));
        fx.write(&format!("{f}.py"), &code);
    }
    let out = run_explore(fx.path(), "C1.m1 C2.m1 C3.m1 m2");
    assert!(
        out.contains("or ask for `C1.m1` alone)") && out.contains("or ask for `g.py m2` alone)"),
        "{out}"
    );
    let out = run_explore(fx.path(), "m1");
    assert!(
        out.contains("... (no source for 3 more def(s) above: past the source budget)"),
        "{out}"
    );
}

#[test]
fn config_key_batch_prefer_file_and_multi_quoted_phrases() {
    let fx = TempFixture::new("cfg_phrases");
    fx.write(
        "pyrightconfig.json",
        "{\n  \"pythonVersion\": \"3.11\",\n  \"typeCheckingMode\": \"strict\"\n}\n",
    );
    fx.write(
        "other/settings.json",
        "{\n  \"pythonVersion\": \"3.10\",\n  \"typeCheckingMode\": \"basic\"\n}\n",
    );
    fx.write(
        "client.py",
        r#"
def check():
    msg1 = "ClickUp API"
    msg2 = "Team not authorized"
    return msg1, msg2
"#,
    );

    let file_batch = run_explore(
        fx.path(),
        "pyrightconfig.json pythonVersion typeCheckingMode",
    );
    assert!(
        file_batch.contains("pythonVersion") && file_batch.contains("typeCheckingMode"),
        "config key batch with file prefix missing keys:\n{file_batch}"
    );
    let defs_sec = file_batch.split("## Defs").nth(1).unwrap_or("");
    let py_pos = defs_sec.find("pyrightconfig.json:").unwrap_or(usize::MAX);
    let other_pos = defs_sec.find("other/settings.json:").unwrap_or(usize::MAX);
    assert!(
        py_pos < other_pos,
        "expected pyrightconfig.json boosted first:\n{file_batch}"
    );

    let bare_batch = run_explore(fx.path(), "pythonVersion typeCheckingMode");
    assert!(
        bare_batch.contains("pythonVersion") && bare_batch.contains("typeCheckingMode"),
        "bare config key batch failed:\n{bare_batch}"
    );

    let single_prefer = run_explore(fx.path(), "pyrightconfig.json pythonVersion");
    let single_defs = single_prefer.split("## Defs").nth(1).unwrap_or("");
    assert!(
        single_defs
            .find("pyrightconfig.json:")
            .unwrap_or(usize::MAX)
            < single_defs
                .find("other/settings.json:")
                .unwrap_or(usize::MAX),
        "single config key with file prefix should prefer pyrightconfig.json:\n{single_prefer}"
    );

    let phrases = run_explore(fx.path(), "\"ClickUp API\" \"Team not authorized\"");
    assert!(
        phrases.contains("ClickUp API") && phrases.contains("Team not authorized"),
        "multi-quoted literal search missed phrase:\n{phrases}"
    );

    let mixed_quotes = run_explore(fx.path(), "'ClickUp API' \"Team not authorized\"");
    assert!(
        mixed_quotes.contains("ClickUp API") && mixed_quotes.contains("Team not authorized"),
        "mixed-quote multi-literal search missed phrase:\n{mixed_quotes}"
    );
}

#[test]
fn impact_of_an_explicit_interface_member_keeps_the_interface_calls() {
    let fx = TempFixture::new("impact_explicit_member");
    fx.write(
        "P.cs",
        "interface IEx { void X(); }\nclass Ex : IEx\n{\n    void IEx.X() {}\n    public void X() {}\n}\nclass P { void Run(IEx ie) { ie.X(); } }\n",
    );
    let res = haluz::impact::run_impact_query("impact P.cs:4-4", fx.path(), 50, None).unwrap();
    let out = res.format_text();
    // `Ex.X` alone names the public member, but the changed one is what the call runs.
    assert!(out.contains("P.cs:7"), "{out}");
}

#[test]
fn impact_of_a_stored_procedure_counts_the_code_that_names_it() {
    let fx = TempFixture::new("impact_sql_proc");
    fx.write(
        "p.sql",
        "CREATE PROCEDURE dbo.Order_Close @Id INT\nAS\n    SELECT 1\nGO\n",
    );
    fx.write(
        "Repo.cs",
        "class Repo {\n    void Close(Db c) { c.Execute(\"[dbo].[Order_Close]\"); }\n}\n",
    );
    let res = haluz::impact::run_impact_query("impact p.sql:3-3", fx.path(), 50, None)
        .unwrap()
        .format_text();
    assert!(
        res.contains("Direct callers: 1") && res.contains("`Close`"),
        "{res}"
    );
}

/// `impact` says where a template haluz does not parse mentions the target, as a query does.
#[test]
fn impact_reports_mentions_in_templates_it_does_not_parse() {
    let fx = TempFixture::new("impact_unparsed_mentions");
    fx.write("user.rb", "class User\n  def full_name; end\nend\n");
    fx.write("views/show.html.erb", "<p>\n<%= @user.full_name %>\n</p>\n");
    fx.write("views/list.haml", "%p= @user.full_name\n");
    let res = haluz::impact::run_impact_query("impact User.full_name", fx.path(), 50, None)
        .unwrap()
        .format_text();
    assert!(
        res.contains(
            "2 line(s) in 2 file(s) haluz does not parse mention that name: views/list.haml:1, views/show.html.erb:2"
        ),
        "{res}"
    );
}

#[test]
fn impact_transitive_callers_and_indirect_tests() {
    let fx = TempFixture::new("impact_bfs");
    fx.write(
        "src/core.rs",
        r#"pub fn leaf_compute(x: i32) -> i32 {
    x + 1
}

pub fn cycle_a(n: i32) -> i32 {
    if n <= 0 { 0 } else { cycle_b(n - 1) }
}

pub fn cycle_b(n: i32) -> i32 {
    cycle_a(n)
}
"#,
    );
    fx.write(
        "src/mid.rs",
        r#"use crate::core::leaf_compute;

pub fn mid_step(v: i32) -> i32 {
    leaf_compute(v) * 2
}
"#,
    );
    fx.write(
        "src/api.rs",
        r#"use crate::mid::mid_step;

pub fn handle_request(v: i32) -> i32 {
    mid_step(v)
}

#[test]
fn test_handle_request() {
    assert_eq!(handle_request(2), 6);
}
"#,
    );

    let res = haluz::impact::run_impact_query("impact depth=3 leaf_compute", fx.path(), 50, None)
        .expect("impact query succeeds");
    let text = res.format_text();

    assert_eq!(res.mode, "symbol");
    assert_eq!(
        res.total_direct_callers, 1,
        "expected 1 direct caller:\n{text}"
    );
    assert_eq!(
        res.total_transitive_callers, 1,
        "expected 1 transitive caller:\n{text}"
    );
    assert_eq!(res.total_tests, 1, "expected 1 indirect test:\n{text}");
    assert!(
        res.targets_without_nearby_tests.is_empty(),
        "expected leaf_compute covered via test:\n{text}"
    );
    assert!(
        text.contains("- src/mid.rs:4 `mid_step`"),
        "missing direct caller mid_step:\n{text}"
    );
    assert!(
        text.contains("- src/api.rs:4 `handle_request` via `mid_step`\n"),
        "missing transitive caller handle_request:\n{text}"
    );
    assert!(
        text.contains("- src/api.rs:9 `test_handle_request` via `handle_request` (depth 3)"),
        "missing indirect test at depth 3:\n{text}"
    );

    // Cycles must terminate cleanly without duplicates or errors.
    let cycle_res = haluz::impact::run_impact_query("impact depth=3 cycle_a", fx.path(), 50, None)
        .expect("cyclic impact query succeeds");
    assert_eq!(cycle_res.total_direct_callers, 1);
}

#[test]
fn impact_diff_maps_changed_lines_outside_diff_and_untested() {
    let fx = TempFixture::new("impact_diff");
    fx.write(
        "src/svc.rs",
        r#"pub const MAGIC: i32 = 42;

pub fn untouched_before(x: i32) -> i32 {
    x + 10
}

pub fn tested_helper(x: i32) -> i32 {
    let y = x + 1;
    y * 2
}

pub fn untested_helper(x: i32) -> i32 {
    // edited
    x - 1
}

pub fn untouched_after(x: i32) -> i32 {
    x + 20
}

mod inner_ns {
    pub fn nested_fn(x: i32) -> i32 {
        x + super::MAGIC
    }
}
"#,
    );
    fx.write(
        "src/caller.rs",
        r#"use crate::svc::{tested_helper, untested_helper};

pub fn run_flow(v: i32) -> i32 {
    tested_helper(v) + untested_helper(v)
}
"#,
    );
    fx.write(
        "tests/svc_test.rs",
        r#"use crate::svc::tested_helper;

#[test]
fn test_tested_helper() {
    assert_eq!(tested_helper(3), 8);
}
"#,
    );

    // -U3 context touches untouched_before and untouched_after,
    // actual + / - lines touch MAGIC (const), tested_helper, untested_helper,
    // inner_ns::nested_fn (without targeting enclosing `mod inner_ns`), and test_tested_helper.
    let diff = "\
diff --git a/src/svc.rs b/src/svc.rs
--- a/src/svc.rs
+++ b/src/svc.rs
@@ -1,17 +1,25 @@
-pub const MAGIC: i32 = 41;
+pub const MAGIC: i32 = 42;
+
 pub fn untouched_before(x: i32) -> i32 {
     x + 10
 }
 
 pub fn tested_helper(x: i32) -> i32 {
-    let y = x;
+    let y = x + 1;
     y * 2
 }
 
 pub fn untested_helper(x: i32) -> i32 {
+    // edited
     x - 1
 }
 
 pub fn untouched_after(x: i32) -> i32 {
     x + 20
 }
+
+mod inner_ns {
+    pub fn nested_fn(x: i32) -> i32 {
+        x + super::MAGIC
+    }
+}
diff --git a/tests/svc_test.rs b/tests/svc_test.rs
--- a/tests/svc_test.rs
+++ b/tests/svc_test.rs
@@ -3,5 +3,5 @@
 #[test]
 fn test_tested_helper() {
-    assert_eq!(tested_helper(2), 6);
+    assert_eq!(tested_helper(3), 8);
 }
";

    let bin = haluz_bin();
    let mut child = Command::new(bin)
        .args(["impact", "--diff", "-", "--path"])
        .arg(fx.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz impact");

    {
        let mut stdin = child.stdin.take().expect("stdin");
        stdin.write_all(diff.as_bytes()).expect("write diff");
    }
    let out = child.wait_with_output().expect("wait haluz impact");
    assert!(
        out.status.success(),
        "haluz impact failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8_lossy(&out.stdout);

    assert!(
        text.contains("tested_helper"),
        "missing tested_helper:\n{text}"
    );
    assert!(
        text.contains("untested_helper"),
        "missing untested_helper:\n{text}"
    );
    assert!(
        !text.contains("untouched_before") && !text.contains("untouched_after"),
        "-U3 context leaked untouched functions:\n{text}"
    );
    // Callers in the diff's files are marked; `src/caller.rs` is outside the diff.
    assert!(
        text.contains("- src/caller.rs:4 `run_flow`\n")
            && text.contains("- src/svc.rs:23 `nested_fn` (in diff)"),
        "expected caller.rs unmarked and svc.rs marked in diff:\n{text}"
    );
    assert!(
        text.contains("## Target: `untested_helper` [function, body changed] (src/svc.rs:12-15) — 1 direct, 0 transitive, no nearby tests (depth <= 2)"),
        "expected untested_helper marked with no nearby tests:\n{text}"
    );
    assert!(
        text.contains("## Target: `MAGIC` [variable, body changed] (src/svc.rs:1-1) — 1 direct, 0 transitive, 0 test(s)"),
        "const MAGIC should not be flagged with no nearby tests:\n{text}"
    );
    // Editing only inside `nested_fn` (line 23) must not target enclosing `inner_ns` container.
    let nested_only = haluz::impact::run_impact_query("impact src/svc.rs:23", fx.path(), 50, None)
        .expect("nested_fn range query");
    let nested_targets: Vec<&str> = nested_only
        .targets
        .iter()
        .map(|t| t.target.as_str())
        .collect();
    assert_eq!(nested_targets, vec!["nested_fn"]);
    assert!(
        text.contains("## Changed Tests") && text.contains("test_tested_helper"),
        "expected test_tested_helper in Changed Tests:\n{text}"
    );

    // Verify JSON mode on the same fixture via CLI --diff.
    fx.write("change.diff", diff);
    let json_out = Command::new(bin)
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("change.diff"))
        .arg("--json")
        .output()
        .expect("run haluz impact --json");
    assert!(json_out.status.success());
    let parsed: Value =
        serde_json::from_slice(&json_out.stdout).expect("valid JSON from haluz impact --json");
    assert_eq!(parsed["mode"], "diff");
    assert_eq!(
        parsed["targets_without_nearby_tests"],
        json!(["untested_helper", "nested_fn"])
    );
    // caller.rs:4 calls both helpers: one call site.
    assert_eq!(parsed["outside_diff_callers"], 1);
}

#[test]
fn impact_mcp_code_explore_and_bare_impact_symbol() {
    let fx = TempFixture::new("impact_mcp");
    fx.write(
        "src/lib.rs",
        r#"pub fn impact(x: i32) -> i32 {
    x + 1
}

pub fn caller(x: i32) -> i32 {
    impact(x)
}
"#,
    );
    fx.write(
        "src/widget.ts",
        r#"export class Widget {
  render(): number {
    return 1;
  }
}

export function boot(): number {
  const w = new Widget();
  return w.render();
}
"#,
    );

    let bin = haluz_bin();
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz mcp");
    let mut stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let reader = BufReader::new(stdout);

    let reqs = [
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": { "name": "test", "version": "1.0" } }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "code_explore",
                "arguments": {
                    "query": "impact",
                    "path": fx.path().to_string_lossy(),
                    "include_source": false
                }
            }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "code_explore",
                "arguments": {
                    "query": "impact src/lib.rs:1-3",
                    "path": fx.path().to_string_lossy()
                }
            }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "code_explore",
                "arguments": {
                    "query": "impact src/lib.rs:1-3",
                    "path": fx.path().to_string_lossy(),
                    "include_source": false
                }
            }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "code_explore",
                "arguments": {
                    "query": "impact Widget",
                    "path": fx.path().to_string_lossy(),
                    "include_source": false
                }
            }
        }),
    ];
    for r in &reqs {
        writeln!(stdin, "{r}").expect("write mcp req");
    }
    stdin.flush().expect("flush");
    drop(stdin);

    let responses: Vec<Value> = reader
        .lines()
        .map(|l| serde_json::from_str(&l.expect("line")).expect("json"))
        .collect();
    let status = child.wait().expect("wait");
    assert!(status.success());
    assert_eq!(responses.len(), 5);

    let bare_text = responses[1]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        bare_text.contains("## Defs") && bare_text.contains("fn impact"),
        "bare `impact` should stay a normal symbol lookup:\n{bare_text}"
    );

    let impact_text = responses[2]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        impact_text.starts_with("# Impact:")
            && impact_text.contains("- src/lib.rs:6 `caller`")
            && impact_text.contains("\n  impact(x)"),
        "expected impact report with snippet via code_explore:\n{impact_text}"
    );

    let no_src_text = responses[3]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        no_src_text.contains("- src/lib.rs:6 `caller`")
            && !no_src_text.contains("\n  impact(x)")
            && no_src_text.len() < impact_text.len(),
        "include_source=false should omit caller snippet and shrink output:\n{no_src_text}"
    );

    let class_text = responses[4]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        class_text.contains("## Target: `Widget` [class]")
            && !class_text.contains("## Target: `Widget` [method]"),
        "bare class target should report [class], not [method]:\n{class_text}"
    );
}

#[test]
fn impact_missing_symbol_errors_and_exits_nonzero() {
    let fx = TempFixture::new("impact_missing");
    fx.write("src/lib.rs", "pub fn present() -> i32 { 1 }\n");

    let bin = haluz_bin();
    let out = Command::new(bin)
        .args(["impact", "NoSuchThing", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz impact NoSuchThing");
    assert!(
        !out.status.success(),
        "missing symbol should exit non-zero, stdout:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("symbol not found") && stderr.contains("NoSuchThing"),
        "expected missing symbol error on stderr:\n{stderr}"
    );

    let json_out = Command::new(bin)
        .args(["impact", "NoSuchThing", "--json", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz impact NoSuchThing --json");
    assert!(!json_out.status.success());
    let parsed: Value = serde_json::from_slice(&json_out.stdout).expect("json error object");
    assert!(
        parsed["error"]
            .as_str()
            .is_some_and(|e| e.contains("symbol not found")),
        "expected JSON error for missing symbol: {parsed:?}"
    );

    // Also verify MCP code_explore returns isError: true for missing impact symbol.
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz mcp");
    let mut stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let reader = BufReader::new(stdout);
    let reqs = [
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": { "name": "test", "version": "1.0" } }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "code_explore",
                "arguments": {
                    "query": "impact NoSuchThing",
                    "path": fx.path().to_string_lossy()
                }
            }
        }),
    ];
    for r in &reqs {
        writeln!(stdin, "{r}").expect("write");
    }
    stdin.flush().expect("flush");
    drop(stdin);

    let responses: Vec<Value> = reader
        .lines()
        .map(|l| serde_json::from_str(&l.expect("line")).expect("json"))
        .collect();
    assert!(child.wait().expect("wait").success());
    assert_eq!(responses[1]["result"]["isError"], json!(true));
    assert!(
        responses[1]["result"]["content"][0]["text"]
            .as_str()
            .is_some_and(|t| t.contains("symbol not found"))
    );
}

#[test]
fn impact_filters_cross_language_callers_and_allows_same_family() {
    let fx = TempFixture::new("impact_lang_filter");
    fx.write(
        "src/app.rs",
        r#"pub fn print_help() {}

pub fn run_app() {
    print_help();
}
"#,
    );
    fx.write(
        "scripts/tool.py",
        r#"def main(parser):
    parser.print_help()
"#,
    );
    fx.write(
        "scripts/cli.js",
        r#"function main() {
    print_help();
}
"#,
    );
    fx.write(
        "web/a.ts",
        r#"export function renderView(x: number): number {
    return x + 1;
}
"#,
    );
    fx.write(
        "web/b.js",
        r#"import { renderView } from "./a";

export function boot() {
    return renderView(1);
}
"#,
    );

    let rs_file = haluz::impact::run_impact_query("impact src/app.rs:1-1", fx.path(), 50, None)
        .expect("rust file impact");
    let rs_text = rs_file.format_text();
    assert!(
        rs_text.contains("- src/app.rs:4 `run_app`"),
        "expected Rust caller:\n{rs_text}"
    );
    assert!(
        !rs_text.contains("scripts/tool.py") && !rs_text.contains("scripts/cli.js"),
        "cross-language callers leaked into Rust impact:\n{rs_text}"
    );

    let rs_sym = haluz::impact::run_impact_query("impact print_help", fx.path(), 50, None)
        .expect("rust symbol impact");
    let sym_text = rs_sym.format_text();
    assert!(
        sym_text.contains("- src/app.rs:4 `run_app`")
            && !sym_text.contains("scripts/tool.py")
            && !sym_text.contains("scripts/cli.js"),
        "cross-language callers leaked into symbol impact:\n{sym_text}"
    );

    let ts_file = haluz::impact::run_impact_query("impact web/a.ts:1-3", fx.path(), 50, None)
        .expect("ts file impact");
    let ts_text = ts_file.format_text();
    assert!(
        ts_text.contains("- web/b.js:4 `boot`"),
        "expected JS caller of TS export to be kept:\n{ts_text}"
    );
}

#[test]
fn impact_file_mode_depth_clamp_mod_skip_and_generic_name() {
    let fx = TempFixture::new("impact_polish");
    fx.write(
        "src/lib.rs",
        r#"pub mod helper;

pub struct Foo;
impl Foo {
    pub fn new() -> Self {
        Self
    }
}

pub struct Bar;
impl Bar {
    pub fn new() -> Self {
        Self
    }
}

pub fn use_vec() -> Vec<i32> {
    Vec::new()
}
"#,
    );
    fx.write(
        "src/helper.rs",
        r#"pub fn assist() -> i32 {
    1
}
"#,
    );

    // 1. `file:lines` reports mode="file", and depth=9 clamps to 3 with a note.
    let file_res =
        haluz::impact::run_impact_query("impact depth=9 src/helper.rs:1-3", fx.path(), 50, None)
            .expect("file impact");
    assert_eq!(file_res.mode, "file");
    assert_eq!(file_res.depth, 3);
    assert!(
        file_res
            .notes
            .iter()
            .any(|n| n.contains("depth clamped from 9 to max 3")),
        "expected depth clamp note: {:?}",
        file_res.notes
    );
    let file_text = file_res.format_text();
    assert!(
        file_text.starts_with("# Impact: assist (file, depth=3, clamped from 9)"),
        "expected `(file, depth=3, clamped from 9)` header:\n{file_text}"
    );

    let bin = haluz_bin();
    for depth_flag in ["--depth=9", "--depth"] {
        let mut cmd = Command::new(bin);
        cmd.arg("impact");
        if depth_flag == "--depth" {
            cmd.args(["--depth", "9"]);
        } else {
            cmd.arg(depth_flag);
        }
        let cli_out = cmd
            .arg("src/helper.rs:1-3")
            .arg("--path")
            .arg(fx.path())
            .output()
            .expect("run haluz impact --depth=9");
        assert!(cli_out.status.success());
        let cli_text = String::from_utf8_lossy(&cli_out.stdout);
        assert!(
            cli_text.starts_with("# Impact: assist (file, depth=3, clamped from 9)")
                && cli_text.contains("depth clamped from 9 to max 3"),
            "expected visible depth clamp in CLI ({depth_flag}):\n{cli_text}"
        );
    }

    // 2. Unified diff adding `pub mod helper;` does not emit `helper [variable]`.
    let mod_diff = "\
diff --git a/src/lib.rs b/src/lib.rs
--- a/src/lib.rs
+++ b/src/lib.rs
@@ -1,3 +1,4 @@
+pub mod helper;
+
 pub struct Foo;
";
    let (inputs, notes) = haluz::impact::parse_unified_diff(mod_diff);
    let diff_res = haluz::impact::analyze_impact_with_ceiling(
        &haluz::impact::ImpactRequest {
            raw_query: "impact <diff>".to_string(),
            inputs,
            path: fx.path().to_path_buf(),
            depth: 2,
            requested_depth: None,
            max_results: 50,
            from_diff: true,
            notes,
        },
        None,
    )
    .expect("diff impact");
    assert!(
        !diff_res.targets.iter().any(|t| t.target == "helper"),
        "pub mod helper; should be skipped as module decl: {:?}",
        diff_res.targets
    );

    // 3. Bare generic name `new` is rejected with qualification hint rather than dumping `Vec::new()`,
    //    while `Foo.new` succeeds cleanly.
    let new_err = haluz::impact::run_impact_query("impact new", fx.path(), 50, None).unwrap_err();
    assert!(
        new_err.contains("ambiguous bare generic name `new`")
            && new_err.contains("Type.new")
            && new_err.contains("Foo.new")
            && new_err.contains("Bar.new"),
        "unexpected error for bare `new`: {new_err}"
    );
    let new_cli = Command::new(bin)
        .args(["impact", "new", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz impact new");
    assert!(!new_cli.status.success());

    let qualified_new = haluz::impact::run_impact_query("impact Foo.new", fx.path(), 50, None)
        .expect("impact Foo.new");
    assert_eq!(qualified_new.targets.len(), 1);
    assert_eq!(qualified_new.total_direct_callers, 0);
}

#[test]
fn impact_mixed_diff_prioritizes_code_over_config_and_vars() {
    let fx = TempFixture::new("impact_mixed_diff");
    fx.write(
        "build-deploy.sh",
        "JAVA_HOME=/opt/jdk\nPATH=$JAVA_HOME/bin:$PATH\n",
    );
    let mut xml = String::from("<configReference>\n");
    for i in 0..25 {
        xml.push_str(&format!(
            "  <configProperty name=\"prop.{i}\"><description>text <code>x</code><br/>line</description></configProperty>\n"
        ));
    }
    xml.push_str("</configReference>\n");
    fx.write("core/config.reference.xml", &xml);
    fx.write("README.md", "# Project\n\n## Overview\n");
    fx.write(
        "src/Service.java",
        r#"public class Service {
    public int run(int x) {
        return x + 1;
    }
}
"#,
    );
    fx.write(
        "src/Controller.java",
        r#"public class Controller {
    private final Service svc = new Service();
    public int handle() {
        return svc.run(5);
    }
}
"#,
    );

    let mixed_diff = "\
diff --git a/build-deploy.sh b/build-deploy.sh
--- a/build-deploy.sh
+++ b/build-deploy.sh
@@ -1,2 +1,2 @@
-JAVA_HOME=/old
+JAVA_HOME=/opt/jdk
 PATH=$JAVA_HOME/bin:$PATH
diff --git a/core/config.reference.xml b/core/config.reference.xml
--- a/core/config.reference.xml
+++ b/core/config.reference.xml
@@ -1,6 +1,6 @@
 <configReference>
-  <configProperty name=\"prop.0\"><description>old</description></configProperty>
+  <configProperty name=\"prop.0\"><description>text <code>x</code><br/>line</description></configProperty>
   <configProperty name=\"prop.1\"><description>text <code>x</code><br/>line</description></configProperty>
diff --git a/README.md b/README.md
--- a/README.md
+++ b/README.md
@@ -1,3 +1,3 @@
 # Project
 
-## Old
+## Overview
diff --git a/src/Service.java b/src/Service.java
--- a/src/Service.java
+++ b/src/Service.java
@@ -1,5 +1,5 @@
 public class Service {
     public int run(int x) {
-        return x;
+        return x + 1;
     }
 }
";

    let (inputs, notes) = haluz::impact::parse_unified_diff(mixed_diff);
    let res = haluz::impact::analyze_impact_with_ceiling(
        &haluz::impact::ImpactRequest {
            raw_query: "impact <mixed diff>".to_string(),
            inputs,
            path: fx.path().to_path_buf(),
            depth: 2,
            requested_depth: None,
            max_results: 50,
            from_diff: true,
            notes,
        },
        None,
    )
    .expect("mixed diff impact");
    let text = res.format_text();

    assert!(
        res.targets.iter().any(|t| t.target == "Service.run"),
        "Java method Service.run should not be starved by XML/shell vars:\n{text}"
    );
    assert!(
        text.contains("- src/Controller.java:4 `handle`\n")
            && text.contains("- build-deploy.sh:2 `PATH` (in diff)"),
        "expected outside-diff Java caller:\n{text}"
    );
    assert!(
        res.notes
            .iter()
            .any(|n| n.contains("skipped 2 config/doc file(s) in diff")),
        "expected skipped config/doc note: {:?}",
        res.notes
    );

    // Config-only diff still inspects XML keys.
    let cfg_only = "\
diff --git a/core/config.reference.xml b/core/config.reference.xml
--- a/core/config.reference.xml
+++ b/core/config.reference.xml
@@ -1,3 +1,3 @@
 <configReference>
-  <configProperty name=\"prop.0\"><description>old</description></configProperty>
+  <configProperty name=\"prop.0\"><description>text <code>x</code><br/>line</description></configProperty>
";
    let (cfg_inputs, cfg_notes) = haluz::impact::parse_unified_diff(cfg_only);
    let cfg_res = haluz::impact::analyze_impact_with_ceiling(
        &haluz::impact::ImpactRequest {
            raw_query: "impact <cfg diff>".to_string(),
            inputs: cfg_inputs,
            path: fx.path().to_path_buf(),
            depth: 2,
            requested_depth: None,
            max_results: 50,
            from_diff: true,
            notes: cfg_notes,
        },
        None,
    )
    .expect("config-only diff impact");
    assert!(
        !cfg_res.targets.is_empty(),
        "config-only diff should still extract config keys"
    );
}

#[test]
fn impact_large_diff_file_and_missing_diff_errors() {
    let fx = TempFixture::new("impact_big_diff");
    fx.write(
        "src/lib.rs",
        "pub fn target_fn(x: i32) -> i32 {\n    x + 1\n}\n\npub fn caller_fn(x: i32) -> i32 {\n    target_fn(x)\n}\n",
    );

    let bin = haluz_bin();
    let missing_out = Command::new(bin)
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("no_such.diff"))
        .output()
        .expect("run missing diff");
    assert!(!missing_out.status.success());
    let missing_err = String::from_utf8_lossy(&missing_out.stderr);
    assert!(
        missing_err.contains("does not exist"),
        "expected missing diff message: {missing_err}"
    );

    // Build a > 5 MB diff file (exceeds old 4 MB cap, well within 64 MB cap).
    let mut big_diff = String::from(
        "diff --git a/src/lib.rs b/src/lib.rs\n--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1,3 +1,3 @@\n pub fn target_fn(x: i32) -> i32 {\n-    x\n+    x + 1\n }\n",
    );
    let pad = format!(
        "diff --git a/notes.txt b/notes.txt\n--- a/notes.txt\n+++ b/notes.txt\n@@ -1,1 +1,1 @@\n+{}\n",
        "a".repeat(8000)
    );
    while big_diff.len() < 5 * 1024 * 1024 {
        big_diff.push_str(&pad);
    }
    fx.write("large.diff", &big_diff);

    let ok_out = Command::new(bin)
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("large.diff"))
        .output()
        .expect("run >4MB diff");
    assert!(
        ok_out.status.success(),
        "expected >4MB diff to succeed: {}",
        String::from_utf8_lossy(&ok_out.stderr)
    );
    let ok_text = String::from_utf8_lossy(&ok_out.stdout);
    assert!(
        ok_text.contains("target_fn") && ok_text.contains("- src/lib.rs:6 `caller_fn`"),
        "expected target_fn and caller_fn in large diff output:\n{ok_text}"
    );
}

#[test]
fn mcp_code_explore_returns_usage_hint_on_invalid_and_help_calls() {
    let fx = TempFixture::new("mcp_usage_hint");
    fx.write(
        "src/lib.rs",
        "pub fn help() -> i32 {\n    42\n}\n\npub fn run() -> i32 {\n    help()\n}\n",
    );

    let bin = haluz_bin();
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz mcp");
    let mut stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let reader = BufReader::new(stdout);

    let p = fx.path().to_string_lossy().into_owned();
    let reqs = [
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": { "name": "test", "version": "1.0" } }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": { "name": "code_explore", "arguments": {} }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": { "name": "code_explore", "arguments": { "query": "", "path": p } }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": { "name": "code_explore", "arguments": { "query": "?", "path": fx.path().to_string_lossy() } }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": { "name": "code_explore", "arguments": { "query": "--help", "path": fx.path().to_string_lossy() } }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": { "name": "code_explore", "arguments": { "query": "help", "path": fx.path().to_string_lossy(), "include_source": false } }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "tools/call",
            "params": { "name": "code_explore", "arguments": { "query": "!!!", "path": fx.path().to_string_lossy() } }
        }),
    ];
    for r in &reqs {
        writeln!(stdin, "{r}").expect("write mcp req");
    }
    stdin.flush().expect("flush");
    drop(stdin);

    let responses: Vec<Value> = reader
        .lines()
        .map(|l| serde_json::from_str(&l.expect("line")).expect("json"))
        .collect();
    let status = child.wait().expect("wait");
    assert!(status.success());
    assert_eq!(responses.len(), 7);

    // 1. Missing `query`
    assert_eq!(responses[1]["result"]["isError"], true);
    let missing_txt = responses[1]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        missing_txt.contains("Invalid arguments:") && missing_txt.contains("`code_explore` usage"),
        "expected usage hint on missing query:\n{missing_txt}"
    );

    // 2. Empty `query: ""`
    assert_eq!(responses[2]["result"]["isError"], true);
    let empty_txt = responses[2]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        empty_txt.contains("query must not be empty") && empty_txt.contains("`code_explore` usage"),
        "expected usage hint on empty query:\n{empty_txt}"
    );

    // 3. `?` and `--help`
    for idx in [3usize, 4usize] {
        assert_eq!(responses[idx]["result"]["isError"], true);
        let help_txt = responses[idx]["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or("");
        assert!(
            help_txt.contains("`code_explore` usage"),
            "expected usage hint on help query:\n{help_txt}"
        );
    }

    // 4. Bare `help` must resolve normally as a symbol lookup
    assert_eq!(responses[5]["result"]["isError"], false);
    let bare_help_txt = responses[5]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        bare_help_txt.contains("## Defs") && bare_help_txt.contains("fn help"),
        "bare `help` should resolve symbol:\n{bare_help_txt}"
    );

    // 5. No searchable terms (`!!!`)
    let sym_empty_txt = responses[6]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        sym_empty_txt.contains("(no searchable terms)")
            && sym_empty_txt.contains("`code_explore` usage"),
        "expected usage hint on no searchable terms:\n{sym_empty_txt}"
    );
}

#[test]
fn impact_never_answers_for_a_similar_name() {
    let fx = TempFixture::new("impact_similar_name");
    fx.write(
        "src/lib.rs",
        "pub struct ClickUpClient;\n\npub fn use_it() -> ClickUpClient {\n    ClickUpClient\n}\n",
    );
    let out = Command::new(haluz_bin())
        .args(["impact", "ClickUp", "--path"])
        .arg(fx.path())
        .output()
        .expect("run impact");
    assert!(
        !out.status.success(),
        "similar name must not be substituted"
    );
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("symbol not found"), "stderr: {err}");
}

#[test]
fn impact_reports_when_lookup_and_frontier_caps_trim_the_result() {
    let fx = TempFixture::new("impact_caps");
    let mut src = String::from("pub fn target_fn(x: i32) -> i32 {\n    x + 1\n}\n");
    for i in 0..60 {
        src.push_str(&format!(
            "pub fn caller_{i}() -> i32 {{\n    target_fn({i})\n}}\n"
        ));
    }
    fx.write("src/lib.rs", &src);
    let out = Command::new(haluz_bin())
        .args(["impact", "target_fn", "--path"])
        .arg(fx.path())
        .output()
        .expect("run impact");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        text.contains("call sites found"),
        "lookup cap note missing: {text}"
    );
    assert!(
        text.contains("callers per hop were followed"),
        "frontier cap note missing: {text}"
    );
    assert!(text.contains("blast radius: high"), "{text}");
}

#[test]
fn impact_rejects_inverted_range_and_reads_stdin_only_on_request() {
    let fx = TempFixture::new("impact_stdin_range");
    fx.write(
        "src/lib.rs",
        "pub fn target_fn(x: i32) -> i32 {\n    x + 1\n}\n\npub fn caller_fn(x: i32) -> i32 {\n    target_fn(x)\n}\n",
    );
    let bin = haluz_bin();

    let bad = Command::new(bin)
        .args(["impact", "src/lib.rs:6-2", "--path"])
        .arg(fx.path())
        .output()
        .expect("run inverted range");
    assert!(!bad.status.success());
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("invalid line range"),
        "stderr: {}",
        String::from_utf8_lossy(&bad.stderr)
    );

    // An open stdin without `--diff -` must fail fast instead of blocking.
    let mut child = Command::new(bin)
        .args(["impact", "--path"])
        .arg(fx.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn impact with open stdin");
    let start = std::time::Instant::now();
    let status = loop {
        if let Some(s) = child.try_wait().expect("poll child") {
            break Some(s);
        }
        if start.elapsed() > std::time::Duration::from_secs(10) {
            let _ = child.kill();
            break None;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    };
    let _ = child.wait();
    let status = status.expect("impact blocked on an open stdin");
    assert!(!status.success());

    // `--diff -` reads the diff from stdin.
    let diff = "diff --git a/src/lib.rs b/src/lib.rs\n--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1,3 +1,3 @@\n pub fn target_fn(x: i32) -> i32 {\n-    x\n+    x + 1\n }\n";
    let mut child = Command::new(bin)
        .args(["impact", "--diff", "-", "--path"])
        .arg(fx.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn impact --diff -");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(diff.as_bytes())
        .expect("write diff");
    let out = child.wait_with_output().expect("impact output");
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("caller_fn"));
}

#[test]
fn impact_diff_traces_removed_definitions_and_overrun_hunks() {
    let fx = TempFixture::new("impact_removed_defs");
    // Post-image: `x_gone` is already deleted, its callers remain.
    fx.write("src/lib.rs", "pub fn b_kept() -> i32 {\n    2\n}\n");
    fx.write(
        "src/users.rs",
        "pub fn uses_x() -> i32 {\n    x_gone()\n}\n\npub fn caller2() -> i32 {\n    x_gone()\n}\n",
    );
    let deleting = "diff --git a/src/lib.rs b/src/lib.rs\n--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1,4 +1,3 @@\n-pub fn x_gone() -> i32 {\n-    1\n-}\n pub fn b_kept() -> i32 {\n     2\n }\n";
    fx.write("delete.diff", deleting);
    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("delete.diff"))
        .output()
        .expect("run impact");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("x_gone` [removed]"), "{text}");
    assert!(
        text.contains("uses_x") && text.contains("caller2"),
        "{text}"
    );

    // A deleted definition nothing references is a note, not an error.
    let unused = "diff --git a/src/lib.rs b/src/lib.rs\n--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1,4 +1,3 @@\n-pub fn never_called() -> i32 {\n-    0\n-}\n pub fn b_kept() -> i32 {\n     2\n }\n";
    fx.write("unused.diff", unused);
    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("unused.diff"))
        .output()
        .expect("run impact");
    assert!(out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stdout)
            .contains("removed, nothing references it any more: `never_called`"),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );

    // Hunk counts promise more lines than there are: the next file header must still count.
    fx.write("src/a.rs", "pub fn t1() -> i32 {\n    1\n}\n");
    fx.write("src/b.rs", "pub fn t2() -> i32 {\n    2\n}\n");
    let overrun = "--- a/src/a.rs\n+++ b/src/a.rs\n@@ -1,9 +1,9 @@\n-pub fn t1() -> i32 { 0 }\n+pub fn t1() -> i32 {\n--- a/src/b.rs\n+++ b/src/b.rs\n@@ -1,9 +1,9 @@\n-pub fn t2() -> i32 { 0 }\n+pub fn t2() -> i32 {\n";
    fx.write("overrun.diff", overrun);
    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("overrun.diff"))
        .output()
        .expect("run impact");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("`t1`") && text.contains("`t2`"), "{text}");
}

#[test]
fn impact_targets_resolve_against_the_directory_of_a_file_path() {
    let fx = TempFixture::new("impact_file_path");
    fx.write("src/a.rs", "pub fn target_fn() -> i32 {\n    1\n}\n");
    let out = Command::new(haluz_bin())
        .args(["impact", "a.rs", "--path"])
        .arg(fx.path().join("src/a.rs"))
        .output()
        .expect("run impact");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.starts_with("# Impact: target_fn (file"), "{text}");
}

#[test]
fn impact_mcp_diff_file_token_stays_inside_the_locked_root() {
    let fx = TempFixture::new("impact_diff_token");
    let src = "pub fn target_fn(x: i32) -> i32 {\n    x + 1\n}\n\npub fn caller_fn(x: i32) -> i32 {\n    target_fn(x)\n}\n";
    fx.write("proj/src/lib.rs", src);
    // Hidden and git-ignored on purpose: an explicit path must not depend on the walker rules.
    fx.write("proj/.gitignore", ".claude/\n");
    fx.write(
        "proj/.claude/tmp/d.diff",
        "diff --git a/src/lib.rs b/src/lib.rs\n--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1,3 +1,3 @@\n pub fn target_fn(x: i32) -> i32 {\n-    x\n+    x + 1\n }\n",
    );
    fx.write("outside.diff", "--- a/x\n+++ b/x\n@@ -1 +1 @@\n-a\n+b\n");
    fx.write("proj/notes.txt", "SECRET123 api key\n");
    fx.write("proj/empty.diff", "  \n");
    let proj = fx.path().join("proj");

    let queries = [
        "impact depth=1 diff:.claude/tmp/d.diff",
        "impact diff:../outside.diff",
        "impact diff:missing.diff",
        "impact diff:notes.txt",
        "impact diff:empty.diff",
        "impact diff:src",
        "impact target_fn diff:.claude/tmp/d.diff",
    ];
    let mut child = Command::new(haluz_bin())
        .arg("mcp")
        .arg(&proj)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz mcp <root>");
    let mut stdin = child.stdin.take().expect("stdin");
    let reader = BufReader::new(child.stdout.take().expect("stdout"));
    let init = json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": { "protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": { "name": "test", "version": "1.0" } }
    });
    writeln!(stdin, "{init}").expect("write init");
    for (i, q) in queries.iter().enumerate() {
        let req = json!({
            "jsonrpc": "2.0", "id": i + 2, "method": "tools/call",
            "params": { "name": "code_explore", "arguments": { "query": q, "path": proj.to_string_lossy() } }
        });
        writeln!(stdin, "{req}").expect("write req");
    }
    drop(stdin);
    let responses: Vec<Value> = reader
        .lines()
        .map(|l| serde_json::from_str(&l.expect("line")).expect("json"))
        .collect();
    assert!(child.wait().expect("wait").success());
    assert_eq!(responses.len(), queries.len() + 1);
    let text = |i: usize| {
        responses[i + 1]["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or("")
            .to_string()
    };
    let is_err = |i: usize| responses[i + 1]["result"]["isError"].as_bool() == Some(true);

    let ok = text(0);
    assert!(!is_err(0), "{ok}");
    assert!(ok.contains("depth=1") && ok.contains("caller_fn"), "{ok}");

    // Missing and outside the root read the same, so the answer is no existence oracle.
    assert!(is_err(1) && is_err(2));
    assert_eq!(
        text(1).replace("../outside.diff", "P"),
        text(2).replace("missing.diff", "P")
    );
    assert!(text(1).contains("not found, or outside locked workspace"));

    assert!(is_err(3) && text(3).contains("not a unified diff"));
    assert!(
        !responses
            .iter()
            .any(|r| r.to_string().contains("SECRET123")),
        "file content must never be echoed"
    );
    assert!(is_err(4) && text(4).contains("is empty"));
    assert!(is_err(5) && text(5).contains("not a regular file"));
    assert!(!is_err(6), "{}", text(6));
}

#[test]
fn impact_handles_svn_diffs_and_groups_files_missing_under_the_root() {
    let fx = TempFixture::new("impact_svn_missing");
    fx.write(
        "src/lib.rs",
        "pub fn t1() -> i32 {\n    1\n}\n\npub fn u1() -> i32 {\n    t1()\n}\n",
    );
    let svn = "Index: src/lib.rs\n===================================================================\n--- src/lib.rs\t(revision 12)\n+++ src/lib.rs\t(working copy)\n@@ -1,3 +1,3 @@\n pub fn t1() -> i32 {\n-    0\n+    1\n }\n\nProperty changes on: src/lib.rs\n___________________________________________________________________\nAdded: svn:eol-style\n## -0,0 +1 ##\n+native\nIndex: src/old.rs\n===================================================================\n--- src/old.rs\t(revision 12)\n+++ src/old.rs\t(nonexistent)\n@@ -1,1 +0,0 @@\n-gone\n";
    fx.write("svn.diff", svn);
    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("svn.diff"))
        .output()
        .expect("run impact");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        text.contains("## Target: `t1`") && text.contains("u1"),
        "{text}"
    );
    assert!(text.contains("deleted file skipped: src/old.rs"), "{text}");
    assert!(!text.contains("access denied"), "{text}");

    let mut missing = String::new();
    for i in 1..=7 {
        missing.push_str(&format!(
            "diff --git a/src/m{i}.rs b/src/m{i}.rs\n--- a/src/m{i}.rs\n+++ b/src/m{i}.rs\n@@ -1,1 +1,1 @@\n-a\n+b\n"
        ));
    }
    missing.push_str(
        "diff --git a/x.rs b/../x.rs\n--- a/x.rs\n+++ b/../x.rs\n@@ -1,1 +1,1 @@\n-a\n+b\n",
    );
    fx.write("missing.diff", &missing);
    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("missing.diff"))
        .output()
        .expect("run impact");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(text.matches("not found under").count(), 1, "{text}");
    assert!(
        text.contains("7 file(s) not found under") && text.contains("+2 more"),
        "{text}"
    );
    assert!(text.contains("skipped `../x.rs`: access denied"), "{text}");
}

#[test]
fn impact_caps_the_changed_tests_list() {
    let fx = TempFixture::new("impact_changed_tests_cap");
    let mut src = String::new();
    for i in 0..30 {
        src.push_str(&format!(
            "#[test]\nfn check_{i}() {{\n    assert!(true);\n}}\n\n"
        ));
    }
    fx.write("tests/many.rs", &src);
    let lines = src.lines().count();
    fx.write(
        "all.diff",
        &format!(
            "diff --git a/tests/many.rs b/tests/many.rs\n--- a/tests/many.rs\n+++ b/tests/many.rs\n@@ -1,1 +1,{lines} @@\n{}",
            src.lines().map(|l| format!("+{l}\n")).collect::<String>()
        ),
    );
    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("all.diff"))
        .output()
        .expect("run impact");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("## Changed Tests"), "{text}");
    assert!(text.contains("\n- ... 5 more changed test(s)\n"), "{text}");
    assert_eq!(text.matches("`check_").count(), 25, "{text}");
}

#[cfg(unix)]
#[test]
fn impact_does_not_tell_a_dangling_symlink_from_a_missing_file() {
    let fx = TempFixture::new("impact_dangling_link");
    fx.write("src/lib.rs", "pub fn f() {}\n");
    std::os::unix::fs::symlink("/nonexistent_outside_haluz_xyz", fx.path().join("dangling"))
        .expect("symlink");
    let diff = "diff --git a/dangling b/dangling\n--- a/dangling\n+++ b/dangling\n@@ -1,1 +1,1 @@\n-a\n+b\ndiff --git a/src/gone.rs b/src/gone.rs\n--- a/src/gone.rs\n+++ b/src/gone.rs\n@@ -1,1 +1,1 @@\n-a\n+b\n";
    fx.write("d.diff", diff);
    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("d.diff"))
        .output()
        .expect("run impact");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    // A plain missing file is grouped as missing, a dangling link is not revealed as such.
    assert!(
        text.contains("1 file(s) not found under") && text.contains("src/gone.rs"),
        "{text}"
    );
    assert!(text.contains("skipped `dangling`: access denied"), "{text}");
}

#[test]
fn impact_missing_explicit_target_is_listed_once_without_a_diff_hint() {
    let fx = TempFixture::new("impact_missing_target");
    fx.write("src/lib.rs", "pub fn f() {}\n");
    let out = Command::new(haluz_bin())
        .args(["impact", "src/gone.rs:1-5", "src/gone.rs:2-3", "--path"])
        .arg(fx.path())
        .output()
        .expect("run impact");
    let all = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(all.contains("1 file(s) not found under"), "{all}");
    assert!(!all.contains("diff made in another directory"), "{all}");
}

#[test]
fn impact_diff_token_accepts_a_diff_that_only_deletes_files() {
    let fx = TempFixture::new("impact_delete_only");
    fx.write("src/lib.rs", "pub fn keep() {}\n");
    fx.write(
        "d.diff",
        "diff --git a/src/old.txt b/src/old.txt\ndeleted file mode 100644\n--- a/src/old.txt\n+++ /dev/null\n@@ -1,2 +0,0 @@\n-some text\n-more text\n",
    );
    let run = |query: &str| {
        Command::new(haluz_bin())
            .args(["impact", query, "--path"])
            .arg(fx.path())
            .output()
            .expect("run impact")
    };
    let out = run("diff:d.diff");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("deleted file skipped: src/old.txt"), "{text}");

    let empty = run("diff:");
    assert!(!empty.status.success());
    assert!(String::from_utf8_lossy(&empty.stderr).contains("`diff:` needs a file path"));
}

#[test]
fn impact_in_a_repository_subdirectory_keeps_paths_and_removed_homonyms_apart() {
    let fx = TempFixture::new("impact_subdir");
    fx.write(".git/HEAD", "ref: refs/heads/main\n");
    fx.write(
        "sub/lib.rs",
        "pub fn alpha(n: u32) -> u32 {\n    if n == 0 { 0 } else { alpha(n - 1) }\n}\n\npub fn user() -> u32 {\n    alpha(1) + gamma()\n}\n",
    );
    fx.write("sub/other.rs", "pub fn gamma() -> u32 {\n    3\n}\n");
    let run = |args: &[&str]| {
        let out = Command::new(haluz_bin())
            .arg("impact")
            .args(args)
            .arg("--path")
            .arg(fx.path().join("sub"))
            .output()
            .expect("run impact");
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
        )
    };

    let (ok, text) = run(&["lib.rs:1-3"]);
    assert!(ok, "{text}");
    assert!(text.contains("Direct callers: 1 "), "{text}");
    assert!(text.contains("Outside diff: 0"), "{text}");
    assert!(text.contains("elsewhere in the repository"), "{text}");

    fx.write(
        "sub/gone.diff",
        "--- a/lib.rs\n+++ b/lib.rs\n@@ -1,4 +1,1 @@\n-pub fn gamma() -> u32 {\n-    0\n-}\n pub fn alpha(n: u32) -> u32 {\n",
    );
    let diff = fx.path().join("sub/gone.diff");
    let (ok, text) = run(&["--diff", diff.to_str().expect("utf-8 path")]);
    assert!(ok, "{text}");
    assert!(text.contains("gamma` [removed]"), "{text}");
    assert!(text.contains("with this name remain"), "{text}");

    // Names next to `--diff` single out its targets; one the diff leaves alone is a plain target.
    let (ok, text) = run(&["alpha", "--diff", diff.to_str().expect("utf-8 path")]);
    assert!(ok, "{text}");
    assert!(
        text.contains("`alpha`: the diff does not change it") && !text.contains("gamma` [removed]"),
        "{text}"
    );
}

#[test]
fn impact_reports_capped_transitive_lookups_and_counts_before_truncating() {
    let fx = TempFixture::new("impact_hop_cap");
    let mut src = String::from("pub fn target_x() {}\n\npub fn hub_y() {\n    target_x();\n}\n");
    for i in 0..70 {
        src.push_str(&format!("pub fn c_{i}() {{\n    hub_y();\n}}\n"));
    }
    fx.write("src/lib.rs", &src);
    let out = Command::new(haluz_bin())
        .args(["impact", "target_x", "-n", "1", "--path"])
        .arg(fx.path())
        .output()
        .expect("run impact");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("transitive lookup found more than"), "{text}");
    assert!(text.contains("blast radius: high"), "{text}");
}

#[test]
fn gitignore_applies_without_a_git_directory() {
    let fx = TempFixture::new("gitignore_no_git");
    fx.write(".gitignore", "gen/\n");
    fx.write("src/lib.rs", "pub fn target_fn() {}\n");
    fx.write("src/a.rs", "fn a() {\n    target_fn();\n}\n");
    fx.write("gen/out.rs", "fn g() {\n    target_fn();\n}\n");
    let text = run_explore(fx.path(), "target_fn");
    assert!(text.contains("src/a.rs"), "{text}");
    assert!(!text.contains("gen/out.rs"), "{text}");
}

/// Outside a repository the `.gitignore` files above the searched directory apply from the
/// locked root down, none above it: a `*` in a dotfiles `~/.gitignore` must not hide a project.
/// (The Windows broker walk reads ignore files from the searched directory down only.)
#[cfg(not(target_os = "windows"))]
#[test]
fn gitignore_without_git_applies_from_the_locked_root() {
    let fx = TempFixture::new("gitignore_locked_root");
    fx.write(".gitignore", "*\n");
    fx.write("p2/.gitignore", "gen/\n");
    fx.write("p2/src/lib.rs", "pub fn target_fn() {}\n");
    fx.write("p2/src/a.rs", "fn a() {\n    target_fn();\n}\n");
    fx.write("p2/src/gen/out.rs", "fn g() {\n    target_fn();\n}\n");
    let (p2, src) = (fx.path().join("p2"), fx.path().join("p2/src"));
    let mut child = Command::new(haluz_bin())
        .arg("json")
        .arg(&p2)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn haluz json");
    let req = json!({ "id": 1, "query": "target_fn", "path": src.to_string_lossy(), "include_source": false });
    writeln!(child.stdin.take().expect("stdin"), "{req}").expect("write");
    let out = child.wait_with_output().expect("haluz json");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("a.rs"), "{text}");
    assert!(!text.contains("gen/out.rs"), "{text}");
}

/// Outside a repository (an SVN checkout, an exported tree) the user's global git excludes
/// would hide project files: they belong to the user's repositories, also to those nested in a
/// plain folder (a multi-repository workspace).
#[test]
fn global_git_excludes_do_not_apply_without_a_git_directory() {
    let fx = TempFixture::new("global_excludes_no_git");
    fx.write("home/.config/git/ignore", "a.rs\n");
    fx.write("proj/src/lib.rs", "pub fn target_fn() {}\n");
    fx.write("proj/src/a.rs", "fn a() {\n    target_fn();\n}\n");
    fx.write("repo/.git/HEAD", "");
    fx.write("repo/src/a.rs", "fn a() {\n    target_fn();\n}\n");
    let run = |dir: &str| {
        let out = Command::new(haluz_bin())
            .env("HOME", fx.path().join("home"))
            .env("XDG_CONFIG_HOME", fx.path().join("home/.config"))
            .args(["-q", "target_fn", "--no-source", "--path"])
            .arg(fx.path().join(dir))
            .output()
            .expect("run haluz");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let text = run("proj");
    assert!(text.contains("src/a.rs"), "{text}");
    let text = run("");
    assert!(text.contains("proj/src/a.rs"), "{text}");
    // The Windows broker walks without reading the user's global excludes.
    #[cfg(not(windows))]
    assert!(!text.contains("repo/src/a.rs"), "{text}");
}

fn exclude_fixture() -> TempFixture {
    let fx = TempFixture::new("exclude");
    fx.write("src/lib.rs", "pub fn target_fn() {}\n");
    fx.write("src/a.rs", "pub fn a() {\n    target_fn();\n}\n");
    fx.write("src/Generated/g.rs", "pub fn g() {\n    target_fn();\n}\n");
    fx.write("src/b.gen.rs", "pub fn b() {\n    target_fn();\n}\n");
    fx
}

#[test]
fn exclude_flag_skips_matches_in_query_and_impact() {
    let fx = exclude_fixture();
    let run = |args: &[&str]| {
        let out = Command::new(haluz_bin())
            .args(args)
            .arg("--path")
            .arg(fx.path())
            .output()
            .expect("run haluz");
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        (out.status.success(), text)
    };
    let (ok, all) = run(&["-q", "target_fn", "--no-source"]);
    assert!(
        ok && all.contains("Generated/g.rs") && all.contains("b.gen.rs"),
        "{all}"
    );
    // Said in the answer, as an agent cannot see globs its client's config passes.
    let hid = "`--exclude` hid 2 path(s)";
    let (ok, text) = run(&["-q", "target_fn", "--exclude", "nothing/", "--no-source"]);
    assert!(ok && !text.contains("--exclude"), "{text}");

    let (ok, text) = run(&[
        "--exclude",
        "Generated/",
        "-q",
        "target_fn",
        "--exclude=*.gen.rs",
        "--no-source",
    ]);
    assert!(
        ok && text.contains("src/a.rs") && text.contains(hid),
        "{text}"
    );
    assert!(
        !text.contains("Generated/") && !text.contains("b.gen.rs"),
        "{text}"
    );

    // A file named in the query is still analysed.
    let (ok, text) = run(&["--exclude", "Generated/", "-q", "src/Generated/g.rs"]);
    assert!(ok && text.contains("fn g()"), "{text}");

    for args in [
        &[
            "impact",
            "target_fn",
            "--exclude",
            "Generated/",
            "--exclude=*.gen.rs",
        ][..],
        &[
            "--exclude",
            "Generated/",
            "impact",
            "--exclude=*.gen.rs",
            "target_fn",
        ][..],
    ] {
        let (ok, text) = run(args);
        assert!(
            ok && text.contains("src/a.rs") && text.contains(hid),
            "{text}"
        );
        assert!(
            !text.contains("Generated/") && !text.contains("b.gen.rs"),
            "{text}"
        );
    }

    let out = Command::new(haluz_bin())
        .args(["-q", "target_fn", "--exclude", "{a,b", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("--exclude"));
}

/// A file a query or diff names is searched although `--exclude`, `.gitignore` or the
/// hidden-file rule hides it, so its own definition wins over a same-named one elsewhere;
/// the files next to it stay hidden.
#[test]
fn named_file_is_searched_although_excluded_ignored_or_hidden() {
    let fx = TempFixture::new("named_excluded");
    fx.write(".gitignore", "src/ign/\n");
    fx.write("src/gen/g.rs", "pub fn helper() {}\n");
    fx.write("src/gen/n.rs", "pub fn nb() {\n    helper();\n}\n");
    fx.write(
        "src/main.rs",
        "fn helper() {}\nfn main() {\n    helper();\n}\n",
    );
    fx.write("src/ign/i.rs", "pub fn ihelper() {}\n");
    fx.write("src/other.rs", "pub fn ihelper() {}\n");
    fx.write(".hid/h.rs", "pub fn hhelper() {}\n");
    fx.write(
        "src/hh.rs",
        "fn hhelper() {}\nfn x() {\n    hhelper();\n}\n",
    );
    let diff: String = ["src/gen/g.rs", "src/ign/i.rs", ".hid/h.rs"]
        .iter()
        .zip(["helper", "ihelper", "hhelper"])
        .map(|(f, name)| {
            format!(
                "diff --git a/{f} b/{f}\n--- a/{f}\n+++ b/{f}\n@@ -1 +1 @@\n-pub fn {name}() {{}}\n+pub fn {name}() {{ }}\n"
            )
        })
        .collect();
    fx.write("change.diff", &diff);
    let run = |args: &[&str]| {
        let out = Command::new(haluz_bin())
            .args(args)
            .args(["--exclude", "src/gen/", "--path"])
            .arg(fx.path())
            .output()
            .expect("run haluz");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    for (query, def) in [
        ("src/gen/g.rs helper", "src/gen/g.rs:1"),
        ("src/ign/i.rs ihelper", "src/ign/i.rs:1"),
        (".hid/h.rs hhelper", ".hid/h.rs:1"),
    ] {
        let text = run(&["-q", query, "--no-source"]);
        assert!(text.contains(def), "{query}: {text}");
        assert!(!text.contains("gen/n.rs"), "{query}: {text}");
    }
    // Each named file is the home of its own lookup: `main` and `x` call their own copies.
    let diff_path = fx.path().join("change.diff").display().to_string();
    for args in [
        &["impact", "src/gen/g.rs"][..],
        &["impact", "--diff", &diff_path][..],
    ] {
        let text = run(args);
        assert!(text.contains("Direct callers: 0"), "{text}");
        assert!(
            !text.contains("src/main.rs") && !text.contains("src/hh.rs"),
            "{text}"
        );
    }
}

/// A file a query names but the reader skips (over 2 MB, unreadable, binary, nested too deep)
/// is reported, not passed over as if empty.
#[test]
fn named_file_too_large_to_read_is_reported() {
    let fx = TempFixture::new("named_big");
    let filler = "// filler xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\n";
    fx.write(
        "big.rs",
        &format!("pub fn big_target() {{}}\n{}", filler.repeat(40_000)),
    );
    fx.write("a.rs", "fn a() {\n    big_target();\n}\n");
    fx.write("bin.rs", "pub fn bin_target() {}\n\0\0\n");
    // Deeper than the extractor's cap of 50k tree levels.
    let nest = 100_000;
    fx.write(
        "deep.js",
        &format!(
            "function deep_target() {{ return g({}1{}); }}\n",
            "(".repeat(nest),
            ")".repeat(nest)
        ),
    );
    let big = "`big.rs` not read: unreadable or over 2 MB";
    for (query, path, note) in [
        ("big.rs big_target", "", big),
        ("big_target", "big.rs", big),
        (
            "bin.rs bin_target",
            "",
            "`bin.rs` not read: binary or UTF-16",
        ),
        (
            "deep_target",
            "deep.js",
            "`deep.js` not read: nested too deep",
        ),
    ] {
        let out = Command::new(haluz_bin())
            .args(["-q", query, "--no-source", "--path"])
            .arg(fx.path().join(path))
            .output()
            .expect("run haluz");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(text.contains(note), "{text}");
    }
}

/// Fields stand on their type's row in an outline, so they push no method out.
#[test]
fn outline_fields_leave_the_methods_in() {
    let fx = TempFixture::new("outline_fields_room");
    let fields: String = (0..250).map(|i| format!("  int f{i};\n")).collect();
    let methods: String = (0..150).map(|i| format!("  void m{i}() {{}}\n")).collect();
    fx.write("A.java", &format!("class A {{\n{fields}{methods}}}\n"));
    let out = run_explore(fx.path(), "A.java");
    assert!(out.contains("f199:201, ... (+50 more)\n"), "{out}");
    assert!(out.contains("- 401 `void m149()"), "{out}");
    // Beside the lines asked for, the names would repeat them.
    let out = run_explore(fx.path(), "A.java:2-3");
    assert!(out.contains("int f1;") && !out.contains("fields:"), "{out}");
}

/// A scan that skips a source file (over 2 MB, UTF-16) says so in the answer, `impact` too, once
/// when the query names the file; a skipped image is no source.
#[test]
fn source_files_a_scan_could_not_read_are_named() {
    let fx = TempFixture::new("scan_unread");
    let filler = "// filler xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\n";
    fx.write(
        "big.js",
        &format!("function bigFn() {{}}\nbigFn();\n{}", filler.repeat(40_000)),
    );
    fx.write("wide.js", "w\0i\0d\0e\0");
    fx.write("logo.png", "\0\0");
    fx.write("a.js", "function small() {}\nsmall();\n");
    let note = "not read (over 2 MB, binary or no access): `big.js`, `wide.js`\n";
    // In a process of its own: overlapping queries of one share what they skipped.
    let ask = |query: &str, path: &str, more: &[&str]| {
        let out = Command::new(haluz_bin())
            .args(["-q", query, "--no-source", "--path"])
            .arg(fx.path().join(path))
            .args(more)
            .output()
            .expect("run haluz");
        let text = [out.stdout, out.stderr].concat();
        String::from_utf8_lossy(&text).into_owned()
    };
    for query in ["bigFn", "small", "small bigFn", "impact small"] {
        let text = ask(query, "", &[]);
        assert!(text.contains(note), "{query}: {text}");
    }
    let missed = ask("impact bigFn", "", &[]);
    assert!(missed.contains(note.trim_end()), "{missed}");
    let named = ask("big.js bigFn", "", &[]);
    assert_eq!(named.matches("`big.js`").count(), 1, "{named}");

    // Another file of that name is not the one told of, and `--exclude` keeps names to itself.
    fx.write(".git/HEAD", "");
    fx.write("sub/big.js", "\0");
    fx.write("sub/b.js", "function below() {}\n");
    fx.write("sub/v.erb", "<%= below %>\n");
    let named = ask("big.js bigFn", "", &[]);
    assert!(named.contains("`sub/big.js`"), "{named}");
    let below = ask("below", "sub", &[]);
    assert!(below.contains("access): `sub/big.js`"), "{below}");
    assert!(below.contains("mention `below`: sub/v.erb:1"), "{below}");
    for query in ["below", "impact below"] {
        let text = ask(
            query,
            "",
            &["--exclude", "sub/big.js", "--exclude", "*.erb"],
        );
        assert!(text.contains("sub/b.js"), "{query}: {text}");
        assert!(
            !text.contains("sub/big.js") && !text.contains(".erb"),
            "{query}: {text}"
        );
    }
}

/// A `path` naming a file pins it as a query naming it does: an excluded or ignored file keeps
/// its own definitions.
#[test]
fn path_naming_an_excluded_or_ignored_file_pins_it() {
    let fx = TempFixture::new("path_file_pinned");
    fx.write(".git/HEAD", "");
    fx.write(".gitignore", "ign/\n");
    fx.write("gen/g.rs", "pub fn helper() {}\n");
    fx.write("ign/i.rs", "pub fn ihelper() {}\n");
    fx.write("main.rs", "fn main() {\n    helper();\n    ihelper();\n}\n");
    for (file, query) in [("gen/g.rs", "helper"), ("ign/i.rs", "ihelper")] {
        let out = Command::new(haluz_bin())
            .args(["-q", query, "--no-source", "--exclude", "gen/", "--path"])
            .arg(fx.path().join(file))
            .output()
            .expect("run haluz");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(text.contains(&format!("{file}:1")), "{text}");
    }
}

/// A constructor callee without a constructor shows its type's declaration line, also in a
/// CRLF file with multibyte text above it.
#[test]
fn crlf_type_callee_signature_is_its_declaration_line() {
    let fx = TempFixture::new("crlf_callee");
    fx.write(
        "Item.cs",
        "// žluťoučký kůň úpěl\r\n// řeřicha\r\nnamespace App\r\n{\r\n    public class Other { }\r\n    public record Item(int Id, string Name);\r\n}\r\n",
    );
    fx.write(
        "Service.cs",
        "namespace App\r\n{\r\n    public class Service\r\n    {\r\n        public void Run()\r\n        {\r\n            var i = new Item(1, \"a\");\r\n        }\r\n    }\r\n}\r\n",
    );
    let out = Command::new(haluz_bin())
        .args(["-q", "Service.Run", "--json", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    let v: Value = serde_json::from_slice(&out.stdout).expect("json");
    assert_eq!(
        v["callee_defs"][0]["signature"], "public record Item(int Id, string Name);",
        "{v}"
    );
}

/// Calls of two overloads from one body locate both, under one callee label.
#[test]
fn callees_locate_each_overload_a_body_calls() {
    let fx = TempFixture::new("callee_overloads");
    fx.write(
        "Repo.java",
        "public class Repo {\n    public void save(String x) {}\n    public void save(String x, int n) {}\n}\n",
    );
    fx.write(
        "Other.java",
        "public class Other {\n    void go(Repo r) {\n        r.save(\"a\", 1);\n        r.save(\"b\");\n        r.save(\"c\");\n    }\n}\n",
    );
    let out = Command::new(haluz_bin())
        .args(["-q", "Other.go", "--json", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    let v: Value = serde_json::from_slice(&out.stdout).expect("json");
    assert_eq!(v["callees"], json!(["Repo.save()"]), "{v}");
    let lines: Vec<&Value> = v["callee_defs"]
        .as_array()
        .expect("callee_defs")
        .iter()
        .map(|c| &c["start_line"])
        .collect();
    assert_eq!(lines, [&json!(3), &json!(2)], "{v}");
}

/// `--exclude` paths are relative to one base: the locked root, else the repository root, else
/// the searched directory; `./` is dropped, and an empty glob or an existing absolute path
/// below the top level is an error (`/bin` anchors at the base).
#[test]
fn exclude_paths_are_normalised_and_anchored_at_a_fixed_base() {
    let fx = TempFixture::new("exclude_base");
    fx.write("app/src/lib.rs", "pub fn target_fn() {}\n");
    fx.write("app/src/a.rs", "pub fn a() {\n    target_fn();\n}\n");
    fx.write("app/gen/g.rs", "pub fn g() {\n    target_fn();\n}\n");
    fx.write("app/bin/x.rs", "pub fn x() {\n    target_fn();\n}\n");
    let app = fx.path().join("app");
    let run = |path: &Path, args: &[&str]| {
        let out = Command::new(haluz_bin())
            .args(["-q", "target_fn", "--no-source", "--path"])
            .arg(path)
            .args(args)
            .output()
            .expect("run haluz");
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        (out.status.code(), text, err)
    };

    // A locked root is the base even for a request searching a subdirectory.
    let mut child = Command::new(haluz_bin())
        .args(["json", "--exclude", "app/gen/"])
        .arg(fx.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz json");
    let mut stdin = child.stdin.take().expect("stdin");
    writeln!(
        stdin,
        "{}",
        json!({ "id": 1, "query": "target_fn", "path": app.to_string_lossy() })
    )
    .expect("write");
    drop(stdin);
    let out = child.wait_with_output().expect("wait");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("a.rs") && !text.contains("g.rs"), "{text}");

    // No repository: the searched directory is the base.
    let (code, text, _) = run(&app, &["--exclude", "./gen"]);
    assert!(
        code == Some(0) && text.contains("a.rs") && !text.contains("g.rs"),
        "{text}"
    );

    // `/bin` anchors at the base although `/bin` exists on the machine.
    let (code, text, err) = run(&app, &["--exclude", "/bin"]);
    assert!(
        code == Some(0) && text.contains("a.rs") && !text.contains("bin/x.rs"),
        "{text}{err}"
    );

    // In a repository, its root is the base, also when searching a subdirectory.
    fx.write(".git/HEAD", "ref: refs/heads/main\n");
    for glob in ["app/gen", "./app/gen/", "/app/gen"] {
        let (code, text, _) = run(&app, &["--exclude", glob]);
        assert!(
            code == Some(0) && text.contains("a.rs") && !text.contains("g.rs"),
            "{glob}: {text}"
        );
    }

    let (code, _, err) = run(&app, &["--exclude", ""]);
    assert!(code == Some(2) && err.contains("--exclude"), "{err}");
    let abs = app.join("gen").to_string_lossy().into_owned();
    let (code, _, err) = run(&app, &["--exclude", &abs]);
    assert!(code == Some(2) && err.contains("absolute path"), "{err}");
}

#[test]
fn exclude_flag_applies_to_json_worker_with_locked_root() {
    let fx = exclude_fixture();
    let root = fx.path().to_string_lossy().into_owned();
    for args in [
        vec!["json", "--exclude", "Generated/", &root],
        vec!["json", &root, "--exclude=Generated/"],
    ] {
        let mut child = Command::new(haluz_bin())
            .args(&args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn haluz json");
        let mut stdin = child.stdin.take().expect("stdin");
        writeln!(stdin, "{}", json!({ "id": 1, "query": "target_fn" })).expect("write");
        drop(stdin);
        let out = child.wait_with_output().expect("wait");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(text.contains("src/a.rs"), "{args:?}: {text}");
        assert!(!text.contains("Generated/"), "{args:?}: {text}");
    }
}

/// A file `--exclude` matches gives nothing to any answer, also when an import, a link or a type
/// lookup leads to it rather than a walk; one the request names is still read.
#[test]
fn excluded_files_reached_without_a_walk_stay_out_of_every_answer() {
    let fx = TempFixture::new("exclude_reached");
    fx.write(
        "da/main.dart",
        "import 'gen/a.dart';\nvoid dmain() { DRepo().dsave(); }\n",
    );
    fx.write(
        "da/gen/a.dart",
        "class DRepo { void dsave() {} void x() { dsave(); } } // MARKER\n",
    );
    fx.write(
        "ts/main.ts",
        "import { TRepo } from \"./gen/repo\";\nexport function tmain(r: TRepo) { r.tsave(); }\n",
    );
    fx.write(
        "ts/gen/repo.ts",
        "export class TRepo { tsave() {} x() { this.tsave(); } } // MARKER\n",
    );
    fx.write(
        "py/main.py",
        "from gen.repo import PRepo\ndef pmain(r: PRepo):\n    r.psave()\n",
    );
    fx.write(
        "py/gen/repo.py",
        "class PRepo:\n    def psave(self): return 'MARKER'\n    def x(self): self.psave() # MARKER\n",
    );
    fx.write(
        "vue/App.vue",
        "<script setup>\nimport VCard from './gen/VCard.vue';\n</script>\n<template>\n  <VCard/>\n</template>\n",
    );
    fx.write(
        "vue/gen/VCard.vue",
        "<template>\n  <VCard class=\"MARKER\"/>\n</template>\n",
    );
    fx.write(
        "ja/Main.java",
        "package app;\nimport app.gen.JRepo;\nclass Main { void jmain(JRepo r) { r.jsave(); } }\n",
    );
    fx.write(
        "ja/gen/JRepo.java",
        "package app.gen;\npublic class JRepo { public void jsave() {} void x() { jsave(); } } // MARKER\n",
    );
    let root = fx.path().to_string_lossy().into_owned();
    let run = |args: &[&str]| -> String {
        let out = Command::new(haluz_bin())
            .args(args)
            .args(["--exclude", "gen/", "--path", &root])
            .output()
            .expect("run haluz");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let hidden = |what: &str, text: &str| {
        for l in text.lines() {
            assert!(
                !l.contains("gen/") && !l.contains("MARKER"),
                "{what}: {text}"
            );
        }
    };
    for (query, caller) in [
        ("DRepo.dsave", "da/main.dart"),
        ("dsave", "da/main.dart"),
        ("TRepo.tsave", "ts/main.ts"),
        ("PRepo.psave", "py/main.py"),
        ("pmain", "py/main.py"),
        ("VCard", "vue/App.vue"),
        ("JRepo.jsave", "ja/Main.java"),
        ("jmain", "ja/Main.java"),
    ] {
        for args in [
            &["-q", query][..],
            &["-q", query, "--json"],
            &["-q", query, "--rows"],
        ] {
            let text = run(args);
            hidden(&format!("{args:?}"), &text);
            // `--rows` prints calls only, and `pmain` and `jmain` have none.
            let no_rows = args.contains(&"--rows") && query.ends_with("main");
            assert!(no_rows || text.contains(caller), "{args:?}: {text}");
        }
        hidden(query, &run(&["impact", query]));
        hidden(query, &run(&["impact", query, "--json"]));

        let mut child = Command::new(haluz_bin())
            .args(["json", &root, "--exclude", "gen/"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn haluz json");
        let mut stdin = child.stdin.take().expect("stdin");
        for q in [query.to_string(), format!("impact {query}")] {
            writeln!(stdin, "{}", json!({ "id": 1, "query": q })).expect("write");
        }
        drop(stdin);
        let out = child.wait_with_output().expect("wait");
        let text = String::from_utf8_lossy(&out.stdout);
        hidden(query, &text);
        assert!(text.contains(caller), "{query}: {text}");
    }

    // The callees of a visible caller, its changed lines in a diff kept in an excluded directory.
    fx.write(
        "gen/c.diff",
        "--- a/da/main.dart\n+++ b/da/main.dart\n@@ -1,2 +1,2 @@\n import 'gen/a.dart';\n-void dmain() {}\n+void dmain() { DRepo().dsave(); }\n",
    );
    let text = run(&["impact", "diff:gen/c.diff", "--json"]);
    assert!(text.contains("dmain"), "{text}");
    assert!(
        !text.contains("a.dart\"") && !text.contains("MARKER"),
        "{text}"
    );

    // An import that leaves the searched directory, outside a repository; the note counts what
    // was hidden, not the guesses at files that do not exist.
    fx.write(
        "up/gen/repo.ts",
        "export class URepo { usave() {} } // MARKER\n",
    );
    fx.write(
        "up/sub/main.ts",
        "import { URepo } from \"../gen/repo\";\nexport function umain(r: URepo) { r.usave(); }\n",
    );
    for query in ["umain", "URepo.usave", "impact URepo.usave"] {
        let out = Command::new(haluz_bin())
            .args(["-q", query, "--exclude", "gen/", "--exclude", "*.json"])
            .arg("--path")
            .arg(fx.path().join("up/sub"))
            .output()
            .expect("run haluz");
        let text = String::from_utf8_lossy(&out.stdout);
        hidden(query, &text);
        assert!(text.contains("hid 1 path"), "{query}: {text}");
    }

    // Named by the request: read; the excluded file it leads to is not.
    let text = run(&["-q", "da/gen/a.dart DRepo"]);
    assert!(
        text.contains("da/gen/a.dart:1") && text.contains("MARKER"),
        "{text}"
    );
    let text = run(&["-q", "py/gen/repo.py:2-3"]);
    assert!(text.contains("MARKER"), "{text}");
    let text = run(&["impact", "ts/gen/repo.ts:1-1"]);
    assert!(text.contains("TRepo") && !text.contains("a.dart"), "{text}");

    // A visible link to an excluded file is that file by another name.
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("gen/repo.ts", fx.path().join("ts/link.ts")).expect("link");
        fx.write(
            "ts/main.ts",
            "import { TRepo } from \"./link\";\nexport function tmain(r: TRepo) { r.tsave(); }\n",
        );
        let text = run(&["-q", "TRepo.tsave"]);
        assert!(
            text.contains("ts/main.ts:2") && !text.contains("MARKER"),
            "{text}"
        );
    }
}

/// `{"query":"impact","diff":"..."}` answers what `impact --diff - --json` answers.
#[test]
fn json_worker_analyzes_an_inline_diff_as_the_cli_does() {
    let fx = TempFixture::new("json_inline_diff");
    let diff = write_diff(
        &fx,
        "lib.rs",
        &["-pub fn target_fn() {}", "+pub fn target_fn(n: u8) {}"],
    );
    fx.write("user.rs", "pub fn user() {\n    target_fn();\n}\n");
    let run = |args: &[&str], input: &str| -> Vec<u8> {
        let mut child = Command::new(haluz_bin())
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn haluz");
        let mut stdin = child.stdin.take().expect("stdin");
        stdin.write_all(input.as_bytes()).expect("write");
        drop(stdin);
        child.wait_with_output().expect("wait").stdout
    };
    let root = fx.path().to_string_lossy().into_owned();
    let cli = |input: &str| -> Value {
        let out = run(&["impact", "--diff", "-", "--json", "--path", &root], input);
        serde_json::from_slice(&out).expect("cli json")
    };
    let requests = [
        json!({ "id": 1, "query": "impact", "diff": diff }),
        json!({ "id": 2, "query": "impact", "diff": "" }),
        json!({ "id": 3, "query": "impact", "diff": "not a diff" }),
        json!({ "id": 4, "query": "impact depth=1 user", "diff": diff, "include_source": false }),
        json!({ "id": 5, "query": "target_fn" }),
    ];
    let input: String = requests.iter().map(|r| format!("{r}\n")).collect();
    let answers: Vec<Value> = String::from_utf8(run(&["json", &root], &input))
        .expect("utf-8")
        .lines()
        .map(|l| serde_json::from_str(l).expect("json line"))
        .collect();
    assert_eq!(answers.len(), requests.len(), "{answers:?}");

    for (answer, diff) in answers.iter().zip([diff.as_str(), "", "not a diff"]) {
        let mut want = cli(diff);
        want["id"] = answer["id"].clone();
        assert_eq!(answer, &want);
    }
    assert_eq!(target_changes(&answers[0]).len(), 1, "{}", answers[0]);
    assert_eq!(answers[0]["total_direct_callers"], 1);
    assert_eq!(answers[1]["id"], 2);
    assert!(answers[1]["error"].is_string() && answers[2]["error"].is_string());
    // Words of `query` that are not read are said to be, and the source is left out.
    assert!(
        answers[3]["notes"].to_string().contains("not read"),
        "{}",
        answers[3]
    );
    assert!(answers[3]["targets"][0].get("change_lines").is_none());
    assert_eq!(answers[4]["total_defs"], 1);
}

#[test]
fn calls_with_a_file_hint_keep_the_nearest_callers_when_truncated() {
    let fx = TempFixture::new("proximity");
    fx.write("src/core/lib.rs", "pub fn hit_me() {}\n");
    let caller = |name: &str| format!("pub fn {name}() {{\n    hit_me();\n}}\n");
    for (i, rel) in [
        "a/x1.rs",
        "a/x2.rs",
        "a/x3.rs",
        "src/core/sub/near2.rs",
        "src/core/near.rs",
    ]
    .iter()
    .enumerate()
    {
        fx.write(rel, &caller(&format!("c{i}")));
    }
    let text = explore(&ExploreRequest {
        query: "src/core/lib.rs hit_me".to_string(),
        path: fx.path().to_path_buf(),
        max_results: 2,
        include_source: false,
    })
    .expect("explore succeeds");
    assert!(
        text.contains("src/core/near.rs") && text.contains("near2.rs"),
        "{text}"
    );
    assert!(!text.contains("a/x1.rs"), "{text}");
}

/// A one-hunk diff of `path` from lines prefixed with ' ', '-' or '+'; writes the post-image.
fn write_diff(fx: &TempFixture, path: &str, lines: &[&str]) -> String {
    let count = |skip: char| lines.iter().filter(|l| !l.starts_with(skip)).count();
    let mut diff = format!(
        "--- a/{path}\n+++ b/{path}\n@@ -1,{} +1,{} @@\n",
        count('+'),
        count('-')
    );
    let mut post = String::new();
    for l in lines {
        diff.push_str(l);
        diff.push('\n');
        if !l.starts_with('-') {
            post.push_str(&l[1..]);
            post.push('\n');
        }
    }
    fx.write(path, &post);
    diff
}

fn impact_json(fx: &TempFixture, diff: &str) -> Value {
    fx.write("change.diff", diff);
    let out = Command::new(haluz_bin())
        .args(["impact", "--json", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("change.diff"))
        .output()
        .expect("run impact");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("impact json")
}

/// `name@line:kind:change` per target, `change` "-" when absent.
fn target_changes(v: &Value) -> Vec<String> {
    v["targets"]
        .as_array()
        .expect("targets")
        .iter()
        .map(|t| {
            format!(
                "{}@{}:{}:{}",
                t["target"].as_str().unwrap_or("?"),
                t["start_line"],
                t["kind"].as_str().unwrap_or("?"),
                t["change"].as_str().unwrap_or("-")
            )
        })
        .collect()
}

#[test]
fn impact_diff_labels_added_signature_body_and_removed_targets() {
    let fx = TempFixture::new("impact_change_kinds");
    let diff = write_diff(
        &fx,
        "src/Svc.java",
        &[
            " public class Svc {",
            "+    public int fresh(int a) {",
            "+        return a;",
            "+    }",
            "-    public int sig(int a) {",
            "+    public int sig(int a, int b) {",
            "         return a;",
            "     }",
            "     public int bod(int a) {",
            "-        return a * 2;",
            "+        return a * 3;",
            "     }",
            "     public int multi(",
            "         int a,",
            "-        int b) {",
            "+        long b) {",
            "         return a;",
            "     }",
            "-    public int one(int a) { return a + 1; }",
            "+    public int one(int a) { return a + 2; }",
            "-    public int over(int a) {",
            "+    public int over(int a)  {",
            "-        return a;",
            "+        return a + 0;",
            "     }",
            "-    public int over(long s) {",
            "+    public int over(String s) {",
            "         return 1;",
            "     }",
            "-    public int gone() {",
            "-        return 0;",
            "-    }",
            "     void stay() {}",
            " }",
        ],
    );
    fx.write(
        "src/Use.java",
        "public class Use {\n    int a(Svc s) { return s.sig(1, 2); }\n    int b(Svc s) { return s.bod(1); }\n    int c(Svc s) { return s.multi(1, 2L); }\n    int d(Svc s) { return s.gone(); }\n    int e(Svc s) { return s.one(1); }\n    int f(Svc s) { return s.fresh(1); }\n}\n",
    );
    // Deleted definitions are traced: Java's by owner, Python's by name.
    let py = write_diff(
        &fx,
        "util.py",
        &[
            "-def gone():",
            "-    return 0",
            "-",
            " def kept():",
            "     return 1",
        ],
    );
    fx.write(
        "use.py",
        "from util import gone\n\ndef user():\n    return gone()\n",
    );
    let diff = diff + &py;
    let v = impact_json(&fx, &diff);
    let got = target_changes(&v);
    for want in [
        "Svc.fresh@2:method:added",
        "Svc.sig@5:method:signature",
        "Svc.bod@8:method:body",
        "Svc.multi@11:method:signature",
        "Svc.one@16:method:body",
        // Each changed overload is a target of its own.
        "Svc.over@17:method:body",
        "Svc.over@20:method:signature",
        "Svc.gone@null:removed:removed",
        "gone@null:removed:removed",
    ] {
        assert!(got.iter().any(|g| g == want), "{want} missing in {got:?}");
    }
    // The deleted `gone()` above it is no change of `stay`.
    assert!(!got.iter().any(|g| g.starts_with("Svc.stay@")), "{got:?}");
    // Riskiest first: removed, then signatures, then bodies, then additions.
    let rank = |g: &String| {
        ["removed", "signature", "body", "added"]
            .iter()
            .position(|k| g.ends_with(k))
    };
    assert!(
        got.windows(2).all(|w| rank(&w[0]) <= rank(&w[1])),
        "{got:?}"
    );

    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("change.diff"))
        .output()
        .expect("run impact");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("[method, signature changed]"), "{text}");
    assert!(text.contains("[method, body changed]"), "{text}");
    assert!(text.contains("[method, added]"), "{text}");
    assert!(!text.to_lowercase().contains("breaking"), "{text}");
}

/// A changed file's own lines that call what the diff removed are listed, edited or not.
#[test]
fn impact_diff_lists_callers_on_the_lines_of_changed_files() {
    let fx = TempFixture::new("impact_breaking_same_file");
    let diff = write_diff(
        &fx,
        "B.java",
        &[
            " class B {",
            "-    int gone(int a) {",
            "-        return a;",
            "-    }",
            "     int keep() { return 1; }",
            " }",
            " class C {",
            "     int x(B b) {",
            "         return b.gone(3);",
            "     }",
            "     int y(B b) {",
            "         return b.gone(",
            "-            5);",
            "+            4);",
            "     }",
            "     int z(B b) {",
            "-        return b.keep();",
            "+        return b.gone(1);",
            "     }",
            " }",
        ],
    );
    let v = impact_json(&fx, &diff);
    let gone = v["targets"]
        .as_array()
        .expect("targets")
        .iter()
        .find(|t| t["target"] == "B.gone")
        .expect("B.gone target");
    let lines: Vec<u64> = gone["direct_callers"]
        .as_array()
        .expect("callers")
        .iter()
        .map(|c| c["line"].as_u64().unwrap_or(0))
        .collect();
    for line in [6, 9, 13] {
        assert!(lines.contains(&line), "{lines:?}");
    }
    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("change.diff"))
        .output()
        .expect("run impact");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        text.contains("  - 6 `C.x`\n") && text.contains("  - 9 `C.y`\n"),
        "{text}"
    );
}

/// A free function named with its file: a receiver-less call in another file that defines the
/// name itself, or imports it from elsewhere, calls that one. Not in C (a header declares what a
/// source defines) nor across a Go package's files; a bare query still lists every call.
#[test]
fn same_named_free_functions_in_other_files_keep_their_own_calls() {
    let fx = TempFixture::new("own_free_functions");
    fx.write(
        "src/main.rs",
        "fn main() {\n    print_help();\n}\n\nfn print_help() {}\n",
    );
    fx.write(
        "src/bin/setup/main.rs",
        "fn main() {\n    print_help();\n}\n\nfn print_help() {}\n",
    );
    fx.write(
        "a.py",
        "def helper():\n    return 1\n\ndef ua():\n    return helper()\n",
    );
    fx.write(
        "b.py",
        "def helper():\n    return 2\n\ndef ub():\n    return helper()\n",
    );
    fx.write(
        "c.py",
        "from a import helper\n\ndef uc():\n    return helper()\n",
    );
    fx.write("inc/a.h", "int cfun(int x);\n");
    fx.write(
        "inc/a.c",
        "#include \"a.h\"\nint cfun(int x) { return x; }\nint use_a(void) { return cfun(1); }\n",
    );
    fx.write(
        "pkg/a.go",
        "package pkg\n\nfunc Helper() int { return 1 }\n",
    );
    fx.write(
        "pkg/b.go",
        "package pkg\n\nfunc UseB() int { return Helper() }\n",
    );
    fx.write(
        "other/c.go",
        "package other\n\nfunc Helper() int { return 2 }\n\nfunc UseC() int { return Helper() }\n",
    );

    let main_rs = run_explore(fx.path(), "src/main.rs print_help");
    assert!(main_rs.contains("src/main.rs:2"), "{main_rs}");
    assert!(!main_rs.contains("src/bin/setup/main.rs:2"), "{main_rs}");
    let bare = run_explore(fx.path(), "print_help");
    assert!(
        bare.contains("src/main.rs:2") && bare.contains("src/bin/setup/main.rs:2"),
        "{bare}"
    );
    let res = haluz::impact::run_impact_query("impact src/main.rs:5", fx.path(), 50, None)
        .expect("impact query succeeds");
    let callers: Vec<&str> = res.targets[0]
        .direct_callers
        .iter()
        .map(|c| c.path.as_str())
        .collect();
    assert_eq!(callers, vec!["src/main.rs"], "{res:?}");

    let a = run_explore(fx.path(), "a.py helper");
    assert!(
        a.contains("a.py:5") && a.contains("c.py:4") && !a.contains("b.py:5"),
        "{a}"
    );
    let b = run_explore(fx.path(), "b.py helper");
    assert!(
        b.contains("b.py:5") && !b.contains("a.py:5") && !b.contains("c.py:4"),
        "{b}"
    );

    let c = run_explore(fx.path(), "inc/a.h cfun");
    assert!(c.contains("inc/a.c:3"), "{c}");
    let go = run_explore(fx.path(), "pkg/a.go Helper");
    assert!(
        go.contains("pkg/b.go:3") && !go.contains("other/c.go:5"),
        "{go}"
    );
}

fn file_token_fixture(name: &str) -> TempFixture {
    let fx = TempFixture::new(name);
    fx.write(
        "src/a.rs",
        "pub fn helper() -> u8 { 1 }\npub fn other() -> u8 { helper() }\n\
         pub fn kind() -> &'static str { \"node_kind_x\" }\n// see src/b.rs there\n",
    );
    fx.write(
        "src/b.rs",
        "pub fn helper() -> u8 { 2 }\npub fn user() -> u8 { helper() }\n\
         pub fn text() -> &'static str { \"node_kind_x and word-only-b\" }\n",
    );
    fx.write("src/my helper.rs", "pub fn spaced() {}\n");
    fx.write("helper.rs", "pub fn root_file() {}\n");
    fx
}

/// The file of a query is the same preference before, between and after the names.
#[test]
fn file_token_scopes_the_query_wherever_it_stands() {
    let fx = file_token_fixture("file_token_place");
    let run = |q: &str| run_explore(fx.path(), q);
    let first = run("src/b.rs helper");
    assert!(
        first.contains("src/b.rs:2 in `user`") && !first.contains("src/a.rs:2 in"),
        "{first}"
    );
    assert_eq!(run("helper src/b.rs"), first);
    let two = run("src/b.rs helper user");
    assert!(two.starts_with("# helper user "), "{two}");
    assert_eq!(run("helper src/b.rs user"), two);
    assert_eq!(run("helper user src/b.rs"), two);
    assert_eq!(
        run("\"node_kind_x\" src/b.rs"),
        run("src/b.rs \"node_kind_x\"")
    );

    // Inside quotes a path is text; the file after the quoted text still counts.
    let text = run("\"see src/b.rs there\"");
    assert!(
        text.starts_with("# \"see src/b.rs there\" ") && text.contains("src/a.rs:4"),
        "{text}"
    );
    assert_eq!(
        run("\"see src/b.rs there\" src/a.rs"),
        run("src/a.rs \"see src/b.rs there\"")
    );
    // Only an existing file is one, and a file whose own name has a space stays whole.
    let missing = run("helper src/missing.rs");
    assert!(missing.contains("src/missing.rs"), "{missing}");
    let spaced = run("src/my helper.rs");
    assert!(spaced.contains("spaced"), "{spaced}");
}

/// A word that is no symbol lists its text matches in the named file, and only there.
#[test]
fn file_token_with_a_word_that_is_no_symbol_lists_its_text_matches() {
    let fx = file_token_fixture("file_token_text");
    for q in ["src/a.rs node_kind_x", "node_kind_x src/a.rs"] {
        let res = run_explore(fx.path(), q);
        assert!(
            res.starts_with("# \"node_kind_x\" — 0 def(s), 1 match(s)")
                && res.contains("[exact: literal match]")
                && res.contains("src/a.rs:3 in `kind`")
                && !res.contains("src/b.rs")
                && !res.contains("Did you mean"),
            "{res}"
        );
    }
    // In the other file only, or nowhere: still nothing.
    for q in ["src/a.rs word-only-b", "src/a.rs nowhere_at_all"] {
        let res = run_explore(fx.path(), q);
        assert!(res.contains("— 0 def(s), 0 call(s)"), "{res}");
    }
    // A name that resolves keeps its answer; the other word adds no text matches.
    let some = run_explore(fx.path(), "src/a.rs helper node_kind_x");
    assert!(!some.contains("literal match"), "{some}");
}

/// `path` a subdirectory: a file named from the repository root counts, after the
/// subdirectory's own files and never outside a locked root.
#[test]
fn file_token_from_the_repository_root_counts_in_a_subdirectory() {
    let fx = file_token_fixture("file_token_subdir");
    fs::create_dir_all(fx.path().join(".git")).expect("mkdir .git");
    let src = fx.path().join("src");
    let whole = run_explore(fx.path(), "src/b.rs helper");
    for q in ["src/b.rs helper", "helper src/b.rs"] {
        // The same answer, and that it is not of the subdirectory alone.
        let (scope, rest): (Vec<_>, Vec<_>) = run_explore(&src, q)
            .lines()
            .map(str::to_string)
            .partition(|l| l.starts_with("> Scope: "));
        assert!(scope[0].contains("named from the repository root"), "{q}");
        assert_eq!(rest, whole.lines().collect::<Vec<_>>(), "{q}");
    }
    // A leading filler word does not hide the file, wherever that is.
    for dir in [fx.path(), &src] {
        assert_eq!(
            run_explore(dir, "Find helper src/b.rs"),
            run_explore(dir, "src/b.rs Find helper")
        );
    }
    // `helper.rs` exists at the root, but the subdirectory's own files win.
    let spaced = run_explore(&src, "my helper.rs");
    assert!(spaced.contains("spaced"), "{spaced}");
    let own = run_explore(&src, "b.rs helper");
    assert!(own.contains("src/b.rs:2 in `user`"), "{own}");

    // Locked to `src`: the repository root above it is not looked at.
    let locked = haluz::resolve::explore_structured_with_ceiling(
        &ExploreRequest {
            query: "helper.rs root_file".to_string(),
            path: src.clone(),
            max_results: 50,
            include_source: true,
        },
        Some(&src),
    )
    .expect("explore succeeds");
    assert_eq!(locked.total_defs, 0, "{}", locked.format_text());
    let open = run_explore(&src, "helper.rs root_file");
    assert!(open.contains("pub fn root_file()"), "{open}");
}

/// The file given as `path` lists its text matches like a file named in the query.
#[test]
fn file_path_with_a_word_that_is_no_symbol_lists_its_text_matches() {
    let fx = file_token_fixture("file_path_text");
    fx.write("src/empty.js", "// empty.js\n");
    let res = run_explore(&fx.path().join("src/a.rs"), "node_kind_x");
    assert!(
        res.starts_with("# \"node_kind_x\" — 0 def(s), 1 match(s)")
            && res.contains("a.rs:3 in `kind`")
            && !res.contains("b.rs"),
        "{res}"
    );
    let other = run_explore(&fx.path().join("src/a.rs"), "word-only-b");
    assert!(other.contains("— 0 def(s), 0 call(s)"), "{other}");
    // Only source and config files: `.env` given as `path` does not show its text.
    fx.write("src/.env", "KEY=dotenv_value_x\n");
    let env = run_explore(&fx.path().join("src/.env"), "dotenv_value_x");
    assert!(!env.contains("KEY="), "{env}");
    // The outline of a file without definitions stays its outline.
    let outline = run_explore(&fx.path().join("src/empty.js"), "empty.js");
    assert!(!outline.contains("literal match"), "{outline}");
}

/// A removed function whose name survives as another file's own function: that file's calls are
/// to its own one, so they are no breakage.
#[test]
fn impact_removed_function_ignores_calls_of_a_surviving_homonym() {
    let fx = TempFixture::new("impact_removed_homonym");
    let diff = write_diff(
        &fx,
        "util.py",
        &[
            "-def gone():",
            "-    return 0",
            "-",
            " def kept():",
            "     return 1",
        ],
    );
    fx.write(
        "other.py",
        "def gone():\n    return 2\n\ndef uo():\n    return gone()\n",
    );
    fx.write(
        "use.py",
        "from util import gone\n\ndef user():\n    return gone()\n",
    );
    let v = impact_json(&fx, &diff);
    let gone = v["targets"]
        .as_array()
        .expect("targets")
        .iter()
        .find(|t| t["target"] == "gone")
        .expect("gone target");
    let paths: Vec<&str> = gone["direct_callers"]
        .as_array()
        .expect("callers")
        .iter()
        .filter_map(|c| c["path"].as_str())
        .collect();
    assert_eq!(paths, vec!["use.py"], "{v}");
}

/// A method without a body added to an interface, trait or abstract class lists the concrete
/// implementors; a default method or an abstract implementor not.
#[test]
fn impact_added_abstract_method_lists_implementors() {
    let fx = TempFixture::new("impact_implementors");
    let mut diff = String::new();
    for (path, lines) in [
        (
            "j/JShape.java",
            &[
                " interface JShape {",
                "     int area();",
                "+    int perim();",
                "+    default int twice() { return 2; }",
                " }",
            ][..],
        ),
        (
            "j/JBase.java",
            &[" abstract class JBase {", "+    abstract int size();", " }"][..],
        ),
        (
            "c/CsShape.cs",
            &[
                " interface ICsShape {",
                "     int Area();",
                "+    int Perim();",
                " }",
            ][..],
        ),
        (
            "t/shape.ts",
            &[
                " export interface TsShape {",
                "   area(): number;",
                "+  perim(): number;",
                "+  opt?(): number;",
                " }",
            ][..],
        ),
        (
            "r/shape.rs",
            &[
                " pub trait RShape {",
                "     fn area(&self) -> i32;",
                "+    fn perim(&self) -> i32;",
                "+    fn twice(&self) -> i32 { 2 }",
                " }",
            ][..],
        ),
        (
            "k/KShape.kt",
            &[
                " interface KShape {",
                "     fun area(): Int",
                "+    fun perim(): Int",
                " }",
            ][..],
        ),
    ] {
        diff += &write_diff(&fx, path, lines);
    }
    fx.write(
        "j/Impl.java",
        "class JSq implements JShape {\n    public int area() { return 1; }\n}\nclass JFull implements JShape {\n    public int area() { return 1; }\n    public int perim() { return 4; }\n}\nabstract class JAbs implements JShape {}\nclass JSub extends JBase {}\n",
    );
    fx.write(
        "c/Impl.cs",
        "class CsSq : ICsShape {\n    public int Area() { return 1; }\n}\nclass CsFull : ICsShape {\n    public int Area() { return 1; }\n    public int Perim() { return 4; }\n}\n",
    );
    fx.write(
        "t/impl.ts",
        "import { TsShape } from './shape';\nexport class TsSq implements TsShape {\n  area() { return 1; }\n}\n",
    );
    fx.write("r/sq.rs", "pub struct RSq;\n");
    fx.write(
        "r/imp.rs",
        "use crate::shape::RShape;\nuse crate::sq::RSq;\nimpl RShape for RSq {\n    fn area(&self) -> i32 { 1 }\n}\npub struct RFull;\nimpl RShape for RFull {\n    fn area(&self) -> i32 { 1 }\n    fn perim(&self) -> i32 { 4 }\n}\n",
    );
    fx.write(
        "k/Impl.kt",
        "class KSq : KShape {\n    override fun area() = 1\n}\n",
    );
    let v = impact_json(&fx, &diff);
    let implementors = |target: &str| -> Vec<String> {
        v["targets"]
            .as_array()
            .expect("targets")
            .iter()
            .filter(|t| t["target"] == target)
            .flat_map(|t| t["implementors"].as_array().cloned().unwrap_or_default())
            .filter_map(|i| i["name"].as_str().map(str::to_string))
            .collect()
    };
    // Every concrete implementor, those already defining the method too (`JFull`).
    assert_eq!(implementors("JShape.perim"), vec!["JSq", "JFull"], "{v}");
    assert_eq!(implementors("JBase.size"), vec!["JSub"], "{v}");
    assert_eq!(
        implementors("ICsShape.Perim"),
        vec!["CsSq", "CsFull"],
        "{v}"
    );
    assert_eq!(implementors("TsShape.perim"), vec!["TsSq"], "{v}");
    assert_eq!(implementors("RShape.perim"), vec!["RSq", "RFull"], "{v}");
    assert_eq!(implementors("KShape.perim"), vec!["KSq"], "{v}");
    for none in ["JShape.twice", "TsShape.opt", "RShape.twice"] {
        assert!(implementors(none).is_empty(), "{none}: {v}");
    }
}

/// Definitions deleted from a test file are not traced, and the unreferenced removals share one
/// note.
#[test]
fn impact_removed_test_definitions_are_skipped_and_unreferenced_notes_merged() {
    let fx = TempFixture::new("impact_removed_tests");
    let mut diff = write_diff(
        &fx,
        "tests/test_util.py",
        &[
            "-def test_one():",
            "-    assert True",
            "-",
            "-def helper_two():",
            "-    return 2",
        ],
    );
    diff += &write_diff(
        &fx,
        "util.py",
        &[
            "-def gone_a():",
            "-    return 1",
            "-",
            "-def gone_b():",
            "-    return 2",
            " def kept():",
            "     return 3",
        ],
    );
    let v = impact_json(&fx, &diff);
    let targets: Vec<&str> = v["targets"]
        .as_array()
        .expect("targets")
        .iter()
        .filter_map(|t| t["target"].as_str())
        .collect();
    assert!(
        !targets
            .iter()
            .any(|t| t.contains("test_one") || t.contains("helper_two")),
        "{v}"
    );
    let notes: Vec<&str> = v["notes"]
        .as_array()
        .expect("notes")
        .iter()
        .filter_map(|n| n.as_str())
        .collect();
    let merged: Vec<&&str> = notes
        .iter()
        .filter(|n| n.contains("nothing references"))
        .collect();
    assert_eq!(merged.len(), 1, "{notes:?}");
    assert!(
        merged[0].contains("`gone_a`") && merged[0].contains("`gone_b`"),
        "{notes:?}"
    );
    assert!(
        !notes
            .iter()
            .any(|n| n.contains("test_one") || n.contains("helper_two")),
        "{notes:?}"
    );
}

/// A call of the target's name on a receiver of unknown type is no caller, but no silent zero
/// either; one on a receiver known to be another type is simply not the target's.
#[test]
fn impact_counts_calls_whose_receiver_type_is_unknown() {
    let fx = TempFixture::new("impact_unresolved_calls");
    fx.write(
        "A.java",
        "class A {\n    void gone(int x) {}\n}\nclass B {\n    void gone(int x) {}\n}\nclass U {\n    void u(B b) {\n        Lib.make().gone(1);\n        b.gone(2);\n    }\n}\n",
    );
    let res = haluz::impact::run_impact_query("impact A.gone", fx.path(), 50, None)
        .expect("impact query succeeds");
    let t = &res.targets[0];
    assert_eq!((t.total_direct, t.unresolved_calls), (0, 1), "{res:?}");
    let text = res.format_text();
    assert!(
        text.contains("1 more call(s) of that name on a receiver of unknown type not counted"),
        "{text}"
    );
}

/// A call left out because its receiver's type is unknown is admitted in the header, unless no
/// method of the owner takes its argument count.
#[test]
fn header_admits_calls_whose_receiver_type_is_unknown() {
    let cases = [
        (
            "A.java",
            "class A {\n    void gone(int x) {}\n}\nclass B {\n    void gone(int x) {}\n}\nclass U {\n    void u(B b) {\n        Lib.make().gone(1);\n        Lib.make().gone(1, 2);\n        b.gone(2);\n    }\n}\n",
        ),
        (
            "A.cs",
            "class A {\n    public void gone(int x) {}\n}\nclass B {\n    public void gone(int x) {}\n}\nclass U {\n    void u(B b) {\n        Lib.make().gone(1);\n        Lib.make().gone(1, 2);\n        b.gone(2);\n    }\n}\n",
        ),
        (
            "a.ts",
            "import { pkg } from \"pkg\";\nexport class A {\n  gone(x: number) {}\n}\nexport class B {\n  gone(x: number) {}\n}\nexport function u(b: B, a: any, r: string | Request) {\n  a.gone(1);\n  b.gone(2);\n  localStorage.gone(3);\n  pkg.gone(4);\n  r.gone(5);\n  Math.max(1, 2).gone(6);\n}\n",
        ),
    ];
    for (file, src) in cases {
        let fx = TempFixture::new("header_unknown");
        fx.write(file, src);
        let text = explore(&ExploreRequest {
            query: "A.gone".to_string(),
            path: fx.path().to_path_buf(),
            max_results: 50,
            include_source: true,
        })
        .expect("query succeeds");
        assert!(
            text.contains("1 on a receiver of unknown type)"),
            "{file}: {text}"
        );
        let line = 1
            + (src.lines())
                .position(|l| l.contains("gone(1)"))
                .expect("fixture call");
        let section = format!("## Receiver of unknown type\n- {file}:{line}\n");
        assert!(text.contains(&section), "{file}: {text}");
        assert!(!text.contains("gone(1)"), "{file}: {text}");
    }
}

/// Non-test files come before test files, each with its lines ascending and capped.
#[test]
fn unknown_receiver_calls_are_listed_by_file() {
    let fx = TempFixture::new("header_unknown_files");
    fx.write("a.ts", "export class A {\n  gone(x: number) {}\n}\n");
    fx.write("z.ts", "export class Z {\n  gone() {}\n}\n");
    let calls = |n| {
        format!(
            "export function u(a: any) {{\n{}}}\n",
            "  a.gone(1);\n".repeat(n)
        )
    };
    fx.write("a.test.ts", &calls(1));
    fx.write("b.ts", &calls(10));
    fx.write("c.ts", &calls(1));
    let text = explore(&ExploreRequest {
        query: "A.gone".to_string(),
        path: fx.path().to_path_buf(),
        max_results: 50,
        include_source: false,
    })
    .expect("query succeeds");
    let section = "## Receiver of unknown type\n- b.ts:2, 3, 4, 5, 6, 7, 8, 9 (+2)\n- c.ts:2\n- a.test.ts:2\n";
    assert!(text.contains(section), "{text}");

    // From a subdirectory the places are written from the repository root, as call rows are.
    fx.write(".git/HEAD", "ref: refs/heads/main\n");
    fx.write("src/a.ts", "export class S {\n  sub(x: number) {}\n}\n");
    fx.write("src/z.ts", "export class Z {\n  sub() {}\n}\n");
    fx.write("src/u.ts", "export function u(a: any) {\n  a.sub(1);\n}\n");
    let text = run_explore(&fx.path().join("src"), "S.sub");
    let section = "## Receiver of unknown type\n- src/u.ts:2\n";
    assert!(text.contains(section), "{text}");
}

/// Rows listed only because no other type has the name fill what the stronger rows leave.
#[test]
fn unknown_receiver_rows_come_after_the_cap_of_stronger_ones() {
    let fx = TempFixture::new("unknown_rows_cap");
    fx.write(
        "a.py",
        "def a(x):\n    x.gone()\n    x.gone()\n    x.gone()\n",
    );
    fx.write(
        "z.py",
        "class A:\n    def gone(self): pass\n\ndef z(a: A):\n    a.gone()\n    a.gone()\n",
    );
    let rows = |max_results| {
        let text = explore(&ExploreRequest {
            query: "A.gone".to_string(),
            path: fx.path().to_path_buf(),
            max_results,
            include_source: false,
        })
        .expect("query succeeds");
        assert!(text.contains("5 call(s)"), "{text}");
        (
            text.matches("- z.py:").count(),
            text.matches("- a.py:").count(),
        )
    };
    // The definition is a `z.py` line too.
    assert_eq!(rows(2), (3, 0));
    assert_eq!(rows(3), (3, 1));
}

/// Lines that name the symbol and got no row are counted, so that `0 call(s)` never stands alone.
#[test]
fn lines_no_row_speaks_for_are_counted() {
    let fx = TempFixture::new("unclassified");
    fx.write(
        "a.go",
        "package a\n\ntype Fn func(string)\n\n// handleReq in a comment\nfunc handleReq(s string) {}\n\nvar routes = handleReq != nil\nvar list = handleReq == nil\n\nfunc run() {\n\thandleReq(\"x\")\n\tf := (handleReq)\n\tf(\"y\")\n\tcalled()\n}\n\nfunc idleReq(s string) {}\n\nfunc called() {}\n",
    );
    fx.write(
        "b.go",
        "package a\n\nvar other = handleReq == nil\nvar idles = idleReq == nil\n",
    );
    let handle = "> Note: 4 more line(s) in 2 file(s) mention `handleReq`, unclassified; try \"handleReq\"\n";
    let idle =
        "> Note: 1 more line(s) in 1 file(s) mention `idleReq`, unclassified; try \"idleReq\"\n";
    let text = run_explore(fx.path(), "idleReq");
    assert!(
        text.contains("1 def(s), 0 call(s)") && text.contains(idle),
        "{text}"
    );
    // The definition, the call and the comment are no part of the count.
    let text = run_explore(fx.path(), "handleReq");
    assert!(
        text.contains("1 def(s), 1 call(s)") && text.contains(handle),
        "{text}"
    );
    let text = run_explore(fx.path(), "called");
    assert!(
        text.contains("1 call(s)") && !text.contains("unclassified"),
        "{text}"
    );
    // A list has a note per name.
    let text = run_explore(fx.path(), "handleReq idleReq");
    assert!(text.contains(&format!("{handle}{idle}")), "{text}");

    let res = haluz::impact::run_impact_query("impact idleReq", fx.path(), 50, None)
        .expect("impact query succeeds");
    let t = &res.targets[0];
    assert_eq!(
        (t.unclassified_lines, t.unclassified_files),
        (1, 1),
        "{res:?}"
    );
    assert_eq!(res.blast_radius, "low", "{res:?}");
    let text = res.format_text();
    let said = "; 1 more line(s) in 1 file(s) mention that name, unclassified; try \"idleReq\"\n";
    assert!(text.contains(said), "{text}");
}

/// A place under `## Receiver of unknown type` and a call counted as another type's are said
/// already; `--json` and the worker have the count of the rest.
#[test]
fn a_place_already_told_is_not_unclassified() {
    let fx = TempFixture::new("unclassified_json");
    fx.write(
        "a.ts",
        "export class A {\n  gone(x: number) {}\n}\nexport class B {\n  gone(x: number) {}\n}\n",
    );
    fx.write(
        "u.ts",
        "import { B } from \"./a\";\nexport function u(a: any, b: B) {\n  a.gone(1);\n  b.gone(2);\n  log(\"gone\");\n}\n",
    );
    let root = fx.path().display().to_string();
    let cli = Command::new(haluz_bin())
        .args(["-q", "A.gone", "--json", "--path", &root])
        .output()
        .expect("run haluz");
    let val: Value = serde_json::from_slice(&cli.stdout).expect("json");
    assert_eq!(val["unresolved_out"], 1, "{val}");
    assert_eq!(val["filtered_out"], 2, "{val}");
    // The string; `B.gone` where it is defined is B's own member, not a use left unsaid.
    assert_eq!(val["unclassified_out"], 1, "{val}");
    assert_eq!(val["unclassified_files"], 1, "{val}");
}

/// Only what the answer shows or counts is accounted for: not a mention in the definition's body,
/// a template's row of the other kind, nor code beside a configuration key.
#[test]
fn a_dropped_row_leaves_its_line_unclassified() {
    let fx = TempFixture::new("unclassified_dropped");
    fx.write(
        "m.py",
        "def shadow_it():\n    print(\"shadow_it\")\n\ndef go(settings):\n    return settings.retry_max\n",
    );
    fx.write("conf/app.yml", "retry_max: 3\n");
    fx.write(
        "a.html",
        "<user-card></user-card>\n<div class=\"user-card\"></div>\n",
    );
    fx.write(
        "t.ts",
        "export class A {\n  save() {}\n}\nexport class B {\n  save() {}\n}\nlog(\"save\");\n",
    );
    for (query, lines) in [
        ("shadow_it", 1),
        ("retry_max", 1),
        (".user-card", 1),
        ("A.save", 1),
        ("A.save B.save", 1),
    ] {
        let text = run_explore(fx.path(), query);
        let note = format!("> Note: {lines} more line(s) in 1 file(s) mention `");
        assert!(text.contains(&note), "{query}: {text}");
    }
}

/// Calls on a receiver of unknown type may be callers: they raise the level as callers do.
#[test]
fn impact_level_counts_calls_whose_receiver_type_is_unknown() {
    let level_beside = |other: &str, file: &str, calls: usize| {
        let fx = TempFixture::new("impact_level_unknown");
        fx.write("a.ts", "export class A {\n  gone(x: number) {}\n}\n");
        fx.write(
            "z.ts",
            &format!("export class Z {{\n  {other}() {{}}\n}}\n"),
        );
        let body = "  a.gone(1);\n".repeat(calls);
        fx.write(file, &format!("export function u(a: any) {{\n{body}}}\n"));
        let res = haluz::impact::run_impact_query("impact A.gone", fx.path(), 50, None)
            .expect("impact query succeeds");
        let t = &res.targets[0];
        (t.total_direct, t.unresolved_calls, res.blast_radius)
    };
    let level = |file: &str, calls: usize| {
        let (direct, counted, level) = level_beside("gone", file, calls);
        assert_eq!((direct, counted), (0, calls));
        // Listed because no other type has the name, they weigh the same. Past 20 they are
        // counted places again.
        let (direct, counted, listed) = level_beside("other", file, calls);
        let expected = match calls {
            21.. => (0, calls),
            _ if file.contains(".test.") => (0, 0),
            _ => (calls, 0),
        };
        assert_eq!((direct, counted), expected);
        assert_eq!(listed, level);
        level
    };
    assert_eq!(level("u.ts", 5), "low");
    assert_eq!(level("u.ts", 6), "medium");
    assert_eq!(level("u.ts", 20), "medium");
    assert_eq!(level("u.ts", 21), "high");
    assert_eq!(level("u.test.ts", 20), "low");
    assert_eq!(level("u.test.ts", 21), "low");

    // Rust's tests sit in the source file.
    let fx = TempFixture::new("impact_level_inline_tests");
    let calls = "        x.gone_by();\n".repeat(21);
    fx.write(
        "src/lib.rs",
        &format!(
            "pub struct A;\nimpl A {{\n    pub fn gone_by(&self) {{}}\n}}\npub struct B;\nimpl B {{\n    pub fn gone_by(&self) {{}}\n}}\n#[cfg(test)]\nmod tests {{\n    #[test]\n    fn t() {{\n        let x = other::make();\n{calls}    }}\n}}\n"
        ),
    );
    let res = haluz::impact::run_impact_query("impact A.gone_by", fx.path(), 50, None)
        .expect("impact query succeeds");
    assert_eq!(res.targets[0].unresolved_calls, 21, "{res:?}");
    assert_eq!(res.blast_radius, "low", "{res:?}");
}

/// A caller listed on a receiver of unknown type is a guess at every depth: its own are not.
#[test]
fn impact_does_not_follow_callers_with_an_unknown_receiver() {
    let fx = TempFixture::new("impact_unknown_hops");
    fx.write(
        "a.py",
        "class A:\n    def gone(self): pass\n\nclass B:\n    def pass_on(self, a: A):\n        a.gone()\n\ndef middle(x):\n    x.pass_on(1)\n\ndef outermost():\n    middle(2)\n",
    );
    let res = haluz::impact::run_impact_query("impact depth=3 A.gone", fx.path(), 50, None)
        .expect("impact query succeeds");
    let t = &res.targets[0];
    assert_eq!((t.total_direct, t.total_transitive), (1, 1), "{res:?}");
}

/// `--json`, the worker and `--rows` give the places the text answer lists.
#[test]
fn unknown_receiver_places_reach_json_and_rows() {
    let fx = TempFixture::new("unknown_places_json");
    fx.write("a.ts", "export class A {\n  gone(x: number) {}\n}\n");
    fx.write("z.ts", "export class Z {\n  gone() {}\n}\n");
    fx.write("a.test.ts", "function t(a: any) { a.gone(1); }\n");
    fx.write(
        "b.ts",
        "export function u(a: any) {\n  a.gone(1); a.gone(2);\n  a.gone(3);\n}\n",
    );
    let run = |args: &[&str], stdin: &str| {
        let mut child = Command::new(haluz_bin())
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn haluz");
        (child.stdin.take().expect("stdin"))
            .write_all(stdin.as_bytes())
            .expect("write stdin");
        let out = child.wait_with_output().expect("run haluz");
        String::from_utf8(out.stdout).expect("utf-8")
    };
    let root = fx.path().display().to_string();
    let places =
        json!([{ "path": "b.ts", "lines": [2, 3] }, { "path": "a.test.ts", "lines": [1] }]);
    let cli = run(&["-q", "A.gone", "--json", "--path", &root], "");
    let worker = run(
        &["json", &root],
        "{\"query\":\"A.gone\",\"include_source\":false}\n",
    );
    for out in [cli, worker] {
        let val: Value = serde_json::from_str(&out).expect("json");
        assert_eq!(val["unresolved_at"], places, "{val}");
        assert_eq!(val["unresolved_out"], 4, "{val}");
        assert_eq!(val["filtered_out"], 4, "{val}");
        assert_eq!(val["unclassified_out"], 0, "{val}");
        assert_eq!(val["unclassified_files"], 0, "{val}");
    }
    assert_eq!(
        run(&["-q", "A.gone", "--rows", "--path", &root], ""),
        "b.ts:2 [receiver of unknown type]\nb.ts:3 [receiver of unknown type]\na.test.ts:1 [receiver of unknown type]\n"
    );
}

/// Beside production callers tests get 8 rows by default, and as many as a larger `max_results`.
#[test]
fn test_rows_follow_a_raised_max_results() {
    let fx = TempFixture::new("test_rows_cap");
    fx.write(
        "a.py",
        "def price(x):\n    return x\n\ndef go():\n    price(1)\n",
    );
    fx.write(
        "test_a.py",
        &format!(
            "from a import price\n\ndef test_a():\n{}",
            "    price(2)\n".repeat(30)
        ),
    );
    let tests = |max_results| {
        let res = haluz::resolve::explore_structured(&ExploreRequest {
            query: "price".to_string(),
            path: fx.path().to_path_buf(),
            max_results,
            include_source: false,
        })
        .expect("query succeeds");
        let more = res.format_text().contains("more test calls");
        (res.calls.len(), res.test_calls.len(), more)
    };
    assert_eq!(tests(20), (1, 8, true));
    assert_eq!(tests(5), (1, 5, true));
    assert_eq!(tests(25), (1, 25, true));
    assert_eq!(tests(50), (1, 30, false));
}

/// `haluz .. | head`: the reader closes the pipe before the whole answer is written.
#[test]
fn a_closed_stdout_ends_the_run_quietly() {
    let fx = TempFixture::new("closed_pipe");
    // More than a pipe holds.
    let calls = format!("        this.run({}1);\n", "1 + ".repeat(200)).repeat(400);
    fx.write(
        "a.ts",
        &format!("class A {{\n    run(x: number) {{}}\n    go() {{\n{calls}    }}\n}}\n"),
    );
    for args in [
        &["-q", "A.run", "-n", "200"][..],
        &["-q", "A.run", "-n", "200", "--json"],
        &["-q", "A.run", "-n", "200", "--rows"],
        &["impact", "A.run", "--json"],
        &["impact", "A.run"],
        &["--version"],
    ] {
        let mut child = Command::new(haluz_bin())
            .args(args)
            .arg("--path")
            .arg(fx.path())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn haluz");
        drop(child.stdout.take());
        let out = child.wait_with_output().expect("run haluz");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{args:?}: {stderr}");
        // An old kernel's sandbox warning aside.
        let quiet = (stderr.lines()).all(|l| l.starts_with("warning: running WITHOUT"));
        assert!(quiet, "{args:?}: {stderr}");
    }
}

/// What a name alone gets beyond the plain lookup it gets in a list too: the repository around
/// the subdirectory, the only similar name; and no odd word spoils the others.
#[test]
fn a_list_answers_each_name_as_it_would_be_alone() {
    let fx = TempFixture::new("list_alone");
    fx.write(".git/HEAD", "ref: refs/heads/main\n");
    fx.write(
        "sub/a.py",
        "class A:\n    def inner(self): pass\n\ndef price(): pass\n",
    );
    fx.write(
        "other/b.py",
        "class B:\n    def outer(self): pass\n\nclass ClickUpClient: pass\n",
    );
    fx.write("sub/J.java", "class J {\n    void f(int a) {}\n}\n");
    fx.write("c.py", "# Oops! page not found\ndef page(): pass\n");
    let sub = fx.path().join("sub");
    let out = run_explore(&sub, "A.inner B.outer A.nope");
    assert!(
        out.contains("2 def(s)")
            && out.contains("- sub/a.py:2 [A]")
            && out.contains("- other/b.py:2 [B]")
            && out.contains("> Note: `B.outer`: no matches in subdirectory `sub`, expanded")
            && out.contains("> Note: not found: `A.nope`\n"),
        "{out}"
    );
    let out = run_explore(fx.path(), "ClickUp A.inner");
    assert!(
        out.contains("2 def(s)")
            && out.contains("`type ClickUpClient`")
            && out.contains("no `ClickUp`; showing `ClickUpClient`"),
        "{out}"
    );
    // A file beside names without its path is neither outlined nor called missing.
    for dir in [fx.path(), sub.as_path()] {
        let out = run_explore(dir, "b.py A.inner");
        assert!(
            out.contains("> Note: `b.py` is a file")
                && out.contains("1 def(s)")
                && !out.contains("not found"),
            "{out}"
        );
    }
    // A name missing in the named file is said with it.
    let out = run_explore(fx.path(), "sub/a.py A.inner nope");
    assert!(
        out.contains("- sub/a.py:2 [A]") && out.contains("not found: `sub/a.py nope`"),
        "{out}"
    );
    // A path that does not exist, a comma without a space.
    let out = run_explore(fx.path(), "Views/index.py A.inner");
    assert!(
        out.contains("- sub/a.py:2 [A]") && out.contains("not found: `Views`, `index.py`"),
        "{out}"
    );
    let out = run_explore(fx.path(), "ClickUpClient,price A.inner");
    assert!(
        out.contains("3 def(s)") && !out.contains("not found"),
        "{out}"
    );
    // A signature alone without its overload stays in the subdirectory.
    let out = run_explore(&sub, "J.f(int, String)");
    assert!(
        out.contains("not found: `J.f(int, String)`") && !out.contains("expanded"),
        "{out}"
    );
    // A message is still searched as text.
    let out = run_explore(fx.path(), "Oops! page not found");
    assert!(
        out.contains("## Matches") && out.contains("c.py:1"),
        "{out}"
    );
}

/// A script beside a Java method calls something else, whatever its receiver is.
#[test]
fn header_does_not_admit_calls_of_a_language_that_cannot_call_the_method() {
    let fx = TempFixture::new("header_unknown_lang");
    fx.write("A.java", "class A {\n    void gone(int x) {}\n}\n");
    fx.write("a.ts", "export function u(a: any) {\n  a.gone(1);\n}\n");
    fx.write("b.py", "def u(a):\n    a.gone(1)\n");
    let text = explore(&ExploreRequest {
        query: "A.gone".to_string(),
        path: fx.path().to_path_buf(),
        max_results: 50,
        include_source: true,
    })
    .expect("query succeeds");
    assert!(!text.contains("unknown type"), "{text}");
}

/// Two terms of one method name leave out the same call.
#[test]
fn header_counts_an_unknown_call_of_two_terms_once() {
    let fx = TempFixture::new("header_unknown_terms");
    let src = "class A {\n  gone(x) {}\n}\nclass B {\n  gone(x) {}\n}\nfunction u(a: any) {\n  a.gone(1);\n}\n";
    fx.write("a.ts", src);
    let text = explore(&ExploreRequest {
        query: "A.gone B.gone".to_string(),
        path: fx.path().to_path_buf(),
        max_results: 50,
        include_source: true,
    })
    .expect("query succeeds");
    assert!(text.contains("1 on a receiver of unknown type"), "{text}");
}

#[test]
fn impact_diff_keeps_the_riskiest_targets_under_the_cap() {
    let fx = TempFixture::new("impact_risk_cap");
    let mut lines: Vec<String> = Vec::new();
    for i in 0..25 {
        lines.push(format!("+pub fn new_{i}() {{}}"));
    }
    for l in ["", "pub fn core_fn() -> i32 {"] {
        lines.push(format!(" {l}"));
    }
    lines.push("-    1".into());
    lines.push("+    2".into());
    lines.push(" }".into());
    let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
    let diff = write_diff(&fx, "src/lib.rs", &refs);
    fx.write("src/user.rs", "pub fn user() -> i32 {\n    core_fn()\n}\n");
    let v = impact_json(&fx, &diff);
    let got = target_changes(&v);
    assert_eq!(got.len(), 20, "{got:?}");
    assert!(got[0].starts_with("core_fn@"), "{got:?}");
    assert_eq!(
        v["omitted_targets"].as_array().map(Vec::len),
        Some(6),
        "{v}"
    );
    let notes = v["notes"].to_string();
    assert!(notes.contains("6 additional target(s) omitted"), "{notes}");
}

/// Targets past the cap are all named, by file, in a form that pastes back as a query.
#[test]
fn impact_text_lists_omitted_targets_as_a_query() {
    let fx = TempFixture::new("impact_omitted_list");
    let lines: Vec<String> = (0..25).map(|i| format!("+pub fn new_{i}() {{}}")).collect();
    let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
    let diff = write_diff(&fx, "src/lib.rs", &refs);
    let v = impact_json(&fx, &diff);
    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("change.diff"))
        .output()
        .expect("run impact");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        text.contains("- 5 more target(s) past the cap of 20 are named at the end; every removed or re-declared one is analyzed here\n")
            && !text.contains("target list capped at"),
        "{text}"
    );
    let listed = text
        .split("## Omitted Targets")
        .nth(1)
        .and_then(|s| s.lines().find_map(|l| l.strip_prefix("- src/lib.rs: ")))
        .unwrap_or_default();
    let names: Vec<&str> = listed.split(' ').collect();
    let want: Vec<&str> = v["omitted_targets"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect();
    assert_eq!(names, want, "{text}");

    let query = format!("impact {listed}");
    let again =
        haluz::impact::run_impact_query(&query, fx.path(), 50, None).expect("pasted names resolve");
    let mut got: Vec<&str> = again.targets.iter().map(|t| t.target.as_str()).collect();
    let mut want = want;
    got.sort_unstable();
    want.sort_unstable();
    assert_eq!(got, want, "{}", again.format_text());
}

/// Transitive callers and tests of one file that share a tag say it once, before them; a
/// mixed run keeps each caller's own.
#[test]
fn impact_text_says_the_tag_of_a_run_once() {
    let fx = TempFixture::new("impact_run_tag");
    fx.write("src/Shape.java", "interface Shape {\n    int area();\n}\n");
    fx.write(
        "src/Sq.java",
        "class Sq implements Shape {\n    public int area() { return 4; }\n}\n",
    );
    fx.write(
        "src/Lane.java",
        "interface Lane {\n    int a(Shape s);\n}\n",
    );
    fx.write(
        "src/Vse.java",
        "class Vse implements Lane {\n    public int a(Shape s) { return s.area(); }\n    int b(Shape s) { return s.area(); }\n}\n",
    );
    fx.write(
        "src/Top.java",
        "class Top {\n    int x(Lane l, Shape s) { return l.a(s); }\n    int y(Lane l, Shape s) { return l.a(s); }\n    int p(Vse v, Shape s) { return v.b(s); }\n    int q(Lane l, Vse v, Shape s) { return v.b(s) + l.a(s); }\n}\n",
    );
    fx.write(
        "src/test/java/VseTest.java",
        "import org.junit.jupiter.api.Test;\nclass VseTest {\n    @Test void one(Shape s) { s.area(); }\n    @Test void two(Shape s) { s.area(); }\n}\n",
    );
    let res = haluz::impact::run_impact_query("impact Sq.area", fx.path(), 50, None)
        .expect("impact query succeeds");
    let text = res.format_text_with_options(false);
    assert!(
        text.contains(
            "- src/Top.java: [hierarchy] 2 `x`, 3 `y` via `Vse.a`; 4 `p` via `Vse.b`; 5 `q` [hierarchy] via `Vse.a`\n"
        ) && text.contains("- src/test/java/VseTest.java: [hierarchy] `one`, `two`\n"),
        "{text}"
    );
}

/// Callers of a file are grouped under it; a weak match keeps its confidence, and a cut says
/// how many it left out.
#[test]
fn impact_text_groups_callers_by_file_and_counts_cuts() {
    let fx = TempFixture::new("impact_grouped");
    fx.write("src/Shape.java", "interface Shape {\n    int area();\n}\n");
    fx.write(
        "src/Sq.java",
        "class Sq implements Shape {\n    public int area() { return 4; }\n}\n",
    );
    fx.write(
        "src/Use.java",
        "class Use {\n    int viaIface(Shape s) { return s.area(); }\n    int direct(Sq q) { return q.area(); }\n    int twice(Sq q) { return q.area() + q.area(); }\n}\n",
    );
    let res = haluz::impact::run_impact_query("impact Sq.area", fx.path(), 50, None)
        .expect("impact query succeeds");
    let text = res.format_text();
    assert!(
        text.contains("### Direct callers\n- src/Use.java\n  [hierarchy: ")
            && text.contains(")]\n  - 2 `viaIface`\n")
            && text.contains("\n  [exact]\n  - 3 `direct`\n    int direct(Sq q)")
            && text.contains("\n  - 4 `twice`\n")
            && text.matches("src/Use.java").count() == 1,
        "{text}"
    );

    // A tag among a mixed file's rows ends with that file: the next file names its own.
    fx.write(
        "src/Vse.java",
        "class Vse {\n    int a(Shape s) { return s.area(); }\n    int b(Shape s) { return s.area(); }\n}\n",
    );
    let res = haluz::impact::run_impact_query("impact Sq.area", fx.path(), 50, None)
        .expect("impact query succeeds");
    let text = res.format_text_with_options(false);
    assert!(
        text.contains("\n  [exact]\n  - 3 `direct`\n  - 4 `twice`\n[hierarchy: ")
            && text.contains(")]\n- src/Vse.java\n  - 2 `a`\n  - 3 `b`\n"),
        "{text}"
    );
    std::fs::remove_file(fx.path().join("src/Vse.java")).expect("remove fixture file");

    let res = haluz::impact::run_impact_query("impact Sq.area", fx.path(), 1, None)
        .expect("impact query succeeds");
    let text = res.format_text();
    assert!(
        text.contains("### Direct callers\n[hierarchy: ")
            && text.contains(")]\n- src/Use.java:2 `viaIface`\n")
            && text.contains("\n- ... 2 more direct caller(s) past max_results\n"),
        "{text}"
    );
}

/// The blast radius counts direct and transitive callers whatever the change.
#[test]
fn impact_blast_radius_counts_direct_and_transitive_callers() {
    // `leaf` has one direct caller and 40 transitive ones over 11 files.
    let fx = TempFixture::new("impact_body_radius");
    let mut hub = String::from("pub fn hub() -> i32 {\n    leaf()\n}\n");
    for i in 0..30 {
        hub.push_str(&format!("pub fn c_{i}() -> i32 {{\n    hub()\n}}\n"));
    }
    fx.write("src/hub.rs", &hub);
    for f in 0..10 {
        fx.write(
            &format!("src/f{f}.rs"),
            &format!("pub fn g_{f}() -> i32 {{\n    hub()\n}}\n"),
        );
    }
    let body = write_diff(
        &fx,
        "src/lib.rs",
        &[" pub fn leaf() -> i32 {", "-    1", "+    2", " }"],
    );
    let v = impact_json(&fx, &body);
    assert_eq!(target_changes(&v), ["leaf@1:function:body"], "{v}");
    assert_eq!(v["blast_radius"], "high", "{v}");

    let sig = write_diff(
        &fx,
        "src/lib.rs",
        &[
            "-pub fn leaf() -> i32 {",
            "+pub fn leaf() -> i64 {",
            "     2",
            " }",
        ],
    );
    let v = impact_json(&fx, &sig);
    assert_eq!(v["blast_radius"], "high", "{v}");
}

#[test]
fn impact_diff_targets_a_changed_field_instead_of_its_type() {
    // (file, diff lines, caller file, caller, expected target)
    let cases: &[(&str, &[&str], &str, &str, &str)] = &[
        (
            "Cfg.cs",
            &[
                " public class Cfg {",
                "-    public int Timeout { get; set; }",
                "+    public long Timeout { get; set; }",
                "     public int Other { get; set; }",
                " }",
            ],
            "Use.cs",
            "public class Use {\n    public long F(Cfg c) {\n        return c.Timeout;\n    }\n}\n",
            "Cfg.Timeout@2:field:signature",
        ),
        (
            "Cfg.java",
            &[
                " public class Cfg {",
                "-    public int timeout = 5;",
                "+    public long timeout = 5;",
                "     public int other = 1;",
                " }",
            ],
            "Use.java",
            "public class Use {\n    long f(Cfg c) {\n        return c.timeout;\n    }\n}\n",
            "Cfg.timeout@2:field:signature",
        ),
        (
            "Conf.java",
            &[
                " import lombok.Getter;",
                " @Getter",
                " public class Conf {",
                "-    private int retries = 3;",
                "+    private int retries = 4;",
                "     private int other;",
                " }",
            ],
            "Use.java",
            "public class Use {\n    int f(Conf c) {\n        return c.getRetries();\n    }\n}\n",
            "Conf.retries@4:field:body",
        ),
        (
            "opts.ts",
            &[
                " export interface Opts {",
                "-  timeout: number;",
                "+  timeout: string;",
                "   verbose: boolean;",
                " }",
            ],
            "use.ts",
            "import { Opts } from './opts';\nexport function f(o: Opts) {\n  return o.timeout;\n}\n",
            "Opts.timeout@2:field:signature",
        ),
        (
            "cfg.py",
            &[
                " class Cfg:",
                "-    timeout = 5",
                "+    timeout = 6",
                "     retries = 1",
            ],
            "use.py",
            "from cfg import Cfg\n\ndef f(c: Cfg):\n    return c.timeout\n",
            "Cfg.timeout@2:field:body",
        ),
        (
            "src/cfg.rs",
            &[
                " pub struct Cfg {",
                "-    pub timeout: u32,",
                "+    pub timeout: u64,",
                "     pub other: u32,",
                " }",
            ],
            "src/use.rs",
            "pub fn f(c: &Cfg) -> u64 {\n    c.timeout\n}\n",
            "Cfg.timeout@2:field:signature",
        ),
        (
            "cfg.go",
            &[
                " package main",
                " type Cfg struct {",
                "-\tTimeout int",
                "+\tTimeout int64",
                " \tOther int",
                " }",
            ],
            "use.go",
            "package main\nfunc f(c *Cfg) int64 {\n\treturn c.Timeout\n}\n",
            "Cfg.Timeout@3:field:signature",
        ),
    ];
    for (file, lines, user, user_src, want) in cases {
        let fx = TempFixture::new("impact_field");
        let diff = write_diff(&fx, file, lines);
        fx.write(user, user_src);
        let v = impact_json(&fx, &diff);
        assert_eq!(target_changes(&v), [*want], "{file}: {v}");
        assert_eq!(v["total_direct_callers"], 1, "{file}: {v}");
    }
}

#[test]
fn impact_diff_falls_back_to_the_type_when_members_are_not_resolved() {
    // No access of `Cfg.timeout` resolves through an untyped receiver: the class stands for it.
    let fx = TempFixture::new("impact_field_fallback");
    let diff = write_diff(
        &fx,
        "cfg.py",
        &[
            " class Cfg:",
            "-    timeout = 5",
            "+    timeout = 6",
            "     retries = 1",
        ],
    );
    fx.write(
        "use.py",
        "def f(c):\n    return c.timeout\n\ndef g() -> Cfg:\n    return Cfg()\n",
    );
    let v = impact_json(&fx, &diff);
    assert_eq!(target_changes(&v), ["Cfg@1:class:body"], "{v}");

    // Rust enum variants are not resolved as `Mode.Fast`, so the enum stays the target.
    let fx = TempFixture::new("impact_enum_fallback");
    let diff = write_diff(
        &fx,
        "src/mode.rs",
        &[
            " pub enum Mode {",
            "-    Fast,",
            "+    Fast(u8),",
            "     Slow,",
            " }",
        ],
    );
    fx.write(
        "src/use.rs",
        "pub fn f(m: Mode) -> bool {\n    matches!(m, Mode::Slow)\n}\n",
    );
    let v = impact_json(&fx, &diff);
    assert_eq!(target_changes(&v), ["Mode@1:enum:signature"], "{v}");
}

#[test]
fn java_field_accesses_skip_names_after_a_case_label() {
    let fx = TempFixture::new("java_case_label");
    fx.write("Kind.java", "public enum Kind { BASE, OTHER }\n");
    fx.write(
        "Holder.java",
        "public class Holder {\n    Object outputMessage;\n}\n",
    );
    fx.write(
        "W.java",
        "public class W {\n    void w(Kind k, Object outputMessage) {\n        switch (k) {\n            case BASE -> System.out.println(outputMessage);\n            default -> {}\n        }\n    }\n}\n",
    );
    let text = run_explore(fx.path(), "Holder.outputMessage");
    assert!(!text.contains("W.java"), "{text}");
    let text = run_explore(fx.path(), "Kind.BASE");
    assert!(text.contains("W.java"), "{text}");
}

/// A C# repository: `Repo.Run` calls a constructor, an overload, an inherited and an interface
/// method, a helper of its own, itself and the standard library. `Pricing` has a copy in
/// another directory, and `Repo` a property named like the type it constructs.
fn callee_fixture(prefix: &str) -> TempFixture {
    let fx = TempFixture::new(prefix);
    fx.write(
        "lib/Pricing.cs",
        "public class Pricing {\n    public decimal Compute(int q) { return q; }\n}\n",
    );
    fx.write(
        "src/BaseRepo.cs",
        "public class BaseRepo {\n    public void Save(int x) {}\n}\n",
    );
    fx.write(
        "src/IRepo.cs",
        "public interface IRepo {\n    int Load(int id);\n}\n",
    );
    fx.write(
        "src/Pricing.cs",
        "public class Pricing {\n    public Pricing() {}\n    public decimal Compute(int q) { return q; }\n    public decimal Compute(int q, int r) { return q + r; }\n}\n",
    );
    fx
}

const REPO_CS: &[&str] = &[
    " public class Repo : BaseRepo {",
    "     private IRepo store;",
    "     public void Run(Pricing p) {",
    "+        var a = new Pricing();",
    "+        p.Compute(1);",
    "+        Save(2);",
    "+        store.Load(3);",
    "+        System.Console.WriteLine(\"x\");",
    "+        Helper();",
    "+        Run(p);",
    "         Audit();",
    "     }",
    "     public Pricing Pricing { get; set; }",
    "     void Helper() {}",
    "     void Audit() {}",
    " }",
];

#[test]
fn impact_lists_repository_callees_of_changed_lines() {
    let fx = callee_fixture("impact_callees");
    let diff = write_diff(&fx, "src/Repo.cs", REPO_CS);
    let v = impact_json(&fx, &diff);
    let run = v["targets"]
        .as_array()
        .expect("targets")
        .iter()
        .find(|t| t["target"] == "Repo.Run")
        .expect("Repo.Run target");
    let callees: Vec<String> = run["callees"]
        .as_array()
        .expect("callees")
        .iter()
        .map(|c| {
            format!(
                "{} {}:{} {}{}",
                c["name"].as_str().unwrap_or("?"),
                c["path"].as_str().unwrap_or("?"),
                c["start_line"],
                c["outside_diff"],
                if c["candidate"] == true {
                    " candidate"
                } else {
                    ""
                }
            )
        })
        .collect();
    // The one-argument overload, the inherited and the interface method; no library call, no
    // recursion, nothing from the unchanged `Audit()` line.
    assert_eq!(
        callees,
        [
            "Pricing src/Pricing.cs:2 true",
            "Pricing.Compute src/Pricing.cs:3 true",
            "BaseRepo.Save src/BaseRepo.cs:2 true",
            "IRepo.Load src/IRepo.cs:2 true",
            "Repo.Helper src/Repo.cs:14 false",
        ],
        "{run}"
    );

    fx.write("change.diff", &diff);
    let out = Command::new(haluz_bin())
        .args(["impact", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("change.diff"))
        .output()
        .expect("run impact");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        text.contains(
            "### Calls from changed lines\n- src/Pricing.cs: Pricing():2 `public Pricing()`, Compute():3 `public decimal Compute(int q)`\n"
        ),
        "{text}"
    );
}

#[test]
fn impact_callees_in_java_ts_python_go_and_rust() {
    let fx = TempFixture::new("impact_callees_langs");
    let files: &[(&str, &str)] = &[
        (
            "java/src/app/Store.java",
            "package app;\npublic class Store {\n    public Store(int n) {}\n    public int put(String k) { return 1; }\n}\n",
        ),
        (
            "java/src/app/Nullable.java",
            "package app;\npublic @interface Nullable {\n}\n",
        ),
        (
            "java/src/app/Base.java",
            "package app;\npublic class Base {\n    protected void log(String m) {}\n}\n",
        ),
        (
            "java/src/app/Svc.java",
            "package app;\npublic class Svc extends Base {\n    public void run(@Nullable String n) {\n        Store s = new Store(1);\n        s.put(\"a\");\n        log(\"x\");\n        System.out.println(\"y\");\n    }\n}\n",
        ),
        (
            "ts/src/util.ts",
            "export function fmt(x: number): string {\n    return String(x);\n}\n",
        ),
        (
            "ts/src/a/twin.ts",
            "export function twin(x: number) {\n    return x;\n}\n",
        ),
        (
            "ts/src/b/twin.ts",
            "export function twin(x: number) {\n    return x;\n}\n",
        ),
        (
            "ts/src/main.ts",
            "import { fmt as f } from \"./util\";\nexport function main() {\n    f(1);\n    twin(2);\n    console.log(\"x\");\n}\n",
        ),
        (
            "py/app/models.py",
            "class Repo:\n    def __init__(self, n):\n        self.n = n\n\n    def save(self):\n        return 1\n",
        ),
        (
            "py/app/service.py",
            "import os\nfrom app.models import Repo\n\n\ndef run():\n    r = Repo(1)\n    r.save()\n    os.path.join(\"a\")\n",
        ),
        (
            "go/store.go",
            "package app\n\ntype Store struct{}\n\nfunc (s *Store) Put(k string) int { return 1 }\n\nfunc NewStore() *Store { return &Store{} }\n",
        ),
        (
            "go/svc.go",
            "package app\n\nimport \"fmt\"\n\nfunc Run() {\n\ts := NewStore()\n\ts.Put(\"a\")\n\tfmt.Println(\"x\")\n}\n",
        ),
        (
            "rs/src/store.rs",
            "pub struct Store;\n\nimpl Store {\n    pub fn new() -> Self {\n        Store\n    }\n\n    pub fn put(&self, k: &str) -> usize {\n        k.len()\n    }\n}\n",
        ),
        (
            "rs/src/lib.rs",
            "mod store;\nuse store::Store;\n\npub fn run() {\n    let s = Store::new();\n    s.put(\"a\");\n    let v: Vec<i32> = Vec::new();\n}\n",
        ),
    ];
    for (path, body) in files {
        fx.write(path, body);
    }
    let cases: &[(&str, &str, &[&str])] = &[
        (
            "java",
            // An annotation runs nothing.
            "src/app/Svc.java:3-7",
            &[
                "Store src/app/Store.java:3",
                "Store.put src/app/Store.java:4",
                "Base.log src/app/Base.java:3",
            ],
        ),
        (
            "ts",
            "src/main.ts:3-5",
            // `twin` is declared twice and imported from neither: candidates, not a fact.
            &[
                "fmt src/util.ts:1",
                "twin src/a/twin.ts:1 candidate",
                "twin src/b/twin.ts:1 candidate",
            ],
        ),
        (
            "py",
            "app/service.py:6-8",
            &["Repo app/models.py:2", "Repo.save app/models.py:5"],
        ),
        (
            "go",
            "svc.go:6-8",
            &["NewStore store.go:7", "Store.Put store.go:5"],
        ),
        (
            "rs",
            "src/lib.rs:5-7",
            &["Store.new src/store.rs:4", "Store.put src/store.rs:8"],
        ),
    ];
    for (dir, target, want) in cases {
        let out = Command::new(haluz_bin())
            .args(["impact", target, "--json", "--path"])
            .arg(fx.path().join(dir))
            .output()
            .expect("run impact");
        let v: Value = serde_json::from_slice(&out.stdout).expect("impact json");
        let got: Vec<String> = v["targets"][0]["callees"]
            .as_array()
            .map(|cs| {
                cs.iter()
                    .map(|c| {
                        format!(
                            "{} {}:{}{}",
                            c["name"].as_str().unwrap_or("?"),
                            c["path"].as_str().unwrap_or("?"),
                            c["start_line"],
                            if c["candidate"] == true {
                                " candidate"
                            } else {
                                ""
                            }
                        )
                    })
                    .collect()
            })
            .unwrap_or_default();
        assert_eq!(&got, want, "{dir}: {v}");
    }
}

#[test]
fn explore_locates_callees_in_text_and_json() {
    let fx = callee_fixture("explore_callees");
    let body: String = REPO_CS.iter().map(|l| format!("{}\n", &l[1..])).collect();
    fx.write("src/Repo.cs", &body);

    let text = run_explore(fx.path(), "Repo.Run");
    assert!(
        text.contains("- src/Pricing.cs: Pricing():2, Compute():3\n")
            && text.contains("- src/IRepo.cs: Load():2")
            && text.contains("- this file: Helper():14"),
        "{text}"
    );

    for (flags, signature) in [(&[][..], true), (&["--no-source"][..], false)] {
        let out = Command::new(haluz_bin())
            .args(["--query", "Repo.Run", "--json", "--path"])
            .arg(fx.path())
            .args(flags)
            .output()
            .expect("run query");
        let v: Value = serde_json::from_slice(&out.stdout).expect("query json");
        // The old string list stays as it was; locations come beside it.
        let callees = v["callees"].as_array().expect("callees");
        assert!(
            callees.iter().all(Value::is_string) && callees.contains(&json!("Pricing.Compute()")),
            "{v}"
        );
        let compute = v["callee_defs"]
            .as_array()
            .expect("callee_defs")
            .iter()
            .find(|d| d["name"] == "Pricing.Compute")
            .expect("located Compute");
        assert_eq!(compute["path"], "src/Pricing.cs", "{v}");
        assert_eq!(compute["start_line"], 3, "{v}");
        assert_eq!(compute.get("signature").is_some(), signature, "{v}");
    }
}

#[test]
fn impact_diff_traces_removed_c_style_methods_only() {
    let fx = TempFixture::new("impact_c_removed");
    // C#: a deleted method whose caller survives.
    fx.write(
        "cs/Shop.cs",
        "public class Shop {\n    public int Buy(Cart c) {\n        return c.Discount(2) + c.Total(1);\n    }\n}\n",
    );
    let cs = write_diff(
        &fx,
        "cs/Cart.cs",
        &[
            " public class Cart {",
            "-    public int Discount(int pct) {",
            "-        return pct;",
            "-    }",
            "     public int Total(int a) {",
            "         return a;",
            "     }",
            " }",
        ],
    );
    let v = impact_json(&fx, &cs);
    let gone = v["targets"]
        .as_array()
        .expect("targets")
        .iter()
        .find(|t| t["target"] == "Cart.Discount")
        .expect("removed Cart.Discount");
    assert_eq!(gone["change"], "removed", "{v}");
    assert_eq!(gone["total_direct"], 1, "{v}");

    // Java: a method moved to another file, a changed signature, and deleted statements that
    // look like headers (calls, `else if`, constructor-syntax locals, initialisers, casts).
    fx.write(
        "j/C.java",
        "public class C {\n    void use(B b, D d) {\n        b.moveMe(1);\n        d.sum(1, 2);\n        check(1); other(1); helper(1); compute(1, 2); cast(1);\n    }\n}\n",
    );
    let mut diff = write_diff(
        &fx,
        "j/A.java",
        &[
            " public class A {",
            "-    void moveMe(int x) {",
            "-        x++;",
            "-    }",
            "     void keep() {",
            "     }",
            " }",
        ],
    );
    diff += &write_diff(
        &fx,
        "j/B.java",
        &[
            " public class B {",
            "+    void moveMe(int x) {",
            "+        x++;",
            "+    }",
            " }",
        ],
    );
    diff += &write_diff(
        &fx,
        "j/D.java",
        &[
            " public class D {",
            "-    int sum(int a) {",
            "+    int sum(int a, int b) {",
            "-        if (check(a)) {",
            "+        if (a > b) {",
            "             return a;",
            "-        } else if (other(a)) {",
            "-            return helper(a);",
            "         }",
            "-        Foo f(a, 2);",
            "-        int total = compute(a, 3);",
            "-        new Widget(a, 4);",
            "-        return (int) cast(a);",
            "+        return b;",
            "     }",
            " }",
        ],
    );
    let v = impact_json(&fx, &diff);
    let changes = target_changes(&v);
    assert!(
        changes
            .iter()
            .any(|c| c.starts_with("D.sum@") && c.ends_with(":signature")),
        "{changes:?}"
    );
    assert!(
        !changes
            .iter()
            .any(|c| c.ends_with(":removed") || c.ends_with(":added")),
        "{changes:?}"
    );
    let notes = v["notes"].to_string();
    assert!(!notes.contains("removed `"), "{notes}");
}

#[test]
fn impact_on_a_module_constant_lists_its_readers_and_their_callers() {
    // (language, files, constant, direct caller, transitive caller)
    type Case<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a str, &'a str, &'a str);
    let cases: [Case; 4] = [
        (
            "ts",
            &[
                ("src/calc.ts", "export const RATE = 2;\n"),
                (
                    "src/price.ts",
                    "import { RATE as R } from './calc';\nexport function price(x: number) {\n  return x * R;\n}\n",
                ),
                (
                    "src/cart.ts",
                    "import { price } from './price';\nexport function total() {\n  return price(3);\n}\n",
                ),
            ],
            "RATE",
            "- src/price.ts:3 `price`",
            "- src/cart.ts:3 `total` via `price`",
        ),
        (
            "py",
            &[
                ("conf.py", "MAX = 3\n"),
                (
                    "price.py",
                    "import conf\n\ndef price(x):\n    return x * conf.MAX\n",
                ),
                (
                    "cart.py",
                    "from price import price\n\ndef total():\n    return price(3)\n",
                ),
            ],
            "MAX",
            "- price.py:4 `price`",
            "- cart.py:4 `total` via `price`",
        ),
        (
            "go",
            &[
                ("go.mod", "module example.com/m\n\ngo 1.21\n"),
                ("limits/limits.go", "package limits\n\nconst MaxN = 10\n"),
                (
                    "app/price.go",
                    "package app\n\nimport \"example.com/m/limits\"\n\nfunc Price(x int) int {\n\treturn x * limits.MaxN\n}\n",
                ),
                (
                    "app/cart.go",
                    "package app\n\nfunc Total() int {\n\treturn Price(3)\n}\n",
                ),
            ],
            "MaxN",
            "- app/price.go:6 `Price`",
            "- app/cart.go:4 `Total` via `Price`",
        ),
        (
            "rs",
            &[
                ("src/limits.rs", "pub const CAP: usize = 4;\n"),
                (
                    "src/main.rs",
                    "mod limits;\nuse limits::CAP;\n\nfn price(x: usize) -> usize {\n    x * CAP\n}\n\nfn main() {\n    price(3);\n}\n",
                ),
            ],
            "CAP",
            "- src/main.rs:5 `price`",
            "- src/main.rs:9 `main` via `price`",
        ),
    ];
    for (lang, files, name, direct, transitive) in cases {
        let fx = TempFixture::new(&format!("impact_const_{lang}"));
        for (rel, content) in files {
            fx.write(rel, content);
        }
        let res = haluz::impact::run_impact_query(&format!("impact {name}"), fx.path(), 50, None)
            .expect("impact query succeeds");
        let text = res.format_text();
        assert!(
            text.contains(&format!("`{name}` [variable]")),
            "{lang}:\n{text}"
        );
        assert_eq!(res.total_direct_callers, 1, "{lang}:\n{text}");
        assert!(text.contains(direct), "{lang}: missing {direct}\n{text}");
        assert!(
            text.contains(transitive),
            "{lang}: missing {transitive}\n{text}"
        );
    }
}

#[test]
fn impact_drops_callers_whose_argument_count_fits_only_an_untouched_overload() {
    let run = |fx: &TempFixture, diff: &str| {
        let out = Command::new(haluz_bin())
            .args(["impact", "--path"])
            .arg(fx.path())
            .arg("--diff")
            .arg(fx.path().join(diff))
            .output()
            .expect("run impact");
        assert!(out.status.success());
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    // (language, post-image of Repo, App, diff of Repo); App calls on lines 2-5.
    let java = (
        "java",
        "Repo.java",
        "class Repo {\n    void save(int a) {}\n    void save(int a, long b) {}\n    void put(int a) {}\n    void put(int a, long... rest) {}\n}\n",
        "App.java",
        "class App {\n    void one(Repo r) { r.save(1); }\n    void two(Repo r) { r.save(1, 2); }\n    void p1(Repo r) { r.put(1); }\n    void p3(Repo r) { r.put(1, 2, 3); }\n}\n",
        "--- a/Repo.java\n+++ b/Repo.java\n@@ -1,6 +1,6 @@\n class Repo {\n     void save(int a) {}\n-    void save(int a, int b) {}\n+    void save(int a, long b) {}\n     void put(int a) {}\n-    void put(int a, int... rest) {}\n+    void put(int a, long... rest) {}\n }\n",
    );
    let csharp = (
        "cs",
        "Repo.cs",
        "class Repo {\n    public void Save(int a) {}\n    public void Save(int a, long b) {}\n    public void Put(int a) {}\n    public void Put(int a, params long[] rest) {}\n}\n",
        "App.cs",
        "class App {\n    void One(Repo r) { r.Save(1); }\n    void Two(Repo r) { r.Save(1, 2); }\n    void P1(Repo r) { r.Put(1); }\n    void P3(Repo r) { r.Put(1, 2, 3); }\n}\n",
        "--- a/Repo.cs\n+++ b/Repo.cs\n@@ -1,6 +1,6 @@\n class Repo {\n     public void Save(int a) {}\n-    public void Save(int a, int b) {}\n+    public void Save(int a, long b) {}\n     public void Put(int a) {}\n-    public void Put(int a, params int[] rest) {}\n+    public void Put(int a, params long[] rest) {}\n }\n",
    );
    for (lang, repo, repo_src, app, app_src, diff) in [java, csharp] {
        let [one, two, p1, p3] = ["One", "Two", "P1", "P3"].map(|n| match lang {
            "java" => format!("`{}`", n.to_lowercase()),
            _ => format!("`{n}`"),
        });
        let fx = TempFixture::new(&format!("impact_overloads_{lang}"));
        fx.write(repo, repo_src);
        fx.write(app, app_src);
        fx.write("sig.diff", diff);
        let text = run(&fx, "sig.diff");
        // The 1-arg overload is untouched: its callers cannot reach the changed 2-arg one.
        assert!(
            !text.contains(&one) && text.contains(&two),
            "{lang}:\n{text}"
        );
        assert!(
            text.contains("1 call(s) left out whose argument count fits another overload"),
            "{lang}:\n{text}"
        );
        // A varargs overload takes any count from its fixed params up: both callers stay.
        assert!(text.contains(&p1) && text.contains(&p3), "{lang}:\n{text}");

        // The 2-arg overload is deleted: a 2-arg caller is broken, a 1-arg one is not.
        let kept = repo_src
            .lines()
            .filter(|l| !l.contains(", long b)"))
            .map(|l| format!("{l}\n"))
            .collect::<String>();
        fx.write(repo, &kept);
        let body: String = repo_src
            .lines()
            .map(|l| match l.contains(", long b)") {
                true => format!("-{}\n", l.replace("long", "int")),
                false => format!(" {l}\n"),
            })
            .collect();
        fx.write(
            "rm.diff",
            &format!("--- a/{repo}\n+++ b/{repo}\n@@ -1,6 +1,5 @@\n{body}"),
        );
        let text = run(&fx, "rm.diff");
        assert!(text.contains("[removed]"), "{lang}:\n{text}");
        let removed_target = &text[text.find("[removed]").unwrap_or(0)..];
        let section = removed_target.split("## Target").next().unwrap_or_default();
        assert!(!section.contains(&one), "{lang}:\n{text}");
        // C# resolution rejects a call no remaining overload accepts; it must still be listed.
        assert!(section.contains(&two), "{lang}:\n{text}");
    }
}

/// `haluz impact --diff -` over `diff` (raw bytes, as a cp1250 diff is not UTF-8).
fn impact_stdin(dir: &Path, diff: &[u8]) -> String {
    let mut child = Command::new(haluz_bin())
        .args(["impact", "--diff", "-", "--path"])
        .arg(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn haluz impact");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(diff)
        .expect("write diff");
    let out = child.wait_with_output().expect("wait haluz impact");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn cp1250(text: &str) -> Vec<u8> {
    text.chars()
        .map(|c| {
            u8::try_from(c)
                .ok()
                .filter(u8::is_ascii)
                .or_else(|| haluz::lang::encode_cp1250(c))
                .expect("char in cp1250")
        })
        .collect()
}

#[test]
fn czech_names_in_cp1250_sources_queries_exact_text_and_removal_diffs() {
    let fx = TempFixture::new("cz1250");
    let pas = "unit SkladW;\n\ninterface\n\ntype\n  TSkladW = class\n  public\n    procedure Uložit(číslo: Integer);\n    function Číslo: Integer;\n  end;\n\n  TKlientW = class\n    procedure Beh(s: TSkladW);\n  end;\n\nimplementation\n\nprocedure TSkladW.Uložit(číslo: Integer);\nbegin\nend;\n\nfunction TSkladW.Číslo: Integer;\nbegin\n  Result := 2;\nend;\n\nprocedure TKlientW.Beh(s: TSkladW);\nvar x: Integer;\nbegin\n  s.ULOŽIT(1);\n  x := s.Načíst();\nend;\n\nend.\n";
    let files = [
        (
            "cs/SkladW.cs",
            "namespace Demo {\n  public class SkladW {\n    public void Uložit(int číslo) { }\n    public int Načíst() { return 1; }\n  }\n  public class KlientW {\n    public void Běh(SkladW s) {\n      s.Uložit(1);\n      var x = s.Načíst();\n    }\n  }\n}\n",
        ),
        (
            "vb/SkladW.vb",
            "Public Class SkladVbW\n    Public Sub Uložit(ByVal číslo As Integer)\n    End Sub\nEnd Class\n\nPublic Class KlientVbW\n    Public Sub Běh(ByVal s As SkladVbW)\n        s.ULOŽIT(1)\n        Dim x = s.Načíst()\n    End Sub\nEnd Class\n",
        ),
        ("pas/SkladW.pas", pas),
        (
            "sql/skladw.sql",
            "CREATE PROCEDURE dbw.Uložit @číslo INT AS\nBEGIN\n  SELECT 1;\nEND\nGO\nCREATE PROCEDURE dbw.Běh AS\nBEGIN\n  EXEC dbw.ULOŽIT 1;\nEND\nGO\n",
        ),
    ];
    for (rel, text) in files {
        let full = fx.path().join(rel);
        fs::create_dir_all(full.parent().expect("parent")).expect("mkdir");
        fs::write(full, cp1250(text)).expect("write cp1250 fixture");
    }
    for (query, def, call) in [
        (
            "SkladW.Uložit",
            "cs/SkladW.cs:3 [SkladW]",
            "cs/SkladW.cs:8 in `KlientW.Běh`",
        ),
        (
            "SkladVbW.ULOŽIT",
            "vb/SkladW.vb:2-3 [SkladVbW]",
            "vb/SkladW.vb:8 in `KlientVbW.Běh`",
        ),
        (
            "TSkladW.ULOŽIT",
            "pas/SkladW.pas:18-20 [TSkladW]",
            "pas/SkladW.pas:30 in `TKlientW.Beh`",
        ),
        (
            "dbw.ULOŽIT",
            "sql/skladw.sql:1-4 [dbw]",
            "sql/skladw.sql:8 in `dbw.Běh`",
        ),
    ] {
        let out = run_explore(fx.path(), query);
        assert!(out.contains(def) && out.contains(call), "`{query}`:\n{out}");
    }
    let out = run_explore(fx.path(), "\"Načíst\"");
    assert!(
        out.contains("cs/SkladW.cs:9") && out.contains("vb/SkladW.vb:9"),
        "exact text in cp1250 files:\n{out}"
    );

    // The removed Pascal method, as a cp1250 diff of the cp1250 file.
    let removal = "diff --git a/pas/SkladW.pas b/pas/SkladW.pas\n--- a/pas/SkladW.pas\n+++ b/pas/SkladW.pas\n@@ -8,6 +8,5 @@ type\n     procedure Uložit(číslo: Integer);\n-    function Načíst: Integer;\n     function Číslo: Integer;\n   end;\n \n@@ -21,10 +20,5 @@ begin\n end;\n \n-function TSkladW.Načíst: Integer;\n-begin\n-  Result := 1;\n-end;\n-\n function TSkladW.Číslo: Integer;\n begin\n   Result := 2;\n";
    let out = impact_stdin(fx.path(), &cp1250(removal));
    assert!(
        out.contains("## Target: `TSkladW.Načíst` [removed]")
            && out.contains("- pas/SkladW.pas:31 `TKlientW.Beh`"),
        "cp1250 Pascal removal:\n{out}"
    );
    // The same for C#, as a UTF-8 diff of the cp1250 file it made.
    let cs_now = "namespace Demo {\n  public class SkladW {\n    public void Uložit(int číslo) { }\n  }\n  public class KlientW {\n    public void Běh(SkladW s) {\n      s.Uložit(1);\n      var x = s.Načíst();\n    }\n  }\n}\n";
    fs::write(fx.path().join("cs/SkladW.cs"), cp1250(cs_now)).expect("write cp1250 fixture");
    let removal = "diff --git a/cs/SkladW.cs b/cs/SkladW.cs\n--- a/cs/SkladW.cs\n+++ b/cs/SkladW.cs\n@@ -2,5 +2,4 @@\n   public class SkladW {\n     public void Uložit(int číslo) { }\n-    public int Načíst() { return 1; }\n   }\n   public class KlientW {\n";
    let out = impact_stdin(fx.path(), removal.as_bytes());
    assert!(
        out.contains("## Target: `SkladW.Načíst` [removed]")
            && out.contains("- cs/SkladW.cs:8 `KlientW.Běh`"),
        "UTF-8 C# removal:\n{out}"
    );
}

#[test]
fn vb_and_pascal_diffs_label_removed_case_only_and_signature_changes() {
    let fx = TempFixture::new("vbpas_diff");
    let calc = "Public Class Calc\n    Public Function Add(ByVal a As Integer, ByVal b As Integer) As Integer\n        Return a + b\n    End Function\n\n    Private Sub Helper(ByVal x As String, _\n                       ByVal y As String)\n    End Sub\nEnd Class\n";
    fx.write(
        "vb/User.vb",
        "Public Class User\n    Public Sub Run(ByVal c As Calc)\n        Dim x = c.Add(1, 2)\n    End Sub\nEnd Class\n",
    );
    let foo = "unit Foo;\n\ninterface\n\ntype\n  TFoo = class\n  public\n    procedure Bar(a: Integer);\n  end;\n\nimplementation\n\nprocedure TFoo.Bar(a: Integer);\nbegin\n  WriteLn(a);\nend;\n\nend.\n";
    fx.write(
        "pas/User.pas",
        "unit User;\n\ninterface\n\nuses Foo;\n\nprocedure Run(f: TFoo);\n\nimplementation\n\nprocedure Run(f: TFoo);\nbegin\n  f.Bar(1);\nend;\n\nend.\n",
    );
    let vb_diff = |old: &str, new: &str, at: usize| {
        format!(
            "diff --git a/vb/Calc.vb b/vb/Calc.vb\n--- a/vb/Calc.vb\n+++ b/vb/Calc.vb\n@@ -{at},1 +{at},1 @@\n-{old}\n+{new}\n"
        )
    };
    let cases = [
        // Only the case of the name changed: the same VB method.
        (
            "    Public Function Add(",
            "    Public Function ADD(",
            "## Target: `Calc.ADD` [method, body changed]",
        ),
        // A parameter on a ` _` continuation line belongs to the signature.
        (
            "                       ByVal y As String)",
            "                       ByVal y As Integer)",
            "## Target: `Calc.Helper` [method, signature changed]",
        ),
    ];
    for (old, new, want) in cases {
        fx.write("vb/Calc.vb", &calc.replace(old, new));
        let line = calc.lines().position(|l| l.starts_with(old)).expect("line") + 1;
        let full_old = calc.lines().nth(line - 1).expect("old line");
        let full_new = full_old.replace(old, new);
        let out = impact_stdin(fx.path(), vb_diff(full_old, &full_new, line).as_bytes());
        assert!(out.contains(want), "VB `{new}`:\n{out}");
    }
    fx.write("vb/Calc.vb", &calc.replace("    Public Function Add(ByVal a As Integer, ByVal b As Integer) As Integer\n        Return a + b\n    End Function\n\n", ""));
    let removal = "diff --git a/vb/Calc.vb b/vb/Calc.vb\n--- a/vb/Calc.vb\n+++ b/vb/Calc.vb\n@@ -1,8 +1,4 @@\n Public Class Calc\n-    Public Function Add(ByVal a As Integer, ByVal b As Integer) As Integer\n-        Return a + b\n-    End Function\n-\n     Private Sub Helper(ByVal x As String, _\n                        ByVal y As String)\n     End Sub\n";
    let out = impact_stdin(fx.path(), removal.as_bytes());
    assert!(
        out.contains("## Target: `Calc.Add` [removed]") && out.contains("- vb/User.vb:3 `Run`"),
        "VB removal:\n{out}"
    );

    let pas_diff = |old: &str, new: &str| {
        format!(
            "diff --git a/pas/Foo.pas b/pas/Foo.pas\n--- a/pas/Foo.pas\n+++ b/pas/Foo.pas\n@@ -13,1 +13,1 @@\n-{old}\n+{new}\n"
        )
    };
    let header = "procedure TFoo.Bar(a: Integer);";
    for (new, want) in [
        (
            "procedure TFoo.BAR(a: Integer);",
            "## Target: `TFoo.BAR` [method, body changed]",
        ),
        (
            "procedure TFoo.Bar(a: Int64);",
            "## Target: `TFoo.Bar` [method, signature changed]",
        ),
    ] {
        fx.write("pas/Foo.pas", &foo.replace(header, new));
        let out = impact_stdin(fx.path(), pas_diff(header, new).as_bytes());
        assert!(out.contains(want), "Pascal `{new}`:\n{out}");
        assert!(
            !out.contains("[removed]") && !out.contains("added"),
            "Pascal `{new}`:\n{out}"
        );
    }
    fx.write(
        "pas/Foo.pas",
        &foo.replace("    procedure Bar(a: Integer);\n", "").replace(
            "procedure TFoo.Bar(a: Integer);\nbegin\n  WriteLn(a);\nend;\n\n",
            "",
        ),
    );
    let removal = "diff --git a/pas/Foo.pas b/pas/Foo.pas\n--- a/pas/Foo.pas\n+++ b/pas/Foo.pas\n@@ -6,4 +6,3 @@ type\n   TFoo = class\n   public\n-    procedure Bar(a: Integer);\n   end;\n@@ -12,7 +11,2 @@\n implementation\n \n-procedure TFoo.Bar(a: Integer);\n-begin\n-  WriteLn(a);\n-end;\n-\n end.\n";
    let out = impact_stdin(fx.path(), removal.as_bytes());
    assert!(
        out.contains("## Target: `TFoo.Bar` [removed]") && out.contains("- pas/User.pas:13 `Run`"),
        "Pascal removal:\n{out}"
    );
}

/// The Java fixture of the changed-lines tests: a signature, a long body, an added method, two
/// changed overloads and a removed method, called from `Use.java`.
fn changed_lines_fixture(fx: &TempFixture) -> String {
    let mut lines: Vec<String> = [
        " public class Svc {",
        "-    public int sig(int a) {",
        "+    public int sig(int a, int b) {",
        "         return a;",
        "     }",
        "     public int bod(int a) {",
        "-        int x = 0;",
    ]
    .iter()
    .map(|l| l.to_string())
    .collect();
    lines.extend((0..12).map(|i| format!("+        x += {i};")));
    lines.extend(
        [
            "         return a;",
            "     }",
            "+    public int fresh(int a) {",
            "+        return a;",
            "+    }",
            "     public int over(int a) {",
            "-        return a;",
            "+        return a + 1;",
            "     }",
            "     public int over(String s) {",
            "-        return 1;",
            "+        return 2;",
            "     }",
            "-    public int gone(int a) {",
            "-        return 0;",
            "-    }",
            "     void stay() {}",
            " }",
        ]
        .map(String::from),
    );
    let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
    let diff = write_diff(fx, "src/Svc.java", &refs);
    fx.write(
        "src/Use.java",
        "public class Use {\n    int a(Svc s) { return s.sig(1, 2) + s.bod(1) + s.gone(1); }\n    int b(Svc s) { return s.over(1) + s.fresh(1); }\n    void c(Svc s) { s.stay(); }\n}\n",
    );
    diff
}

fn target<'a>(v: &'a Value, name: &str) -> &'a Value {
    v["targets"]
        .as_array()
        .and_then(|ts| ts.iter().find(|t| t["target"] == name))
        .unwrap_or_else(|| panic!("{name} missing in {v}"))
}

fn ops(t: &Value) -> Vec<String> {
    t["change_lines"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|l| {
            format!(
                "{}{} {}",
                l["op"].as_str().unwrap_or("?"),
                l["line"],
                l["text"].as_str().unwrap_or("?")
            )
        })
        .collect()
}

/// The text of the `## Target: `name`` section.
fn section<'a>(text: &'a str, name: &str) -> &'a str {
    let start = text
        .find(&format!("## Target: `{name}`"))
        .unwrap_or_else(|| panic!("{name} missing in {text}"));
    let rest = &text[start + 3..];
    &rest[..rest.find("\n## ").unwrap_or(rest.len())]
}

/// Each target shows the diff lines in it, `-` old and `+` new with its line, capped by risk.
#[test]
fn impact_diff_shows_each_targets_changed_lines() {
    let fx = TempFixture::new("impact_change_lines");
    let diff = changed_lines_fixture(&fx);
    let v = impact_json(&fx, &diff);
    assert_eq!(
        ops(target(&v, "Svc.sig")),
        [
            "-2 public int sig(int a) {",
            "+2 public int sig(int a, int b) {"
        ]
    );
    // A body change shows 8 lines and counts the rest.
    let bod = target(&v, "Svc.bod");
    assert_eq!(ops(bod).len(), 8, "{bod}");
    assert_eq!(ops(bod)[0], "-6 int x = 0;");
    assert_eq!(bod["change_lines_omitted"], 5, "{bod}");
    // Both changed overloads share one target, each line with its own.
    assert_eq!(
        ops(target(&v, "Svc.over")),
        [
            "-10 return a;",
            "+24 return a + 1;",
            "-13 return 1;",
            "+27 return 2;"
        ]
    );
    // The removed method's old declaration is what its callers are judged by.
    assert_eq!(
        ops(target(&v, "Svc.gone")),
        ["-15 public int gone(int a) {", "-16 return 0;", "-17 }"]
    );
    let fresh = target(&v, "Svc.fresh");
    assert!(fresh.get("change_lines").is_none(), "{fresh}");
    assert_eq!(fresh["change_lines_omitted"], 3, "{fresh}");

    let run = |extra: &[&str]| {
        let out = Command::new(haluz_bin())
            .args(["impact", "--path"])
            .arg(fx.path())
            .arg("--diff")
            .arg(fx.path().join("change.diff"))
            .args(extra)
            .output()
            .expect("run impact");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let text = run(&[]);
    assert!(
        section(&text, "Svc.sig").contains(
            "### Change\n- public int sig(int a) {\n+2 public int sig(int a, int b) {\n### Direct callers"
        ),
        "{text}"
    );
    let label = fx.path().join("change.diff").display().to_string();
    let root = fx.path().display();
    assert!(
        section(&text, "Svc.bod").contains(&format!(
            "+12 x += 6;\n... 5 more changed line(s); `haluz impact --diff {label} Svc.bod --path {root}` shows them\n"
        )),
        "{text}"
    );
    // The hint repeats the options that shaped the answer.
    let deeper = run(&["--depth", "3"]);
    assert!(
        deeper.contains(&format!(
            "`haluz impact --diff {label} Svc.bod --path {root} --depth 3`"
        )),
        "{deeper}"
    );
    // An added method's lines are its source, which its location leads to.
    assert!(
        !section(&text, "Svc.fresh").contains("### Change"),
        "{text}"
    );
    // `include_source=false` leaves them out, from the text and the JSON.
    assert!(!run(&["--no-source"]).contains("### Change"));
    let json = run(&["--no-source", "--json"]);
    assert!(!json.contains("\"change_lines"), "{json}");
}

/// A line belongs to the innermost target holding it; past the answer's total, a target only
/// counts its lines.
#[test]
fn impact_diff_changed_lines_follow_the_innermost_target_within_a_total() {
    let fx = TempFixture::new("impact_change_inner");
    let diff = write_diff(
        &fx,
        "src/lib.rs",
        &[
            " pub fn outer() -> i32 {",
            "-    let a = 1;",
            "+    let a = 2;",
            "     fn inner() -> i32 {",
            "-        3",
            "+        4",
            "     }",
            "     a + inner()",
            " }",
            " pub fn second() -> i32 {",
            "-    5",
            "+    6",
            " }",
        ],
    );
    fx.write(
        "src/user.rs",
        "pub fn user() -> i32 {\n    outer() + second()\n}\n",
    );
    let v = impact_json(&fx, &diff);
    assert_eq!(ops(target(&v, "outer")), ["-2 let a = 1;", "+2 let a = 2;"]);
    assert_eq!(ops(target(&v, "inner")), ["-4 3", "+4 4"]);
    assert_eq!(ops(target(&v, "second")), ["-9 5", "+9 6"]);

    // 12 bodies of 8 changed lines each: the first 10 fill the total of 80.
    let mut lines: Vec<String> = Vec::new();
    for f in 0..12 {
        lines.push(format!(" pub fn f{f}() -> i32 {{"));
        for i in 0..4 {
            lines.push(format!("-    let v{i} = {i};"));
            lines.push(format!("+    let v{i} = {};", i + 1));
        }
        lines.push("     0".into());
        lines.push(" }".into());
    }
    let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
    let diff = write_diff(&fx, "src/many.rs", &refs);
    let v = impact_json(&fx, &diff);
    let targets = v["targets"].as_array().expect("targets");
    let shown: usize = targets.iter().map(|t| ops(t).len()).sum();
    assert_eq!(shown, 80, "{v}");
    let cut = targets
        .iter()
        .filter(|t| ops(t).is_empty() && t["change_lines_omitted"] == 8)
        .count();
    assert_eq!(cut, 2, "{v}");
}

/// Names given with a diff single out its targets, shown with their whole change; a name the diff
/// does not touch is a plain target, and a file path names every target in it.
#[test]
fn impact_diff_with_names_shows_only_those_targets_whole() {
    let fx = TempFixture::new("impact_change_focus");
    let mut diff = changed_lines_fixture(&fx);
    diff += &write_diff(
        &fx,
        "util.py",
        &[" def helper():", "-    return 1", "+    return 2"],
    );
    fx.write("change.diff", &diff);
    let res = haluz::impact::run_impact_query(
        "impact diff:change.diff Svc.bod Svc.stay",
        fx.path(),
        50,
        None,
    )
    .expect("focused impact");
    let names: Vec<&str> = res.targets.iter().map(|t| t.target.as_str()).collect();
    assert_eq!(names, ["Svc.bod", "Svc.stay"], "{}", res.format_text());
    assert_eq!(
        res.targets[0].change_lines.len(),
        13,
        "{:?}",
        res.targets[0].change_lines
    );
    assert!(
        res.notes
            .iter()
            .any(|n| n == "`Svc.stay`: the diff does not change it; analyzed as a plain target"),
        "{:?}",
        res.notes
    );
    let text = res.format_text();
    assert!(text.contains("+17 x += 11;\n### Direct callers"), "{text}");

    let res = haluz::impact::run_impact_query(
        "impact diff:change.diff src/Svc.java",
        fx.path(),
        50,
        None,
    )
    .expect("file focus");
    let mut names: Vec<&str> = res.targets.iter().map(|t| t.target.as_str()).collect();
    names.sort_unstable();
    assert_eq!(
        names,
        ["Svc.bod", "Svc.fresh", "Svc.gone", "Svc.over", "Svc.sig"],
        "{}",
        res.format_text()
    );

    // The same from the command line, the diff on stdin.
    let mut child = Command::new(haluz_bin())
        .args(["impact", "--diff", "-", "--json", "--path"])
        .arg(fx.path())
        .arg("helper")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn impact");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(diff.as_bytes())
        .expect("write diff");
    let out = child.wait_with_output().expect("impact output");
    let v: Value = serde_json::from_slice(&out.stdout).expect("json");
    assert_eq!(target_changes(&v), ["helper@1:function:body"], "{v}");
}

/// A `file:a-b` given with a diff focuses the diff's targets on those lines, from the query and
/// the command line alike; lines the diff does not touch are a plain target, not a changed file.
#[test]
fn impact_diff_with_a_line_range_focuses_the_targets_there() {
    let fx = TempFixture::new("impact_range_focus");
    fx.write("change.diff", &changed_lines_fixture(&fx));
    let res = haluz::impact::run_impact_query(
        "impact diff:change.diff src/Svc.java:2-3",
        fx.path(),
        50,
        None,
    )
    .expect("range focus");
    let names: Vec<&str> = res.targets.iter().map(|t| t.target.as_str()).collect();
    assert_eq!(names, ["Svc.sig"], "{}", res.format_text());
    assert_eq!(res.changed_files, ["src/Svc.java"]);

    let out = Command::new(haluz_bin())
        .args(["impact", "--diff", "change.diff", "--json", "--path"])
        .arg(fx.path())
        .arg("src/Svc.java:2-3")
        .current_dir(fx.path())
        .output()
        .expect("run impact");
    let v: Value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&out.stderr)));
    assert_eq!(target_changes(&v), ["Svc.sig@2:method:signature"], "{v}");

    let res = haluz::impact::run_impact_query(
        "impact diff:change.diff src/Use.java:2-2",
        fx.path(),
        50,
        None,
    )
    .expect("unchanged range");
    assert_eq!(res.changed_files, ["src/Svc.java"], "{}", res.format_text());
    assert!(
        res.notes
            .iter()
            .any(|n| n
                == "`src/Use.java:2`: the diff does not change it; analyzed as a plain target"),
        "{:?}",
        res.notes
    );
    let names: Vec<&str> = res.targets.iter().map(|t| t.target.as_str()).collect();
    assert_eq!(names, ["Use.a"], "{}", res.format_text());
    assert!(res.targets[0].change.is_none() && res.targets[0].change_lines.is_empty());
}

/// VB names are case-insensitive, so `m.run` given with a diff is the changed `M.Run`; a name the
/// diff leaves alone gets no change lines.
#[test]
fn impact_diff_focus_ignores_case_in_case_insensitive_languages() {
    let fx = TempFixture::new("impact_vb_focus");
    let diff = write_diff(
        &fx,
        "M.vb",
        &[
            " Public Class M",
            "-    Public Sub Run(a As Integer)",
            "+    Public Sub Run(a As Integer, b As Integer)",
            "     End Sub",
            "     Public Sub Other()",
            "     End Sub",
            " End Class",
        ],
    );
    fx.write("change.diff", &diff);
    fx.write(
        "U.vb",
        "Public Class U\n    Sub X(m As M)\n        m.Run(1)\n        m.Other()\n    End Sub\nEnd Class\n",
    );
    let res = haluz::impact::run_impact_query(
        "impact diff:change.diff m.run m.other",
        fx.path(),
        50,
        None,
    )
    .expect("vb focus");
    let text = res.format_text();
    let run = res.targets.iter().find(|t| t.target == "M.Run");
    let run = run.unwrap_or_else(|| panic!("{text}"));
    assert_eq!(run.change, Some("signature"), "{text}");
    assert_eq!(run.change_lines.len(), 2, "{text}");
    for t in res.targets.iter().filter(|t| t.change.is_none()) {
        assert!(t.change_lines.is_empty(), "{text}");
    }
    assert!(!text.contains("past the cap"), "{text}");
}

/// Removed names nothing references take no slot under the cap, and removed names that are
/// referenced still leave room for the changed signatures.
#[test]
fn impact_diff_cap_keeps_changed_signatures_past_many_removed_names() {
    let fx = TempFixture::new("impact_removed_cap");
    let mut lines = vec![
        "-pub fn used(a: i32) -> i32 { a }".to_string(),
        "+pub fn used(a: i32, b: i32) -> i32 { a + b }".to_string(),
    ];
    lines.extend((1..=21).map(|i| format!("-pub fn dead{i}() -> i32 {{ {i} }}")));
    lines.extend((1..=21).map(|i| format!("-pub fn kept{i}() -> i32 {{ {i} }}")));
    let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
    fx.write("change.diff", &write_diff(&fx, "src/lib.rs", &refs));
    let calls: String = (1..=21).map(|i| format!(" + kept{i}()")).collect();
    fx.write(
        "src/c.rs",
        &format!("use crate::*;\npub fn caller() -> i32 {{ used(1){calls} }}\n"),
    );
    let res = haluz::impact::run_impact_query("impact diff:change.diff", fx.path(), 50, None)
        .expect("impact");
    let text = res.format_text();
    let used = res.targets.iter().find(|t| t.target == "used");
    assert_eq!(used.map(|t| t.change), Some(Some("signature")), "{text}");
    assert_eq!(res.targets.len(), 20, "{text}");
    assert!(
        res.omitted_targets.iter().all(|n| n.starts_with("kept")),
        "{text}"
    );
    assert_eq!(res.omitted_targets.len(), 2, "{text}");
    assert!(
        res.notes.iter().any(
            |n| n.starts_with("removed, nothing references it any more: `dead1`")
                && n.ends_with("+13 more")
        ),
        "{:?}",
        res.notes
    );
}

/// Thousands of removed definitions cost time in proportion to their number, not its square.
#[test]
fn impact_diff_with_many_removed_definitions_scales_linearly() {
    let run = |n: usize| {
        let fx = TempFixture::new("impact_removed_scale");
        let lines: Vec<String> = (0..n)
            .flat_map(|i| {
                [
                    format!("-    Public Sub Run{i}()"),
                    "-    End Sub".to_string(),
                ]
            })
            .chain((0..n).map(|i| format!("-int gone{i}(int a) {{ return a; }}")))
            .collect();
        let (vb, c) = lines.split_at(2 * n);
        let mut diff = write_diff(
            &fx,
            "M.vb",
            &vb.iter().map(String::as_str).collect::<Vec<_>>(),
        );
        diff += &write_diff(
            &fx,
            "a.c",
            &c.iter().map(String::as_str).collect::<Vec<_>>(),
        );
        fx.write("change.diff", &diff);
        fx.write(
            "U.vb",
            "Public Class U\n    Sub X(m As M)\n        m.RUN1()\n    End Sub\nEnd Class\n",
        );
        (0..2)
            .map(|_| {
                let t = std::time::Instant::now();
                let res =
                    haluz::impact::run_impact_query("impact diff:change.diff", fx.path(), 50, None)
                        .expect("impact");
                assert_eq!(res.total_targets, 1, "{}", res.format_text());
                t.elapsed()
            })
            .min()
            .unwrap_or_default()
    };
    let (small, large) = (run(1000), run(5000));
    // Linear is 5x, quadratic 25x; the margin absorbs the fixed cost and timer noise.
    assert!(large < small * 12, "1000: {small:?}, 5000: {large:?}");
}

/// `--no-source` drops the caller and test snippets from the JSON; the default keeps them.
#[test]
fn impact_json_without_source_has_no_snippets() {
    let fx = TempFixture::new("impact_json_no_source");
    fx.write("change.diff", &changed_lines_fixture(&fx));
    let json = |extra: &[&str]| {
        let out = Command::new(haluz_bin())
            .args(["impact", "--diff", "change.diff", "--json"])
            .args(extra)
            .arg("--path")
            .arg(fx.path())
            .current_dir(fx.path())
            .output()
            .expect("run impact");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let full = json(&[]);
    assert!(full.contains("\"snippet\""), "{full}");
    let bare = json(&["--no-source"]);
    assert!(bare.contains("\"direct_callers\""), "{bare}");
    assert!(!bare.contains("\"snippet\""), "{bare}");
}

/// Past the cap of 20, the omitted targets are listed as a query on the same diff that shows them.
#[test]
fn impact_diff_omitted_targets_are_reached_by_name_with_their_diff() {
    let fx = TempFixture::new("impact_change_omitted");
    let lines: Vec<String> = (0..25)
        .map(|i| format!("+pub fn new_{i}() -> i32 {{ {i} }}"))
        .collect();
    let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
    fx.write("change.diff", &write_diff(&fx, "src/lib.rs", &refs));
    let text = haluz::impact::run_impact_query("impact diff:change.diff", fx.path(), 50, None)
        .expect("impact")
        .format_text();
    let listed = text
        .split("## Omitted Targets (ask `impact diff:change.diff <name> ...`")
        .nth(1)
        .and_then(|s| s.lines().find_map(|l| l.strip_prefix("- src/lib.rs: ")))
        .unwrap_or_else(|| panic!("{text}"));
    let again = haluz::impact::run_impact_query(
        &format!("impact diff:change.diff {listed}"),
        fx.path(),
        50,
        None,
    )
    .expect("pasted query");
    assert_eq!(again.targets.len(), 5, "{}", again.format_text());
    for t in &again.targets {
        assert_eq!(t.change, Some("added"));
        assert_eq!(t.change_lines.len(), 1, "{}", again.format_text());
        assert!(listed.split(' ').any(|n| n == t.target));
    }
}

/// A CRLF diff in Windows-1250 shows its lines decoded, without the carriage return.
#[test]
fn impact_diff_changed_lines_of_a_crlf_cp1250_diff() {
    let fx = TempFixture::new("impact_change_cp1250");
    let src = "public class Tea {\r\n    public String name() {\r\n        return \"\u{10d}aj\";\r\n    }\r\n}\r\n";
    let cp1250 = |s: &str| -> Vec<u8> {
        s.chars()
            .map(|c| if c == '\u{10d}' { 0xE8 } else { c as u8 })
            .collect()
    };
    fs::create_dir_all(fx.path().join("src")).expect("dir");
    fs::write(fx.path().join("src/Tea.java"), cp1250(src)).expect("source");
    let diff = "--- a/src/Tea.java\r\n+++ b/src/Tea.java\r\n@@ -1,5 +1,5 @@\r\n public class Tea {\r\n     public String name() {\r\n-        return \"\u{10d}aj!\";\r\n+        return \"\u{10d}aj\";\r\n     }\r\n }\r\n";
    fs::write(fx.path().join("change.diff"), cp1250(diff)).expect("diff");
    let out = Command::new(haluz_bin())
        .args(["impact", "--json", "--path"])
        .arg(fx.path())
        .arg("--diff")
        .arg(fx.path().join("change.diff"))
        .output()
        .expect("run impact");
    let v: Value = serde_json::from_slice(&out.stdout).expect("json");
    assert_eq!(
        ops(target(&v, "Tea.name")),
        ["-3 return \"\u{10d}aj!\";", "+3 return \"\u{10d}aj\";"]
    );
}

/// Fluent chains and deep nesting: each query must finish quickly. A chain's inner receiver was
/// resolved once per rule that asked for it (2^n or 3^n for n links), and extractors recursed
/// once per tree level on a fixed stack (a stack overflow at a few thousand levels). On Unix the
/// queries run on a 1 MiB main stack, where a per-link recursion of 1000 links overflowed.
#[test]
fn long_chains_and_deep_nesting_resolve_without_blowup() {
    let fx = TempFixture::new("long_chains");
    let links = |n: usize, link: &str| link.repeat(n);
    fx.write(
        "ts/b.ts",
        "export class B { attr(k: string, v: number): B { return this; } get(c: any): B { return this; } run() {} }\n",
    );
    fx.write(
        "ts/u.ts",
        &format!(
            "import {{ B }} from './b';\nexport function go(b: B) {{ b{}.run(); }}\nexport function deep() {{ {}{}.run(); }}\nexport function long(b: B) {{ b{}.run(); }}\n",
            links(60, ".attr(\"k\", 1).get(B)"),
            "new B(".repeat(3000),
            ")".repeat(3000),
            links(2000, ".attr(\"k\", 1)"),
        ),
    );
    fx.write(
        "cs/R.cs",
        &format!(
            "namespace App {{ public interface IS {{}} public class S : IS {{ public void Run() {{}} }}\npublic static class R {{ public static void Add(IServiceCollection services) {{ services{}.BuildServiceProvider().GetService<S>().Run(); }} }} }}\n",
            links(60, ".AddScoped<IS, S>()"),
        ),
    );
    fx.write(
        "ts/f.ts",
        &format!(
            "import {{ B }} from './b';\nexport function filtered(xs: B[]) {{ xs{}[0].run(); }}\n",
            links(1000, ".filter(x => true)"),
        ),
    );
    fx.write(
        "java/U.java",
        &format!(
            "import java.util.List;\nclass B {{ B attr(String k) {{ return this; }} void run() {{}} }}\nclass U {{\n  void go(B b) {{ b{}.run(); }}\n  void all(List<B> xs) {{ xs.stream(){}.findFirst().get().run(); }}\n}}\n",
            links(1000, ".attr(\"k\")"),
            links(1000, ".filter(x -> true)"),
        ),
    );
    fx.write(
        "vb/M.vb",
        &format!(
            "Public Class B\n    Public Function Attr() As B\n        Return Me\n    End Function\n    Public Sub Run()\n    End Sub\nEnd Class\nPublic Class U\n    Public Sub Go(b As B)\n        b{}.Run()\n    End Sub\nEnd Class\n",
            links(1000, ".Attr()"),
        ),
    );
    let cases = [
        // Every link of the 2000-link chain is resolved, from its start.
        ("ts", "B.run", "exact: B (inferred via attr())"),
        ("cs", "S.Run", "exact: S"),
        ("java", "B.run", "exact: B (inferred via attr())"),
        ("vb", "B.Run", "exact: B (inferred via Attr())"),
    ];
    for (dir, query, tag) in cases {
        let mut cmd = if cfg!(unix) {
            let mut c = Command::new("sh");
            c.args(["-c", "ulimit -s 1024 && exec \"$0\" \"$@\""])
                .arg(haluz_bin());
            c
        } else {
            Command::new(haluz_bin())
        };
        let mut child = cmd
            .args(["--query", query, "--no-source", "--path"])
            .arg(fx.path().join(dir))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn query");
        let start = std::time::Instant::now();
        while child.try_wait().expect("poll query").is_none() {
            if start.elapsed() > std::time::Duration::from_secs(60) {
                let _ = child.kill();
                panic!("{dir} `{query}` did not finish in 60 s");
            }
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        let out = child.wait_with_output().expect("query output");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success(),
            "{dir}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(text.contains(tag), "{dir} `{query}` lacks [{tag}]:\n{text}");
        assert!(!text.contains("probable"), "{dir} `{query}`:\n{text}");
        if dir == "ts" {
            // The constructor nested 3000 deep, the 2000-link chain and the 1000 filters.
            assert!(
                text.contains("u.ts:3") && text.contains("u.ts:4") && text.contains("f.ts:2"),
                "{text}"
            );
        }
        if dir == "java" {
            assert!(
                text.contains("U.java:4") && text.contains("U.java:5"),
                "{text}"
            );
        }
    }
}

#[test]
fn impact_lists_angular_template_uses_of_component_members() {
    let fx = TempFixture::new("ng_template_impact");
    fx.write(
        "src/app/x-ray-page.component.ts",
        "import { Component } from '@angular/core';\n@Component({\n  selector: 'gf-x-ray-page',\n  templateUrl: './x-ray-page.component.html'\n})\nexport class GfXRayPageComponent {\n  onRulesUpdated(event: any, force: boolean) { }\n  reset(event?: any) { }\n}\n",
    );
    fx.write(
        "src/app/x-ray-page.component.html",
        "<gf-rules (rulesUpdated)=\"onRulesUpdated($event)\"></gf-rules>\n@if (isLoading) { <span (click)=\"reset()\">x</span> }\n",
    );
    let diff = "diff --git a/src/app/x-ray-page.component.ts b/src/app/x-ray-page.component.ts\n--- a/src/app/x-ray-page.component.ts\n+++ b/src/app/x-ray-page.component.ts\n@@ -6,4 +6,4 @@\n export class GfXRayPageComponent {\n-  isLoading = false;\n-  onRulesUpdated(event: any) { }\n-  reset() { }\n+  onRulesUpdated(event: any, force: boolean) { }\n+  reset(event?: any) { }\n }\n";
    let out = impact_stdin(fx.path(), diff.as_bytes());
    let section = |name: &str| {
        let at = out
            .find(&format!("## Target: `{name}`"))
            .unwrap_or(out.len());
        let rest = &out[at..];
        rest[1..]
            .find("\n## ")
            .map_or(rest, |e| &rest[..e + 1])
            .to_string()
    };
    // A template call of a changed signature is listed, whether it still fits or not.
    assert!(
        section("GfXRayPageComponent.onRulesUpdated")
            .contains("- src/app/x-ray-page.component.html:1 `GfXRayPageComponent`"),
        "{out}"
    );
    let reset = section("GfXRayPageComponent.reset");
    assert!(reset.contains("x-ray-page.component.html:2"), "{out}");
    // A removed property lists its template reads.
    assert!(
        section("GfXRayPageComponent.isLoading")
            .contains("- src/app/x-ray-page.component.html:2 `GfXRayPageComponent`"),
        "{out}"
    );
}

// More files call the name than the query parses: the receiver rules saw none of them, and the
// answer says so even though no parsed file calls it.
#[test]
fn rust_unparsed_callers_are_noted() {
    let fx = TempFixture::new("rust_unjudged");
    fx.write("Cargo.toml", "[package]\nname = \"app\"\n");
    fx.write(
        "src/repo.rs",
        "pub struct Repo;\nimpl Repo { pub fn save(&self) {} }\npub fn mk() -> Repo { Repo }\n",
    );
    let mut main = String::from("mod repo;\n");
    for i in 0..330 {
        main.push_str(&format!("mod m{i};\n"));
        fx.write(
            &format!("src/m{i}.rs"),
            "use crate::repo::mk;\npub fn f() { let x = mk(); x.save(); }\n",
        );
    }
    fx.write("src/main.rs", &format!("{main}fn main() {{}}\n"));
    let out = run_explore(fx.path(), "Repo.save");
    assert!(out.contains("receiver rules stopped at a limit"), "{out}");
}

// The same for a C++ method declared in a `.h`, which is read as C.
#[test]
fn cpp_unparsed_callers_of_a_header_method_are_noted() {
    let fx = TempFixture::new("cpp_unjudged");
    fx.write(
        "repo.h",
        "class Repo {\npublic:\n    void save(int n);\n};\n",
    );
    for i in 0..330 {
        fx.write(
            &format!("u{i}.cpp"),
            &format!("void f{i}(Thing* x) {{ x->save({i}); }}\n"),
        );
    }
    let out = run_explore(fx.path(), "Repo.save");
    assert!(out.contains("receiver rules stopped at a limit"), "{out}");
}

// Only a trait impl's `add` is called by `a + b`: another owner's query reads no `.rs` file for it.
#[test]
fn implied_rust_calls_are_searched_for_trait_impls_only() {
    let fx = TempFixture::new("implied_gate");
    fx.write(
        "Cart.java",
        "class Cart { void add(int n) {} void run(Cart c) { c.add(1); } }\n",
    );
    fx.write(
        "src/money.rs",
        "pub struct Money;\nimpl std::ops::Add for Money {\n    type Output = Money;\n    fn add(self, _o: Money) -> Money { self }\n}\npub struct Bag;\nimpl Bag { pub fn add(&self) {} }\n",
    );
    for i in 0..310 {
        fx.write(
            &format!("src/f{i}.rs"),
            &format!("pub fn f{i}(a: i32) -> i32 {{ a + 1 }}\n"),
        );
    }
    for q in ["Cart.add", "Bag.add"] {
        let out = run_explore(fx.path(), q);
        assert!(!out.contains("additional matching file(s)"), "{out}");
    }
    let out = run_explore(fx.path(), "Money.add");
    assert!(out.contains("additional matching file(s)"), "{out}");
}

/// Many calls of the name in a file loaded only for a declaration ask for no more files: they loaded
/// the files of the next types, and so on through the repository (`Loader.new` on Zed: 5 s).
#[test]
fn calls_in_files_loaded_for_a_declaration_load_no_more() {
    let fx = TempFixture::new("rust_judged_files");
    fx.write(
        "src/loader.rs",
        "use crate::t0::T0;\npub struct Loader;\nimpl Loader { pub fn new() -> Loader { T0::new(); Loader } }\npub fn f() { Loader::new(); }\n",
    );
    // More files naming `new` than are all parsed for it.
    for i in 0..310 {
        let n = i + 1;
        fx.write(
            &format!("src/t{i}.rs"),
            &format!(
                "use crate::t{n}::T{n};\npub struct T{i};\nimpl T{i} {{ pub fn new() {{ {} }} }}\n",
                format!("T{n}::new(); ").repeat(if i == 0 { 1001 } else { 1 })
            ),
        );
    }
    let out = run_explore(fx.path(), "Loader.new");
    assert!(out.contains("1 def(s), 1 call(s)"), "{out}");
    assert!(out.contains("src/loader.rs:4 in `f`"), "{out}");
    // `T0::new` here and the calls in `t0.rs`, loaded for `T0`; `t1.rs` and on stay unread.
    assert!(out.contains("filtered 1002 other"), "{out}");
}

/// Such a call is still judged, with the declarations loaded by then.
#[test]
fn calls_in_files_loaded_for_a_declaration_are_judged() {
    let fx = TempFixture::new("rust_judged_last");
    fx.write(
        "src/pool.rs",
        "pub struct Loader;\nimpl Loader { pub fn open(&self) {} }\npub struct Pool;\nimpl Pool { pub fn get(&self) -> Loader { Loader } }\n",
    );
    fx.write(
        "src/session.rs",
        &format!(
            "use crate::pool::Pool;\npub struct Session {{ pool: Pool }}\nimpl Session {{ pub fn open(&self) {{ self.pool.get().open(); }} }}\nfn g(p: &std::path::Path) {{ {} }}\n",
            "p.open(); ".repeat(1001)
        ),
    );
    fx.write(
        "src/app.rs",
        "use crate::pool::Loader;\nuse crate::session::Session;\nfn f(l: Loader, s: Session) { l.open(); s.open(); }\n",
    );
    for i in 0..310 {
        fx.write(
            &format!("src/f{i}.rs"),
            &format!("pub fn f{i}(p: &std::path::Path) {{ p.open(); }}\n"),
        );
    }
    let out = run_explore(fx.path(), "Loader.open");
    assert!(out.contains("src/app.rs:3 in `f`"), "{out}");
    assert!(out.contains("src/session.rs:3 in `Session.open`"), "{out}");
}

/// Judging them last still loads who else declares the name: until such a type is known, every call
/// on an untyped receiver is listed.
#[test]
fn calls_judged_last_on_untyped_receivers_are_not_listed() {
    let fx = TempFixture::new("rust_judged_untyped");
    fx.write(
        "src/loader.rs",
        "pub struct Loader;\nimpl Loader { pub fn open(&self) {} }\n",
    );
    fx.write(
        "src/door.rs",
        "pub struct Door;\nimpl Door { pub fn open(&self) {} }\n",
    );
    fx.write(
        "src/session.rs",
        &format!(
            "pub struct Session;\nfn g() {{ let p = ext::make(); {} }}\n",
            "p.open(); ".repeat(1001)
        ),
    );
    fx.write(
        "src/app.rs",
        "use crate::loader::Loader;\nuse crate::session::Session;\nfn f(l: Loader, s: Session) { l.open(); s.open(); }\n",
    );
    for i in 0..310 {
        fx.write(
            &format!("src/f{i}.rs"),
            &format!("pub fn f{i}(p: &std::path::Path) {{ p.open(); }}\n"),
        );
    }
    let out = run_explore(fx.path(), "Loader.open");
    assert!(out.contains("1 def(s), 1 call(s)"), "{out}");
    assert!(out.contains("1001 on a receiver of unknown type"), "{out}");
}

/// Module-level code has no symbol to keep its locals: a name a function or a block around the use
/// declares is not the function of that name.
#[test]
fn a_local_of_module_level_code_is_no_use_of_a_function() {
    let fx = TempFixture::new("js_module_locals");
    fx.write("a.js", "export function save() {}\n");
    fx.write(
        "b.js",
        "import { save } from './a';\nlist.each(function (save) {\n  other([save]);\n});\nif (x) {\n  const save = 1;\n  other([save]);\n}\nother([save]);\n",
    );
    let out = run_explore(fx.path(), "save");
    assert!(out.contains("- b.js:9"), "{out}");
    assert!(
        !out.contains("- b.js:3") && !out.contains("- b.js:7"),
        "{out}"
    );
}

/// A subtype of a listed subtype is one of a language that can name it.
#[test]
fn an_indirect_subtype_is_not_another_languages_class() {
    let fx = TempFixture::new("indirect_lang");
    fx.write("Repo.java", "public interface Repo {}\n");
    fx.write("Leaf.java", "public interface Leaf extends Repo {}\n");
    fx.write("Impl.kt", "class Impl : Leaf\n");
    fx.write(
        "leaf.ts",
        "class Leaf {}\nexport class Widget extends Leaf {}\n",
    );
    let out = run_explore(fx.path(), "Repo");
    assert!(
        out.contains("- Impl.kt:1") && !out.contains("leaf.ts:2"),
        "{out}"
    );
}

/// Every call of a chain carries the links before it: reading them again per call made a chain
/// of n links cost n^2 expressions in the receiver rules (minutes at n = 4000).
#[test]
fn a_long_method_chain_is_read_once() {
    let n = 4000;
    for (file, query, text) in [
        (
            "a.dart",
            "Repo.save",
            "class Repo { Repo save() => this; }\nRepo f(Repo r) => r@;\n",
        ),
        (
            "a.go",
            "Repo.Save",
            "package a\ntype Repo struct{}\nfunc (r *Repo) Save() *Repo { return r }\nfunc F(r *Repo) *Repo { return r@ }\n",
        ),
        (
            "a.rs",
            "Repo.save",
            "pub struct Repo;\nimpl Repo { pub fn save(self) -> Repo { self } }\npub fn f(r: Repo) -> Repo { r@ }\n",
        ),
        (
            "A.cs",
            "Repo.Save",
            "class Repo { public Repo Save() { return this; } }\nclass U { Repo F(Repo r) { return r@; } }\n",
        ),
    ] {
        let fx = TempFixture::new("long_chain");
        let link = format!(".{}()", &query["Repo.".len()..]);
        fx.write(file, &text.replace('@', &link.repeat(n)));
        // A debug build's frames are large, and the walk recurses once per link.
        let start = std::time::Instant::now();
        let out = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(scope, || run_explore(fx.path(), query))
                .expect("spawn")
                .join()
                .expect("query")
        });
        let took = start.elapsed();
        let head = out.lines().next().unwrap_or_default();
        assert!(head.contains("4000 call(s)"), "{file}: {head}");
        // A guard against reading the chain once per link (minutes here), not a speed test:
        // a debug build on a loaded CI runner took 11 s for the C# chain, 4 s on a desk.
        assert!(took.as_secs() < 60, "{file}: {took:?}");
    }
}

/// Every callback looks up its call and its parameter: scanning all the file's calls and
/// bindings for each made N callbacks cost N^2. Judged by growth, as a CI runner may be four
/// times slower than a desk: four times the callbacks cost about 4x, 16x when quadratic.
#[test]
fn many_callbacks_in_one_file_are_not_quadratic() {
    let head = "export class Repo { save(): Repo { return this } }\ndeclare function on(f: (r: Repo) => void): void\n";
    let best = |n: usize| {
        let fx = TempFixture::new("many_callbacks");
        let calls = "on(r => { r.save() })\n".repeat(n);
        fx.write("a.ts", &format!("{head}{calls}"));
        let run = || {
            let start = std::time::Instant::now();
            let out = run_explore(fx.path(), "Repo.save");
            let took = start.elapsed();
            assert!(out.contains(&format!("{n} call(s)")), "{n}");
            took
        };
        run().min(run())
    };
    let (few, many) = (best(5_000), best(20_000));
    assert!(many < few * 8, "{few:?} {many:?}");
}

/// A run of words that names an existing file is that file, beside names in either order and as
/// an `impact` target; words that name none stay words.
#[test]
fn a_path_with_spaces_is_one_word_of_a_query() {
    let fx = TempFixture::new("spaced_path");
    fx.write(
        "db/Stored Procedures/Find All/close.rs",
        "pub fn close_it() {}\n\npub fn caller() {\n    close_it();\n}\n",
    );
    fx.write("All/close.rs", "pub fn close_it() {}\n");
    fx.write(
        "other.rs",
        "pub fn close_it() {}\nfn o() {\n    close_it();\n}\n",
    );
    fx.write(
        "mig.rs",
        "pub struct Mig;\nimpl Mig {\n    pub fn Stored() {}\n    pub fn Find() {}\n}\nfn go() {\n    Mig::Stored();\n}\n",
    );
    let file = "db/Stored Procedures/Find All/close.rs";
    let run = |args: &[&str]| {
        let out = Command::new(haluz_bin())
            .args(args)
            .arg("--path")
            .arg(fx.path())
            .output()
            .expect("run haluz");
        assert!(out.status.success(), "{args:?}");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    for query in [
        format!("{file} close_it"),
        format!("close_it {file}"),
        format!("{file} close_it caller"),
    ] {
        let text = run(&["-q", &query]);
        assert!(text.contains(&format!("{file}:1")), "{query}: {text}");
        assert!(text.contains(&format!("{file}:4")), "{query}: {text}");
        for other in ["mig.rs", "other.rs:3", "filler", "not found"] {
            assert!(!text.contains(other), "{query}: {text}");
        }
    }
    let text = run(&["-q", &format!("{file}:3-5")]);
    assert!(
        text.contains("caller") && !text.contains("mig.rs"),
        "{text}"
    );
    for query in [
        format!("{file}:1-1"),
        file.to_string(),
        format!("{file} close_it"),
        format!("depth=1 {file}:1"),
    ] {
        let text = run(&["impact", &query]);
        assert!(
            text.contains(file) && text.contains("caller"),
            "{query}: {text}"
        );
        for other in ["mig.rs", "other.rs", "All/close.rs:1 ", "not found"] {
            assert!(!text.contains(other), "{query}: {text}");
        }
    }
    // Several targets, one with spaces.
    let text = run(&["impact", &format!("other.rs:1 {file}:1 Mig.Stored")]);
    assert!(text.contains("Targets: 3"), "{text}");
    // No such file: the words stay words.
    let text = run(&["-q", "Stored Mig"]);
    assert!(text.contains("mig.rs:3"), "{text}");

    // From a subdirectory, the path as the repository root has it.
    fx.write(".git/HEAD", "ref: refs/heads/main\n");
    fx.write("sub/s.rs", "pub fn Stored() {}\n");
    for query in [file.to_string(), format!("{file}:3-5")] {
        let out = Command::new(haluz_bin())
            .args(["-q", &query, "--path"])
            .arg(fx.path().join("sub"))
            .output()
            .expect("run haluz");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(
            text.contains("caller") && !text.contains("s.rs:"),
            "{query}: {text}"
        );
    }

    // A pasted text is searched for paths in time that grows with its length.
    let words: Vec<String> = (0..3000).map(|i| format!("word{i}")).collect();
    let started = std::time::Instant::now();
    run(&["-q", &words.join(" ")]);
    assert!(started.elapsed().as_secs() < 20);
}

/// A link to a file `--exclude` hides opens it to no request that names the link, by whatever
/// way: a change that only adds a link must not show a reviewer's hidden file. The file named by
/// its own path is still read.
#[cfg(unix)]
#[test]
fn a_link_named_by_a_request_does_not_open_an_excluded_file() {
    use std::os::unix::fs::symlink;
    let fx = TempFixture::new("exclude_named_link");
    fx.write(".git/HEAD", "");
    fx.write("priv/a.ts", "export class HRepo { hsave() {} } // MARKER\n");
    fx.write("src/ok.ts", "export function okFn() {}\n");
    symlink("../priv/a.ts", fx.path().join("src/flink.ts")).expect("link");
    symlink("../priv", fx.path().join("src/plink")).expect("link");
    symlink(".", fx.path().join("self")).expect("link");
    symlink("ok.ts", fx.path().join("src/oklink.ts")).expect("link");
    fx.write(
        "link.diff",
        "diff --git a/src/flink.ts b/src/flink.ts\nnew file mode 120000\n--- /dev/null\n+++ b/src/flink.ts\n@@ -0,0 +1 @@\n+../priv/a.ts\n\\ No newline at end of file\n",
    );
    let diff = fx.path().join("link.diff").display().to_string();
    let run = |args: &[&str], path: &str| -> String {
        let out = Command::new(haluz_bin())
            .args(args)
            .args(["--exclude", "/priv/", "--path"])
            .arg(fx.path().join(path))
            .output()
            .expect("run haluz");
        let err = String::from_utf8_lossy(&out.stderr);
        String::from_utf8_lossy(&out.stdout).into_owned() + &err
    };
    for (args, path) in [
        (&["-q", "src/flink.ts"][..], ""),
        (&["-q", "src/flink.ts", "--json"], ""),
        (&["-q", "src/flink.ts:1-2"], ""),
        (&["-q", "src/flink.ts HRepo"], ""),
        (&["-q", "src/plink/a.ts:1-1"], ""),
        (&["-q", "self/priv/a.ts:1-1"], ""),
        (&["-q", "HRepo"], "src/flink.ts"),
        (&["-q", "HRepo"], "src/plink/a.ts"),
        (&["impact", "--diff", &diff], ""),
        (&["impact", "src/flink.ts:1-1"], ""),
        (&["impact", "src/plink/a.ts"], ""),
        (&["impact", "src/flink.ts HRepo"], ""),
        (&["impact", "HRepo"], "src/flink.ts"),
    ] {
        let text = run(args, path).replace("self/priv/a.ts", "");
        assert!(
            !text.contains("MARKER") && !text.contains("hsave") && !text.contains("priv/a.ts"),
            "{args:?} {path}: {text}"
        );
        assert!(
            text.contains("links to a file `--exclude` hides"),
            "{args:?} {path}: {text}"
        );
    }
    // The file by its own name, and a link to a visible one.
    for (args, path, shown) in [
        (&["-q", "priv/a.ts:1-1"][..], "", "MARKER"),
        (&["-q", "src/../priv/a.ts:1-1"], "", "MARKER"),
        (&["-q", "HRepo"], "priv/a.ts", "hsave"),
        (&["impact", "priv/a.ts"], "", "HRepo.hsave"),
        (&["impact", "HRepo"], "priv/a.ts", "`HRepo` [class]"),
        (&["-q", "src/oklink.ts:1-1"], "", "okFn"),
        (&["impact", "src/oklink.ts"], "", "okFn"),
    ] {
        let text = run(args, path);
        assert!(text.contains(shown), "{args:?} {path}: {text}");
    }
    // A locked root resolves `path` before the search does.
    for (path, open) in [
        ("src/flink.ts", false),
        ("src/plink/a.ts", false),
        ("priv/a.ts", true),
    ] {
        for query in ["HRepo", "impact HRepo"] {
            let mut child = Command::new(haluz_bin())
                .args(["json", "--exclude", "/priv/"])
                .arg(fx.path())
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
                .expect("spawn haluz json");
            let mut stdin = child.stdin.take().expect("stdin");
            let path = fx.path().join(path).display().to_string();
            writeln!(
                stdin,
                "{}",
                json!({ "id": 1, "query": query, "path": path })
            )
            .expect("write");
            drop(stdin);
            let out = child.wait_with_output().expect("wait");
            let text = String::from_utf8_lossy(&out.stdout);
            let refused = text.contains("links to a file `--exclude` hides");
            let shown = text.contains("a.ts\"");
            assert!(refused != open && shown == open, "{query} {path}: {text}");
        }
    }
    // Outside a repository the globs apply from the link's directory, not its target's.
    std::fs::remove_dir_all(fx.path().join(".git")).expect("remove");
    symlink("priv/a.ts", fx.path().join("top.ts")).expect("link");
    for args in [&["-q", "HRepo"][..], &["impact", "HRepo"]] {
        let text = run(args, "top.ts");
        assert!(
            text.contains("links to a file") && !text.contains("hsave"),
            "{args:?}: {text}"
        );
    }
}

/// A `path` inside an excluded directory shows nothing of it however the glob is written, with a
/// locked root too, and the answer says why; only a file the request names is read.
#[test]
fn a_path_inside_an_excluded_directory_gives_nothing() {
    let fx = TempFixture::new("exclude_inside");
    fx.write(".git/HEAD", "");
    fx.write(
        "ts/priv/one.ts",
        "export class HOne { hsave() {} } // MARKER\n",
    );
    fx.write("ts/priv/deep/d.ts", "export class HDeep { hsave() {} }\n");
    fx.write("ts/main.ts", "export function vis() {}\n");
    let globs = ["priv/", "priv", "/ts/priv/", "ts/priv", "**/priv/**", "ts/"];
    for glob in globs {
        for path in ["ts/priv", "ts/priv/deep"] {
            let dir = fx.path().join(path).display().to_string();
            for query in ["HOne", "HDeep", "hsave", "impact HOne", "impact HDeep"] {
                let out = Command::new(haluz_bin())
                    .args(["-q", query, "--exclude", glob, "--path", &dir])
                    .output()
                    .expect("run haluz");
                let cli = String::from_utf8_lossy(&out.stdout).into_owned()
                    + &String::from_utf8_lossy(&out.stderr);
                let mut child = Command::new(haluz_bin())
                    .args(["json", "--exclude", glob])
                    .arg(fx.path())
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::null())
                    .spawn()
                    .expect("spawn haluz json");
                let mut stdin = child.stdin.take().expect("stdin");
                writeln!(stdin, "{}", json!({ "id": 1, "query": query, "path": dir }))
                    .expect("write");
                drop(stdin);
                let out = child.wait_with_output().expect("wait");
                let locked = String::from_utf8_lossy(&out.stdout).into_owned();
                for text in [cli, locked] {
                    assert!(
                        !text.contains("MARKER")
                            && !text.contains("one.ts")
                            && !text.contains("d.ts"),
                        "{glob} {path} {query}: {text}"
                    );
                    let why = match glob {
                        "**/priv/**" => "`--exclude` hid ",
                        _ => ", where `path` points",
                    };
                    assert!(text.contains(why), "{glob} {path} {query}: {text}");
                }
            }
        }
    }
    let out = Command::new(haluz_bin())
        .args(["-q", "one.ts:1-1", "--exclude", "priv/", "--path"])
        .arg(fx.path().join("ts/priv"))
        .output()
        .expect("run haluz");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("MARKER"), "{text}");
}

/// "No other type defines the name" is not claimed when `--exclude` hid files: one of them may.
#[test]
fn an_excluded_file_leaves_a_receiver_of_unknown_type_unlisted() {
    let fx = TempFixture::new("exclude_sole");
    fx.write("Mine.java", "class Mine { void save(int n) {} }\n");
    fx.write(
        "gen/Client.java",
        "class Client { void save(int n) {} static Client make() { return null; } }\n",
    );
    fx.write(
        "Use.java",
        "class Use {\n    void a() {\n        var c = Client.make();\n        c.save(1);\n    }\n}\n",
    );
    let run = |exclude: &str| {
        let out = Command::new(haluz_bin())
            .args(["-q", "Mine.save", "--exclude", exclude, "--path"])
            .arg(fx.path())
            .output()
            .expect("run haluz");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let sole = "no other type defines the name";
    let text = run("gen/");
    assert!(!text.contains(sole), "{text}");
    // Nothing hidden and no such type anywhere: the row stands.
    std::fs::remove_dir_all(fx.path().join("gen")).expect("remove");
    let text = run("gen/");
    assert!(text.contains(sole), "{text}");
}

/// `path` on a package: a bare file name is the package's file, and an answer that left the
/// package says so.
#[test]
fn a_subdirectory_keeps_its_scope() {
    let fx = TempFixture::new("sub_scope");
    fx.write(".git/HEAD", "ref: refs/heads/main\n");
    fx.write("index.ts", "export function mount() { return 2; }\n");
    fx.write("ui/src/index.ts", "export function mount() { return 1; }\n");
    fx.write(
        "ui/src/app.ts",
        "import { mount } from './index';\nexport function start() { return mount(); }\n",
    );
    fx.write(
        "core/repo.py",
        "class Repo:\n    def persist(self, x): pass\n\ndef one(r):\n    r.persist(1)\n",
    );
    fx.write(
        "other/o.py",
        "class Other:\n    def persist(self, x): pass\n",
    );
    let ui = fx.path().join("ui");
    let out = run_explore(&ui, "index.ts mount");
    assert!(
        out.contains("1 def(s), 1 call(s)")
            && out.contains("- ui/src/app.ts:2")
            && out.contains("> Scope: searched subdirectory `ui`"),
        "{out}"
    );
    let out = run_explore(&ui, "index.ts");
    assert!(out.contains("# ui/src/index.ts"), "{out}");
    // Named from the root, or in no file of the package: the whole repository, and said.
    for (dir, query) in [("ui", "ui/src/index.ts mount"), ("core", "index.ts mount")] {
        let out = run_explore(&fx.path().join(dir), query);
        assert!(
            out.contains("- index.ts:1") && out.contains("named from the repository root"),
            "{query}: {out}"
        );
    }
    // `Other.persist` lies outside the subdirectory: the call is no row of `Repo.persist`.
    for dir in [fx.path().join("core"), fx.path().to_path_buf()] {
        let out = run_explore(&dir, "Repo.persist");
        assert!(
            out.contains("0 call(s)") && out.contains("1 on a receiver of unknown type"),
            "{out}"
        );
    }
}

/// A directory named in the query is where the rest is looked for, no list of names.
#[test]
fn a_directory_in_the_query_is_its_scope() {
    for repo in [true, false] {
        let fx = TempFixture::new("dir_in_query");
        if repo {
            fx.write(".git/HEAD", "ref: refs/heads/main\n");
        }
        fx.write(
            "src/resolve/a.rs",
            "pub fn find(src: u8) { let resolve = src; }\nfn go() { find(1); }\n",
        );
        fx.write("src/lang/b.rs", "pub fn find() {}\npub fn only_b() {}\n");
        fx.write("lib/c.rs", "pub fn find() {}\npub fn far() {}\n");
        for query in [
            "src/resolve/ find",
            "find src/resolve",
            "src/resolve/, find",
        ] {
            let out = run_explore(fx.path(), query);
            assert!(
                out.contains("# find — 1 def(s), 1 call(s)")
                    && out.contains("- src/resolve/a.rs:1 ")
                    && out.contains("- src/resolve/a.rs:2 in `go`")
                    && out.contains("src/resolve`"),
                "{repo} {query}: {out}"
            );
        }
        // Two directories: what is around both.
        let out = run_explore(fx.path(), "src/resolve/ src/lang/ find");
        assert!(
            out.contains("# find — 2 def(s)") && !out.contains("lib/c.rs"),
            "{repo}: {out}"
        );
        let out = run_explore(fx.path(), "src/resolve/ \"let resolve\"");
        assert!(out.contains("- src/resolve/a.rs:1"), "{repo}: {out}");
        // Not there: the whole repository, and said.
        let out = run_explore(fx.path(), "src/resolve/ far");
        assert!(
            out.contains("- lib/c.rs:2") && out.contains("no matches in"),
            "{repo}: {out}"
        );
        // In quotes it is text.
        for query in ["\"in src/resolve here\"", "\"a\" \"in src/resolve here\""] {
            let out = run_explore(fx.path(), query);
            assert!(!out.contains("searched"), "{repo} {query}: {out}");
        }
    }
}

/// The directory lies in no repository, or in another one than `path`: its own files' lines
/// and outlines, files named from `path`, and what `--exclude` hides.
#[test]
fn a_directory_in_the_query_outside_the_repository_of_path() {
    for repo in [true, false] {
        let fx = TempFixture::new("dir_nested");
        if repo {
            fx.write("api/.git/HEAD", "ref: refs/heads/main\n");
        }
        fx.write("api/src/a.rs", "pub fn find() {}\n// one line\n");
        fx.write("api/src/bad.xyz", "find\n");
        fx.write("web/b.rs", "pub fn find() {}\n");
        let out = run_explore(fx.path(), "api/src/ find");
        assert!(
            out.contains("# find — 1 def(s)") && out.contains("- api/src/a.rs:1 "),
            "{repo}: {out}"
        );
        assert!(!out.contains("api/bad.xyz"), "{repo}: {out}");
        let out = run_explore(fx.path(), "api/src/ a.rs:2-2");
        assert!(
            out.contains("one line") && !out.contains("no matches"),
            "{repo}: {out}"
        );
        for query in ["api/src/ api/src/a.rs", "api/src/ api/src/a.rs find"] {
            let out = run_explore(fx.path(), query);
            assert!(
                out.contains("api/src/a.rs") && !out.contains("not found"),
                "{repo} {query}: {out}"
            );
        }
    }
    let fx = TempFixture::new("dir_excluded");
    fx.write("gen/a.rs", "pub fn hidden_one() {}\n");
    fx.write("src/b.rs", "pub fn shown() {}\n");
    let out = Command::new(haluz_bin())
        .args(["--exclude", "gen/**", "-q", "gen/ hidden_one", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    let out = String::from_utf8_lossy(&out.stdout);
    assert!(!out.contains("gen/a.rs"), "{out}");
}

/// The text beside a file's name is looked for in that file.
#[test]
fn a_quoted_text_beside_a_file_is_searched_in_the_file() {
    let fx = TempFixture::new("text_in_file");
    fx.write("main.rs", "pub fn boot() {}\n");
    fx.write("http.ts", "export const note = 'boot';\n");
    let out = run_explore(fx.path(), "main.rs \"boot\"");
    assert!(
        out.contains("- main.rs:1") && !out.contains("http.ts"),
        "{out}"
    );
    let out = run_explore(fx.path(), "main.rs \"const note\"");
    assert!(out.contains("- http.ts:1"), "{out}");
}

/// What the text notes say, JSON and `--rows` say too.
#[test]
fn json_and_rows_carry_the_notes() {
    let fx = TempFixture::new("notes_json");
    fx.write("c.py", "RATE = 3\n\ndef g():\n    return RATE\n");
    let run = |args: &[&str]| {
        let out = Command::new(haluz_bin())
            .args(["-q", args[0], args[1], "--path"])
            .arg(fx.path())
            .output()
            .expect("run haluz");
        (
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    let json: Value = serde_json::from_str(&run(&["RATE nosuch", "--json"]).0).expect("json");
    assert_eq!(json["notes"], json!(["not found: `nosuch`"]));
    let json: Value = serde_json::from_str(&run(&["RATE", "--json"]).0).expect("json");
    assert!(json.get("notes").is_none(), "{json}");
    let (rows, notes) = run(&["RATE nosuch", "--rows"]);
    assert!(
        rows.starts_with("c.py:4 ") && !rows.contains("nosuch"),
        "{rows}"
    );
    assert!(notes.contains("not found: `nosuch`"), "{notes}");
}

/// A broken request is an error of its own, with its `id`: the worker answers the next one.
#[test]
fn json_worker_survives_broken_requests() {
    let fx = TempFixture::new("json_broken");
    fx.write("repo.py", "def gone_now():\n    pass\n");
    fx.write("use.py", "from repo import lost_def\n\nlost_def()\n");
    let hunk = |n: &str| {
        format!(
            "--- a/repo.py\n+++ b/repo.py\n@@ -{n},2 +{n},2 @@\n-def lost_def():\n-    pass\n+y\n+z\n"
        )
    };
    let mut input: Vec<u8> = Vec::new();
    for line in [
        json!({"id": 1, "query": "impact", "diff": hunk("1000000000")}).to_string(),
        json!({"id": 2, "query": "impact", "diff": hunk("18446744073709551615")}).to_string(),
        json!({"id": 3, "diff": "x"}).to_string(),
        json!({"id": 4, "query": "impact", "diff": 5}).to_string(),
        // Past the file's end, yet a number a file may have: stale, and no memory by the number.
        json!({"id": 5, "query": "impact", "diff": hunk("90000000")}).to_string(),
    ] {
        input.extend(line.as_bytes());
        input.push(b'\n');
    }
    input.extend(b"{\"id\":6,\"query\":\"\xff\xfe\"}\n");
    input.extend(b"{\"id\":7,\"query\":\"gone_now\"}\n");
    let mut child = Command::new(haluz_bin())
        .arg("json")
        .arg(fx.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn haluz json");
    (child.stdin.take().expect("stdin").write_all(&input)).expect("write");
    let out = child.wait_with_output().expect("wait");
    let answers: Vec<Value> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).expect("json line"))
        .collect();
    let ids: Vec<i64> = answers.iter().filter_map(|a| a["id"].as_i64()).collect();
    assert_eq!(ids, [1, 2, 3, 4, 5, 6, 7], "{answers:?}");
    for a in &answers {
        let broken = a["id"] != 5 && a["id"] != 7;
        assert_eq!(a.get("error").is_some(), broken, "{a}");
    }
    let text = answers[4].to_string();
    assert!(
        text.contains("lost_def") && text.contains("90000000"),
        "{text}"
    );
    assert_eq!(answers[6]["total_defs"], 1);
}

/// A bracketed statement of many lines is read once, not again for each of them; a lambda on one
/// of its first lines changes nothing.
#[test]
fn a_long_vb_statement_is_read_in_linear_time() {
    let fx = TempFixture::new("long_vb_statement");
    let rows = "            \"row\" &\n".repeat(20_000);
    fx.write(
        "A.vb",
        &format!(
            "Public Class A\n    Sub Run()\n        Dim s = Join(Pick(Function(x) x.Name),\n{rows}            \"\")\n        Done()\n    End Sub\n    Sub Done()\n    End Sub\nEnd Class\n"
        ),
    );
    let start = std::time::Instant::now();
    let out = run_explore(fx.path(), "A.Done");
    let took = start.elapsed();
    assert!(out.contains("1 call(s)"), "{out}");
    assert!(took.as_secs() < 5, "{took:?}");
}

/// What a commit can add below the repository root (a file or directory named `.hg` or `.svn`,
/// a nested repository) does not switch off an `--exclude` written relative to that root.
#[test]
fn an_exclude_glob_holds_whatever_repository_marker_the_tree_contains() {
    // The root's own marker, then what is added below it.
    for (root, added) in [
        (".git/HEAD", "src/.hg"),
        (".git/HEAD", "src/.svn"),
        (".git/HEAD", "src/.hg/store"),
        (".git/HEAD", "src/.svn/entries"),
        // A worktree or submodule has a `.git` file.
        (".git", "src/.hg"),
        // A real Mercurial or Subversion checkout, without any `.git`.
        (".hg/store", "src/.svn"),
        (".svn/entries", "src/.hg"),
        // Nested repositories.
        (".git/HEAD", "src/.git/HEAD"),
        (".git/HEAD", "src/.git"),
        (".hg/store", "src/.git/HEAD"),
    ] {
        let fx = TempFixture::new("exclude_marker");
        fx.write(root, "x\n");
        fx.write(added, "x\n");
        fx.write(
            "src/secret/k.ts",
            "export class HKey { hsave() {} } // MARKER\n",
        );
        fx.write("src/app.ts", "export function vis() { new HKey(); }\n");
        let run = |args: &[&str], glob: &str| -> String {
            let out = Command::new(haluz_bin())
                .args(args)
                .args(["--exclude", glob, "--path"])
                .arg(fx.path().join("src"))
                .output()
                .expect("run haluz");
            let err = String::from_utf8_lossy(&out.stderr);
            String::from_utf8_lossy(&out.stdout).into_owned() + &err
        };
        for args in [
            &["-q", "HKey"][..],
            &["-q", "HKey.hsave"],
            &["-q", "\"MARKER\""],
            &["-q", "secret/"],
            &["-q", "src/secret/"],
            &["impact", "HKey"],
            &["impact", "src/app.ts"],
        ] {
            let text = run(args, "src/secret/");
            assert!(
                !text.contains("k.ts") && !text.contains("class HKey"),
                "{root} {added} {args:?}: {text}"
            );
        }
        let text = run(&["-q", "HKey"], "src/secret/");
        assert!(text.contains("`--exclude` hid "), "{root} {added}: {text}");
        // Only the glob hides it.
        let text = run(&["-q", "HKey"], "src/other/");
        assert!(text.contains("k.ts:1"), "{root} {added}: {text}");
        // A repository in the home directory is a root as well.
        let out = Command::new(haluz_bin())
            .args(["-q", "HKey", "--exclude", "src/secret/", "--path"])
            .arg(fx.path().join("src"))
            .env("HOME", fx.path())
            .env("USERPROFILE", fx.path())
            .output()
            .expect("run haluz");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(!text.contains("k.ts"), "{root} {added}: {text}");
        // Relative to the nested repository the glob works as well.
        if !matches!(added, "src/.hg" | "src/.svn") {
            let text = run(&["-q", "HKey"], "/secret/");
            assert!(!text.contains("k.ts"), "{root} {added}: {text}");
        }
    }
}

/// The repository a search in a subdirectory names is the real one, not a directory that only
/// holds a file named `.hg` or `.svn`.
#[test]
fn a_file_named_like_a_repository_marker_is_not_a_repository_root() {
    for (root, added) in [
        (".git/HEAD", "sub/.hg"),
        (".git", "sub/.svn/entries"),
        (".hg/store", "sub/.svn"),
    ] {
        let fx = TempFixture::new("marker_file");
        fx.write(root, "x\n");
        fx.write(added, "x\n");
        fx.write("sub/s.rs", "pub fn inner() {}\n");
        fx.write("other.rs", "pub fn outer() {}\n");
        let out = run_explore(&fx.path().join("sub"), "outer");
        assert!(out.contains("other.rs:1"), "{root} {added}: {out}");
    }
}

/// A migration that drops a procedure and creates it again calls nothing.
#[test]
fn impact_of_a_recreated_procedure_counts_its_callers_only() {
    let fx = TempFixture::new("sql_recreated");
    let create = "CREATE PROCEDURE dbo.Order_Close @Id INT AS\nSELECT @Id\nGO\n";
    fx.write("m1.sql", create);
    for n in 2..6 {
        let drop = "IF OBJECT_ID('[dbo].[Order_Close]') IS NOT NULL\nBEGIN\n    DROP PROCEDURE [dbo].[Order_Close]\nEND\nGO\n";
        fx.write(&format!("m{n}.sql"), &format!("{drop}{create}"));
    }
    fx.write(
        "run.sql",
        "CREATE PROCEDURE dbo.Order_Run AS\nEXEC dbo.Order_Close 1\nGO\n",
    );
    fx.write(
        "A.cs",
        "public class A { void B(Db db) { db.Proc(\"[dbo].[Order_Close]\"); } }\n",
    );
    let out = Command::new(haluz_bin())
        .args(["impact", "Order_Close", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("Direct callers: 2 "), "{text}");
    assert!(text.contains("run.sql:2 `dbo.Order_Run`"), "{text}");
    assert!(text.contains("A.cs:1 `B`"), "{text}");
    assert!(!text.contains("DROP PROCEDURE"), "{text}");
    assert!(text.contains("4 SQL statement(s) that drop"), "{text}");
}

/// `TRUNCATE` empties the table as a `DELETE` does; dropping the table is no use of it.
#[test]
fn impact_counts_a_truncate_as_a_caller() {
    let fx = TempFixture::new("sql_truncate");
    fx.write(
        "a.sql",
        "CREATE TABLE dbo.Orders (Id int)\nGO\nCREATE PROCEDURE dbo.Clear_All AS\nTRUNCATE TABLE dbo.Orders\nGO\nDROP TABLE dbo.Orders\nGO\n",
    );
    let out = Command::new(haluz_bin())
        .args(["impact", "Orders", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("Direct callers: 1 "), "{text}");
    assert!(text.contains("a.sql:4 `dbo.Clear_All`"), "{text}");
}

/// The callees belong to the definitions the answer lists, not to all of that name.
#[test]
fn callees_are_those_of_the_listed_definitions() {
    let fx = TempFixture::new("listed_callees");
    fx.write("a.py", "def run():\n    first()\n\ndef first(): pass\n");
    fx.write("b.py", "def run():\n    second()\n\ndef second(): pass\n");
    let callees = |max: &str| {
        let out = Command::new(haluz_bin())
            .args(["-q", "run", "--no-source", "--max-results", max, "--path"])
            .arg(fx.path())
            .output()
            .expect("run haluz");
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        (text.contains("first()"), text.contains("second()"), text)
    };
    let (first, second, text) = callees("2");
    assert!(first && second, "{text}");
    let (first, second, text) = callees("1");
    assert!(first && !second, "{text}");
    // The file the query names is listed first.
    let out = Command::new(haluz_bin())
        .args([
            "-q",
            "b.py run",
            "--no-source",
            "--max-results",
            "1",
            "--path",
        ])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        text.contains("second()") && !text.contains("first()"),
        "{text}"
    );
}

/// A name's places are judged without a climb to the root for each: minutes here before.
#[test]
fn a_name_repeated_in_a_deep_expression_is_read_fast() {
    let fx = TempFixture::new("deep_names");
    let cells: String = (0..1500)
        .map(|i| format!(" + \"<td id='x'>\" + row.v{i}"))
        .collect();
    let text = format!(
        "class N {{ id = 1; }}\nfunction f(n, row) {{ return \"\"{cells} + n.id; }}\nf(new N(), {{}});\n"
    );
    fx.write("a.js", &text);
    let start = std::time::Instant::now();
    let out = Command::new(haluz_bin())
        .args(["-q", "N.id", "--no-source", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("a.js"), "{text}");
    assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());
}

/// Trees an extractor recurses through on whichever thread reads the file: a parse worker (three
/// files name the word) and the one reading a diff's old side. A debug build ran out of stack.
#[test]
fn nested_expressions_do_not_overflow_a_worker_stack() {
    let fx = TempFixture::new("nested_exprs");
    let plus = " + \"a\"".repeat(150);
    let deep = [
        (
            "rs",
            format!("fn f(a: Target) {{ a{}; }}\n", ".b()".repeat(80)),
        ),
        (
            "go",
            format!("package x\n\nfunc f(t Target) string {{ return \"a\"{plus} }}\n"),
        ),
        (
            "java",
            format!("class Deep {{\n  String f(Target t) {{ return \"a\"{plus}; }}\n}}\n"),
        ),
    ];
    for (ext, text) in &deep {
        for i in 0..3 {
            fx.write(&format!("{ext}/d{i}.{ext}"), text);
        }
    }
    let java = &deep[2].1;
    let line = java.lines().nth(1).expect("the method");
    let diff = format!(
        "--- a/java/d0.java\n+++ b/java/d0.java\n@@ -1,3 +1,3 @@\n class Deep {{\n-{}\n+{line}\n }}\n",
        line.replace("Target t", "Other t"),
    );
    fx.write("x.diff", &diff);
    for query in ["rs/d0.rs f", "Target", "impact diff:x.diff"] {
        let out = Command::new(haluz_bin())
            .args(["-q", query, "--no-source", "--path"])
            .arg(fx.path())
            .output()
            .expect("run haluz");
        assert!(out.status.success(), "{query}: {:?}", out.status);
    }
}

/// Hundreds of overloads of one signature were compared pair by pair for each call: minutes here.
#[test]
fn same_signature_builders_are_resolved_fast() {
    let fx = TempFixture::new("many_builders");
    let classes: String = (0..400)
        .map(|i| {
            format!(
                "class C{i} {{\n  static class Builder {{ Builder name(String s) {{ return this; }} }}\n  \
                 static void use() {{ new C{i}.Builder().name(\"x\"); }}\n}}\n"
            )
        })
        .collect();
    fx.write("Many.java", &format!("package p;\n{classes}"));
    let start = std::time::Instant::now();
    let out = Command::new(haluz_bin())
        .args(["-q", "Builder.name(String)", "--no-source", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("400 def(s), 400 call(s)"), "{text}");
    assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());
}

/// A translation key of several words is one text, not a list of names: its use was missed and
/// uses of its words listed. The matrix does not run `impact`, so the case is here.
#[test]
fn impact_of_a_key_of_several_words_finds_the_quoted_text() {
    let fx = TempFixture::new("spaced_key");
    for lang in ["en", "cs"] {
        fx.write(
            &format!("i18n/{lang}.json"),
            "{\n  \"New API key\": \"x\"\n}\n",
        );
    }
    fx.write(
        "app.tsx",
        "export function page() {\n  return t(\"New API key\");\n}\nexport function Link() {\n  return <Trans>New API key</Trans>;\n}\nexport function store(key: string) {\n  return key; // a renew api keyring\n}\nstore(\"a\");\n",
    );
    let out = Command::new(haluz_bin())
        .args(["-q", "impact i18n/en.json:2", "--path"])
        .arg(fx.path())
        .output()
        .expect("run haluz");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("2 `page`"), "{text}");
    assert!(text.contains("5 `Link`"), "{text}");
    assert!(!text.contains("`store`"), "{text}");
}

#[test]
fn members_cut_by_max_results_are_counted_for_a_qualified_type() {
    let fx = TempFixture::new("cut_members");
    let class = "class Stories\n  def a\n  end\n  def b\n  end\n  def c\n  end\nend\n";
    fx.write("stories.rb", class);
    fx.write("mod.rb", &format!("module Mod\n{class}end\n"));
    let req = ExploreRequest {
        query: "Mod::Stories".to_string(),
        path: fx.path().to_path_buf(),
        max_results: 2,
        include_source: false,
    };
    let out = explore(&req).expect("explore");
    assert!(out.contains("(+1 more members)"), "{out}");
    assert!(!out.contains("stories.rb:1"), "{out}");

    // Fields and properties count too.
    fx.write(
        "a.cs",
        "class Out {\n  public class In {\n    int f;\n    int g;\n    public int P { get; set; }\n    void M() {}\n  }\n}\n",
    );
    let cut = |max_results| {
        let req = ExploreRequest {
            query: "Out.In".to_string(),
            path: fx.path().to_path_buf(),
            max_results,
            include_source: false,
        };
        explore(&req).expect("explore")
    };
    assert!(cut(2).contains("(+2 more members)"), "{}", cut(2));
    assert!(!cut(50).contains("more members"), "{}", cut(50));
}
