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
        out.contains("in `each %i` [exact: Box"),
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
        out.contains("presets.rs:2 in `save_preset` [exact: direct call]"),
        "module-qualified call misresolved:\n{out}"
    );

    // Every term gets the exact lookup it would get alone.
    let out = run_explore(fx.path(), "load_json save_json");
    assert!(
        out.contains("presets.rs:3 in `save_preset` [exact: direct call]")
            && out.contains("`pub fn save_json(path: &str)`"),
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
    assert!(
        out.contains("f199()") && out.contains("(5 more defs truncated by max_results=200)"),
        "outline truncation not reported:\n{out}"
    );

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
                    "include_source": false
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
        path_desc.contains("subdir") && path_desc.contains("optional"),
        "unexpected path description: {path_desc}"
    );
    assert_eq!(
        tools[0]["inputSchema"]["properties"]["max_results"]["minimum"],
        1
    );
    assert_eq!(
        tools[0]["inputSchema"]["properties"]["max_results"]["maximum"],
        200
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
        dc.contains("UserDataBase.DownloadContentDefault()")
            || dc.contains("TwitterUser.DownloadContentDefault()"),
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
    assert!(
        db_ci.contains("showing `DoBar`")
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
            && partial.contains("UserService.java:3-3")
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
        toggle.contains("cit-header.component.ts:3-3"),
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
        var_out.contains("cit-header.component.scss:2-2"),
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
        more.contains("cit-header.component.html:3-3") && more.contains("header.spec.ts:3"),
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
                && out.contains("globals.py:3 in `get_ctx` [exact: literal match]")
                && !out.contains("other.py"),
            "phrase query `{q}` failed:\n{out}"
        );
    }

    // 2-word capitalized error phrase falls back cleanly from `Qualified` to literal match.
    let two_word = run_explore(fx.path(), "Connection refused");
    assert!(
        two_word.contains("## Matches")
            && two_word.contains("globals.py:6 in `connect` [exact: literal match]"),
        "two-word phrase query failed:\n{two_word}"
    );

    // Literal text inside config/i18n files (e.g. `.json`), reported inside the key it sits in.
    let json_match = run_explore(fx.path(), "Session expired please sign in");
    assert!(
        json_match.contains("## Matches")
            && json_match.contains("i18n/messages.json:2 in `auth_expired` [exact: literal match]"),
        "JSON literal text query failed:\n{json_match}"
    );

    // Single-word quoted literal finds exact match without breaking unquoted SingleIdent.
    let quoted_err = run_explore(fx.path(), "\"ERR_DISK_FULL\"");
    assert!(
        quoted_err.contains("## Matches")
            && quoted_err.contains("globals.py:9 in `fail_disk` [exact: literal match]"),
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
                out.contains(&format!("{file}:{line}-")),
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
            && out.contains("omitted; read this range if full body is needed"),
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

    let out = run_explore(fx.path(), "orchestrate");
    let callees_section = out.split("## Callees").nth(1).unwrap_or("");
    let callees_line = callees_section
        .lines()
        .find(|l| l.starts_with("- ") && !l.starts_with("- ..."))
        .unwrap_or("");
    let helper_pos = callees_line.find("important_helper()");
    let commit_pos = callees_line.find("Service.commit()");
    let imported_pos = callees_line.find("imported_helper()");
    let err_pos = callees_line.find("Err()");
    let some_pos = callees_line.find("Some()");
    let trim_pos = callees_line.find("String.trim()");
    let first_unknown = callees_line.find("?.");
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
        "repo/imported callees should precede stdlib noise and `?.` entries:\n{out}"
    );
    assert!(
        out.contains("- ... (+") && out.contains("more callees)"),
        "callees truncation note missing:\n{out}"
    );

    let py_out = run_explore(fx.path(), "run");
    assert!(
        py_out.contains("?.save()") && py_out.contains("?.flush()"),
        "dynamic language unresolved callees should still be kept:\n{py_out}"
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
    let mut four = String::new();
    for name in ["fn_a", "fn_b", "fn_c", "fn_d"] {
        four.push_str(&make_fn(name, 68));
    }
    fx.write("four.py", &four);

    let out = run_explore(fx.path(), "fn_a fn_b fn_c fn_d");
    let src_section = out.split("## Source").nth(1).unwrap_or("");
    for name in ["def fn_a():", "def fn_b():", "def fn_c():", "def fn_d():"] {
        assert!(
            src_section.contains(name),
            "fair-share source starved `{name}`:\n{out}"
        );
    }
    assert!(
        src_section.contains("more lines)") && !src_section.contains("omitted:"),
        "expected per-def truncation without omitted blocks:\n{out}"
    );

    let mut many = String::new();
    for i in 0..5 {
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

    let many_out = run_explore(fx.path(), "alpha_fn beta_fn gamma_fn");
    assert!(
        many_out.contains("... (source truncated; omitted: ") && many_out.contains("many.py:"),
        "expected omitted source ranges when >200 lines budget exhausted:\n{many_out}"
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
        text.contains("`src/mid.rs`:4 in `mid_step`"),
        "missing direct caller mid_step:\n{text}"
    );
    assert!(
        text.contains("`src/api.rs`:4 in `handle_request` (depth 2 via `mid_step`)"),
        "missing transitive caller handle_request:\n{text}"
    );
    assert!(
        text.contains("`src/api.rs`:9 in `test_handle_request` (depth 3 via `handle_request`"),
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
@@ -1,24 +1,24 @@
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
    assert!(
        text.contains("[outside diff]"),
        "expected outside diff marker for src/caller.rs:\n{text}"
    );
    assert!(
        text.contains("## No Nearby Tests (depth <= 2)\n- `untested_helper`"),
        "expected untested_helper in No Nearby Tests:\n{text}"
    );
    assert!(
        !text.contains("- `MAGIC` (no static test callers"),
        "const MAGIC should not be flagged under No Nearby Tests:\n{text}"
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
    assert!(parsed["outside_diff_callers"].as_u64().unwrap_or(0) >= 2);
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
            && impact_text.contains("`src/lib.rs`:6 in `caller`")
            && impact_text.contains("\n  impact(x)"),
        "expected impact report with snippet via code_explore:\n{impact_text}"
    );

    let no_src_text = responses[3]["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or("");
    assert!(
        no_src_text.contains("`src/lib.rs`:6 in `caller`")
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
        rs_text.contains("`src/app.rs`:4 in `run_app`"),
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
        sym_text.contains("`src/app.rs`:4 in `run_app`")
            && !sym_text.contains("scripts/tool.py")
            && !sym_text.contains("scripts/cli.js"),
        "cross-language callers leaked into symbol impact:\n{sym_text}"
    );

    let ts_file = haluz::impact::run_impact_query("impact web/a.ts:1-3", fx.path(), 50, None)
        .expect("ts file impact");
    let ts_text = ts_file.format_text();
    assert!(
        ts_text.contains("`web/b.js`:4 in `boot`"),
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
        text.contains("`src/Controller.java`:4 in `Controller.handle`")
            && text.contains("[outside diff]"),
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
        ok_text.contains("target_fn") && ok_text.contains("`src/lib.rs`:6 in `caller_fn`"),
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
        String::from_utf8_lossy(&out.stdout).contains("removed `never_called`"),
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
    assert!(text.contains("5 more changed test(s) omitted"), "{text}");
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

    let (ok, _) = run(&["alpha", "--diff", diff.to_str().expect("utf-8 path")]);
    assert!(!ok, "targets next to --diff must be refused");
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
