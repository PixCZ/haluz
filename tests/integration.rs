#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use haluz::resolve::{ExploreRequest, explore};
use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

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
    let bin = env!("CARGO_BIN_EXE_haluz");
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
        instructions.contains("code_explore"),
        "instructions should reference code_explore: {instructions}"
    );

    // Verify single dense tool
    let tools = responses[1]["result"]["tools"]
        .as_array()
        .expect("tools array");
    assert_eq!(tools.len(), 1, "expected exactly 1 MCP tool");
    assert_eq!(tools[0]["name"], "code_explore");
    assert_eq!(tools[0]["annotations"]["readOnlyHint"], true);
    assert_eq!(tools[0]["annotations"]["openWorldHint"], false);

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
    let bin = env!("CARGO_BIN_EXE_haluz");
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
    }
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

    let bin = env!("CARGO_BIN_EXE_haluz");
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
        "installed haluz failed sandbox-check"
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
        let raw = fs::read_to_string(h.join(emptied_rel)).unwrap();
        assert!(
            !raw.contains("haluz"),
            "{emptied_rel} still has haluz:\n{raw}"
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

    let bin = env!("CARGO_BIN_EXE_haluz");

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
