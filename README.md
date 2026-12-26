<h1 align="center">
  <img src="assets/logo-light.svg#gh-light-mode-only" alt="haluz" width="280">
  <img src="assets/logo-dark.svg#gh-dark-mode-only" alt="haluz" width="280">
</h1>

**Your SSD is faster than a graph database.**

**haluz** (`/ˈha.luz/`, *"ha-looz"*) — Czech for *a tree branch* (Tree-sitter ASTs) and slang for *a wild stroke of luck* — is an **MCP server that answers AI coding agents' code questions across 26 languages in one call.** It works the moment it starts — point it at any repository, no index to build and no setup to run. Queries return in tens of milliseconds, and the agent gets at once what otherwise takes a dozen greps and whole-file reads — **fewer tokens, fewer round-trips, faster work.**

Ask `code_explore` *"OrderService.save"* and it returns the definition with line-numbered source plus only the **real call sites** — filtered by receiver type, inheritance and overloads, so `other.save()` on an unrelated class is not listed.

## Why haluz?

- **Fast without an index**: ripgrep scans the repo in parallel and Tree-sitter parses only the few candidate files, on every query. No indexing step, no database, no background daemon — and nothing to go stale after an edit or `git checkout`.
- **Fewer tokens**: one compact tool returns focused definitions and verified call sites in a single round-trip, so agents and their subagents stop reading whole files to answer "who calls this?".
- **Precise, not grep**: resolves receiver types, local type inference (`var`, `:=`, `let`, `const`), return types across files, import aliases, interfaces/traits/inheritance, overloads, lambdas and extension methods instead of drowning the agent in look-alike text matches.
- **Safe by construction**: strictly read-only, no network, and no exec, enforced by the OS kernel sandbox on macOS (Seatbelt), Linux (Landlock), and Windows (AppContainer). If the sandbox cannot be entered (for example on a kernel without Landlock), haluz warns on stderr and keeps running without it; `haluz sandbox-check` reports the real state.

## Supported Languages (26)

Bash, C, C#, C++, CSS / SCSS / Sass / Less, Dart, Elixir, Go, HTML templates (Angular, Vue, Svelte), Java, JavaScript / JSX, Kotlin, Lua, Markdown (headings), Pascal / Delphi, PHP, Protobuf, Python, Ruby, Rust, SQL / T-SQL, Scala, Swift, TypeScript / TSX, Visual Basic .NET, and Zig. Ruby also covers `.rake`, `.gemspec` and `.ru`; `.erb` templates are not searched.

SQL inside string literals (JDBC, `@Query`, Python, Go, TypeScript and more) counts as a reference: querying a table or view name also lists the code that selects from, inserts into, updates or deletes from it. A string that is just the name of a routine, table or view the repository's SQL creates (`"[dbo].[Order_Close]"`) counts too, and `Orders.Status` lists the uses of a column in `.sql` files.

Configuration files (YAML, JSON, XML, TOML, `.properties`) are searched by key, so `server.port` finds its definition and `@Value("${server.port}")`, and `UserMapper.selectById` also finds its `<select id>` in the mapper XML; tables, columns and properties in a MyBatis mapper's SQL and result maps are listed as uses.

For five languages, every rule of the language specification that decides what a name or call binds to has a compiler-checked example, and `cargo test` reruns them all. The Go, C#, Java and Rust counts also include some rules beyond the specification text, such as build and module layout.

| Language   | Rules | Accounted for |
| ---------- | ----- | ------------- |
| Go         | 157   | 157           |
| C#         | 192   | 192           |
| TypeScript | 158   | 158           |
| Java       | 147   | 147           |
| Rust       | 113   | 109           |

*Accounted for* means haluz gives the expected answer, which for a few rules is on purpose a weaker label than `exact`, or that the rule is declared out of scope (6 in all). Rules and known gaps are listed in [`tests/coverage`](tests/coverage).

## Install

Two ways, both register haluz in your AI clients for you:

- **[`npx`](#quick-setup-npx)** (any platform, updates itself): needs Node.js 18+ and `git`, and internet access whenever a client starts haluz.
- **[Binary + `haluz-setup`](#offline-install-binary)** (Homebrew, Windows zip, Linux tarball, source): works offline; update by installing a newer release.

### Quick setup (`npx`)

```sh
npx -y github:PixCZ/haluz#stable setup
```

This detects installed AI clients and registers the standard `npx` entry (use `--target <clients>` to pick clients, `--dry-run` to preview, or `print-config <client>` for one snippet). Supported: **GitHub Copilot** (**VS Code**, **VS Code Insiders**, **Copilot CLI**, **JetBrains IDEs**, **Visual Studio**), **OpenCode**, **Claude Code** (with `code_explore` auto-allow), **Claude Desktop**, **Cursor**, **Windsurf**, **Gemini CLI**, **Antigravity**, **Codex CLI**, **Zed**, **JetBrains Junie / Air**, and **Kiro**.

Nothing is published to the npm registry: `npx` runs [`npx/haluz.js`](npx/haluz.js) directly from GitHub's `stable` tag (moved only after every release asset is online), downloads and SHA-256-verifies the binary into `~/.cache/haluz` (`%LOCALAPPDATA%\haluz` on Windows), and checks `stable` on each start. Only the launcher uses the network; the `haluz` binary itself has no network code and runs sandboxed.

### Offline install (binary)

#### macOS (Homebrew)

```sh
brew tap PixCZ/tap
brew install PixCZ/tap/haluz
haluz-setup setup          # Register haluz in detected AI clients
```

Upgrade with `brew upgrade haluz`.

#### Windows (Portable ZIP)

Download `haluz-<version>-x64.zip` (`-arm64.zip` on ARM PCs) from [GitHub Releases](https://github.com/PixCZ/haluz/releases), extract it, and double-click `haluz-setup.exe` (copies `haluz.exe` to `%USERPROFILE%\.local\bin` and registers detected clients; `PATH` is not needed). If SmartScreen warns on a new unsigned release, click **More info → Run anyway**.

#### Linux (static binaries, x64 & arm64)

Download `haluz-<version>-linux-x64.tar.gz` or `haluz-<version>-linux-arm64.tar.gz` from [GitHub Releases](https://github.com/PixCZ/haluz/releases), extract it, and run `./haluz-setup install` (static musl binaries, works on any distro).

#### From Source

```sh
cargo build --release --locked
./target/release/haluz-setup install
```

Run `./target/release/haluz-setup --help` for `setup`, `--target`, `--npx`, `print-config`, `--dry-run`, and `uninstall`.

### Manual client config

Most MCP clients accept:

```json
{
  "mcpServers": {
    "haluz": {
      "command": "npx",
      "args": ["-y", "github:PixCZ/haluz#stable", "mcp"]
    }
  }
}
```

For an installed binary, set `"command"` to the absolute path of `haluz` (e.g. `~/.local/bin/haluz`) and `"args": ["mcp"]`; on Windows if a client fails to start `npx`, use `"command": "cmd", "args": ["/c", "npx", "-y", "github:PixCZ/haluz#stable", "mcp"]`. Run `npx -y github:PixCZ/haluz#stable print-config <client>` (or `haluz-setup print-config <client>`) to print a client's exact snippet.

<details>
<summary>Client config paths & CLI commands</summary>

| Client             | Config path or CLI command                                                                                                                     |
| ------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------- |
| Claude Code        | `claude mcp add --scope user haluz -- npx -y "github:PixCZ/haluz#stable" mcp`                                                                  |
| Claude Desktop     | `~/Library/Application Support/Claude/claude_desktop_config.json` (macOS) / `%APPDATA%\Claude\claude_desktop_config.json` (Windows)            |
| Codex CLI          | `codex mcp add haluz -- npx -y "github:PixCZ/haluz#stable" mcp` (or `~/.codex/config.toml`)                                                    |
| OpenCode           | `opencode mcp add --global haluz -- npx -y "github:PixCZ/haluz#stable" mcp` (`~/.config/opencode/opencode.json`)                               |
| VS Code / Insiders | `code --add-mcp '{"name":"haluz","command":"npx","args":["-y","github:PixCZ/haluz#stable","mcp"]}'` (`mcp.json` uses `"servers"`)              |
| GitHub Copilot CLI | `~/.copilot/mcp-config.json` (add `"tools": ["*"]`)                                                                                            |
| JetBrains IDEs     | `~/.config/github-copilot/intellij/mcp.json` / `%LOCALAPPDATA%\github-copilot\intellij\mcp.json` (`"servers"`); Junie: `~/.junie/mcp/mcp.json` |
| Visual Studio      | `%USERPROFILE%\.mcp.json` (`"servers"` block)                                                                                                  |
| Cursor             | `~/.cursor/mcp.json`                                                                                                                           |
| Windsurf           | `~/.codeium/windsurf/mcp_config.json`                                                                                                          |
| Gemini CLI         | `~/.gemini/settings.json`                                                                                                                      |
| Antigravity        | `~/.gemini/config/mcp_config.json`                                                                                                             |
| Zed                | `~/.config/zed/settings.json` (`"context_servers"` block)                                                                                      |
| Kiro               | `~/.kiro/settings/mcp.json`                                                                                                                    |

> **macOS Claude Desktop note:** Dock-launched apps do not inherit shell `PATH`, so `npx` from Homebrew or nvm may fail (`spawn npx ENOENT`); use [macOS (Homebrew)](#macos-homebrew) with `haluz-setup setup` instead.

</details>

### Uninstall

- `npx` setup: `npx -y github:PixCZ/haluz#stable uninstall`, then delete `~/.cache/haluz` (`%LOCALAPPDATA%\haluz` on Windows).
- Binary: `haluz-setup uninstall` (plus `brew uninstall haluz` if installed via Homebrew).

## Usage

### MCP Tool: `code_explore`

Query examples:
- `UserService.save` — calls to `UserService.save` (and its interface/supertype/subtype hierarchy), filtering out unrelated `save()` calls.
- `UserService.save(User)` — filters both definitions and call sites to the `(User)` overload.
- `UserRepository` — type definition, members, implementations, and usages (plus `Did you mean` when nothing matches).
- `src/app/app.component.ts` or `schema.sql` — file outline (definitions, types and their fields, or component bindings).
- `.btn-primary`, `<gov-button>`, `dbo.Orders` — CSS selectors/tokens, HTML/Angular/Vue/Svelte components, and SQL/T-SQL tables/views/procedures.
- `"Connection refused"` — exact literal fulltext search across source and config/text files with enclosing functions.
- `UserController UserService save` or `src/app.go App.run App.stop` — multiple names in one call, or scoped to one file; a directory works too (`src/api/ UserService`).
- `impact UserService.save`, `impact src/order.rs:40-65` or `impact diff:changes.diff` (a unified diff from `git diff`, `svn diff`, ..., kept inside the workspace) — optional blast-radius summary: direct and transitive callers (up to `depth=3`) plus nearby tests; for a diff, each target's changed lines and where the repository functions they call are defined. `impact diff:changes.diff UserService.save src/order.rs` shows only those targets of the diff, with their whole change.

| Parameter        | Required | Default | Description                                                                             |
| ---------------- | -------- | ------- | --------------------------------------------------------------------------------------- |
| `query`          | Yes      | —       | Symbol (`Type.method`), type, selector/tag, file path (outline), or text                |
| `path`           | No       | CWD     | Project root directory                                                                  |
| `max_results`    | No       | `20`    | Maximum definitions and call sites (`1`–`200`); a source file's outline lists up to 200 |
| `include_source` | No       | `true`  | Include line-numbered source code for matched definitions                               |
| `include_calls`  | No       | `true`  | `false`: definitions (and their source) only, the uses are just counted                 |

**Tip for lazy-loading MCP clients** (e.g. OpenCode Code Mode, Claude Code tool search): add one pointer line to your global `AGENTS.md` / `CLAUDE.md` (`haluz` provides its schema on demand):

> For symbol definitions, references, call sites, and type hierarchies, use the `haluz` MCP server (`code_explore`) first before grep or reading files.

### CLI & JSON API

```sh
haluz --query "UserService.save(User)" --path /path/to/repo
haluz --query "UserService.save" --path . --no-source
haluz --query "UserService.save" --path . --no-calls
haluz --query "UserService.save" --path . --rows
haluz --query "UserService.save(User)" --path /path/to/repo --json
haluz impact UserService.save --path /path/to/repo --depth 3
git diff | haluz impact --diff - --path /path/to/repo
git diff | haluz impact --diff - --path /path/to/repo UserService.save
```

Calls, usages and matches are listed as `path:line in <function>` rows under one `[confidence: reason]` line per run of rows that share it. A file outline names the file once in its heading; its definition rows start with their lines (`12-40`, or `12` for one line), and a run of members follows one line naming their owner (`[UserService]`; `[top-level]` after an owner's run). A type's fields follow its row as `fields: name:line, ...` (C# and Kotlin properties have rows of their own). `src/app.go:25-40` gives those lines of the file, numbered, with the outline rows of the definitions on them (the rows alone with `include_source: false`); at most 200 lines, and a note says where a longer range goes on. In C#, a file outline and a type's `## Members` also list its properties, fields and events (an enum's values only under `## Members`). `impact` lists its direct callers the same way, a `[confidence: reason]` line per run (`[exact]` only after another); among transitive callers and tests, several of one file that share a tag follow it (`[hierarchy] 12 `a`, 40 `b` via `X.run``).

A query of several names leaves out words it reads as part of a sentence (`find`, `get`, `on`, `of`, `use`, `method`, ...); the answer says which (`> Note: not searched, read as filler: ...`), so ask for such a name alone or as `Type.name`. Written with a capital and naming a definition, such a word is searched like the rest (`Execute ExecuteC Find`), unless the query opens with one and so reads as a request. Each name of a list is answered as it would be alone, whatever the others are, and those that match nothing are named (`> Note: not found: ...`). Lines that mention a name but that the answer neither lists nor counts, whole-line comments aside, are counted in a note (`> Note: 37 more line(s) in 12 file(s) mention ...`; `unclassified_out` and `unclassified_files` in `--json`), so `0 call(s)` beside it does not mean unused. The note also counts and places lines in files haluz does not parse, such as `.erb` or `.cshtml` (not prose, data or key files), and names source files it could not read (over 2 MB, binary or UTF-16, no access). A Vue component is found under either spelling of its tag, `<user-card>` or `<UserCard>`, whichever a template writes; in Svelte `<user-card>` is a custom element. In a template `.user-card` lists the uses of the class and `<user-card>` those of the tag; the bare name lists both.

Locations only (`--no-source`, `include_source: false`) print a call's source line only under `probable` and `unresolved` rows and under text matches, and the outline of a source file names a function or method by kind and name without its signature (constants, and files whose lines are the content — CSS, HTML, SQL, Markdown, Protobuf, configuration — keep the line). Definitions only (`--no-calls`, `include_calls: false`) leave out calls, usages, tests and callees; the heading still counts them, and a text search keeps its matches. `--rows` prints just the rows of calls, usages, tests and matches, one per line with their `[confidence: reason]`, then the places of calls on a receiver of unknown type (`path:line [receiver of unknown type]`), for `grep` and scripts.

A `Type.method` answer lists the calls whose receiver is known to be that type. Calls of the same name on a receiver whose type could not be determined follow them under `[probable: receiver of unknown type, no other type defines the name]` when no unrelated type in the repository has a member of that name and it is not a common library name (`close`, `push`). Otherwise they are not mixed in: the header counts them (`N on a receiver of unknown type`) and a `## Receiver of unknown type` section gives their places, one `path:line, line` row per file (`154 x2` for two calls on a line), so they can be checked by hand; `--json` and the worker give them as `unresolved_at` (`[{"path":..,"lines":[..]}]`) and their count as `unresolved_out`. Reads and writes of a `Type.field` are treated the same, one per line.

For scripts running many queries without per-query spawn overhead, start the sandboxed NDJSON stdin/stdout worker (`haluz json /path/to/repo`, optionally locked to `<ROOT>`) and send one `{"id":1,"query":"...","max_results":20,"include_source":false}` line per query; `{"id":2,"query":"impact","diff":"<unified diff>"}` answers as `haluz impact --diff - --json` does for that diff. JSON answers carry a `notes` array; `--rows` prints the notes on stderr.

Searches skip what git ignores in each repository, nested ones and worktrees included (`.gitignore`, `.git/info/exclude`, global excludes), and what `.ignore` files at any level exclude, except that with a locked root only ignore files inside it count (no global excludes, no `.gitignore` above it), submodules' `info/exclude` is not read, and on Windows neither are global excludes. Outside a repository (SVN, exported trees) `.gitignore` files apply from the locked root, else from the searched directory, down; global excludes do not. `--exclude <GLOB>` (repeatable, gitignore syntax relative to the locked root, else every repository root enclosing the searched directory, else that directory, e.g. `--exclude Generated/ --exclude '*.Designer.cs'`; `/bin` anchors there) skips more for `--query`, `impact`, `json` and `mcp`; files named in a query, a diff or `path` are still analysed. A link to an excluded file does not open it, and a `path` inside an excluded directory gives nothing; only a file named by its own path is read. An ignore rule limits the search only: an ignored file that visible code imports is still read, as generated code holds real definitions; `--exclude` holds however a file is reached. haluz does not filter secret files by name (`secrets.yaml` and `credentials.json` are read like any other config file): `--exclude` or an ignore file keeps them out of searches, though not out of a query that names them.

## Security Model

I come from a corporate environment myself, so protecting proprietary source code is my top priority — even against a compromised dependency or update.

| Binary        | Platform                 | Read files                | Write files             | Network | Subprocesses |
| ------------- | ------------------------ | ------------------------- | ----------------------- | ------- | ------------ |
| `haluz`       | macOS (Seatbelt)         | Filesystem (or `<ROOT>`)  | Blocked                 | Blocked | Blocked      |
| `haluz`       | Linux (Landlock)         | Filesystem (or `<ROOT>`)  | Blocked                 | Blocked | Blocked      |
| `haluz`       | Windows (AppContainer)   | Local disks (or `<ROOT>`) | Blocked                 | Blocked | Blocked      |
| `haluz-setup` | Installer (run manually) | Filesystem                | Install & client config | None    | Setup only   |

- **No network code or telemetry**: zero networking or async crates in `Cargo.lock`.
- **Workspace lock**: append a root directory (`"args": ["mcp", "/path/to/repo"]` or `["-y", "github:PixCZ/haluz#stable", "mcp", "/path/to/repo"]`) to confine all reads to one directory; UNC/SMB network paths are always blocked on Windows.
- **Automated CI audits**: every build scans dependencies and compiled binaries for network APIs, checks binary hardening, and verifies zero network traffic at runtime ([`scripts/check-supply-chain.py`](scripts/check-supply-chain.py)).

Verify sandbox enforcement on your machine at any time:

```sh
haluz sandbox-check
```

> **Windows portable ZIP note:** `haluz-setup install` (into `~/.local/bin`) and `npx` set up the AppContainer permissions of `haluz.exe` automatically. If you extract the ZIP manually and run that copy directly, it will warn "running WITHOUT the OS sandbox: AppContainer launch denied" — run `haluz-setup install` and use the installed copy instead.

## License

GPL-3.0-or-later — see [LICENSE](LICENSE).
