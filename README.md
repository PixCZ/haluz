# haluz

**Your SSD is faster than a graph database.**

**haluz** (`/ˈha.luz/`, *"ha-looz"*) — Czech for *a tree branch* (Tree-sitter ASTs) and slang for *a wild stroke of luck* — gives AI coding agents CodeGraph-level code intelligence across 23 languages with **zero index, zero SQLite, and zero background daemon**.

## Why haluz?

Persistent code indexers and graph databases sound faster on paper, yet in practice **parallel on-demand disk scanning with ripgrep + parsing only the narrowed candidate files with Tree-sitter is often much faster than any graph database**:

- **Zero index, zero staleness**: no initial indexing wait, no `.codegraph/` clutter, no SQLite lock contention, and no background daemon — always 100% up to date immediately after edits or `git checkout`.
- **Semantic precision without raw-grep noise**: resolves receiver types, local type inference (`var`, `:=`, `let`, `const`), return types across files, import aliases, interfaces/traits/inheritance, and method overloads instead of drowning agents in false-positive text matches.
- **One compact MCP tool (`code_explore`)**: returns focused definitions and verified call sites in a single round-trip, keeping subagent prompts and token usage minimal — all running fail-closed inside an OS kernel sandbox.

## Install

### Any platform via `npx` (installs and updates itself)

Add one entry to your MCP client config. Needs Node.js 18+ and `git`. Nothing is published to the npm registry: `npx` runs the launcher straight from this GitHub repository at the `stable` tag, which the release workflow moves only once every asset of a new release is online.

```json
"haluz": { "command": "npx", "args": ["-y", "github:PixCZ/haluz#stable", "mcp"] }
```

Claude Code (all projects): `claude mcp add --scope user haluz -- npx -y "github:PixCZ/haluz#stable" mcp`. Without `--scope user`, Claude Code registers it only for the directory you ran the command in. The command only writes the config; haluz downloads itself when Claude Code next starts, and `claude mcp list` should show it as connected.

On first start, the launcher ([`npx/haluz.js`](npx/haluz.js)) downloads the binary for your platform (macOS arm64, Windows x64, Linux x64/arm64) from GitHub Releases, verifies its SHA-256, and caches it in `~/.cache/haluz` (`%LOCALAPPDATA%\haluz` on Windows). Every client start asks GitHub where `stable` points, so new releases arrive automatically, and haluz does not start without internet access. Only the launcher downloads; the haluz binary itself still has no network code and runs in its sandbox. On Windows, some clients need `"command": "cmd", "args": ["/c", "npx", ...]`.

### macOS (Homebrew)

```sh
brew tap PixCZ/tap
brew install PixCZ/tap/haluz
haluz-setup setup          # Register haluz in detected AI clients
```

Upgrade with `brew upgrade haluz`.

### Windows (Portable ZIP)

Download `haluz-<version>-x64.zip` from [GitHub Releases](https://github.com/PixCZ/haluz/releases), extract it anywhere, and double-click `haluz-setup.exe`. It copies `haluz.exe` to `%USERPROFILE%\.local\bin` and registers it in detected AI clients (same as `haluz-setup install`). `PATH` is not needed: clients get the absolute path.

If Windows shows "Windows protected your PC", click **More info → Run anyway**. SmartScreen is reputation-based: it warns about downloaded binaries that few users have run yet. Without a trusted code-signing certificate that reputation is tied to each release's exact file, so every new version starts from zero.

### Linux (static binaries, x64 & arm64)

Download `haluz-<version>-linux-x64.tar.gz` or `haluz-<version>-linux-arm64.tar.gz` from [GitHub Releases](https://github.com/PixCZ/haluz/releases), extract it, and run `./haluz-setup install`. The binaries are statically linked (musl), so they run on any distribution.

### From Source

```sh
cargo build --release --locked
./target/release/haluz-setup install                     # Copy haluz to ~/.local/bin & register AI clients
./target/release/haluz-setup setup                       # Register current haluz path without copying
./target/release/haluz-setup setup --target copilot      # Force-configure specific client(s) or group
./target/release/haluz-setup print-config opencode       # Print ready-to-paste config snippet
./target/release/haluz-setup uninstall                   # Remove haluz from AI clients & ~/.local/bin
```

Add `--dry-run` to `install`, `setup`, or `uninstall` to preview changes without touching disk.

Supported AI clients (auto-detected, or selectable via `--target`): **GitHub Copilot** (**VS Code**, **VS Code Insiders**, **Copilot CLI**, **JetBrains IDEs**, **Visual Studio**), **OpenCode** (`opencode.jsonc` / `opencode.json`), **Claude Code** (with `code_explore` auto-allow), **Claude Desktop**, **Cursor**, **Windsurf**, **Gemini CLI**, **Antigravity**, **Codex CLI**, **Zed**, **JetBrains Junie / Air**, and **Kiro**.

## Usage

### MCP Tool: `code_explore`

Query examples:
- `UserService.save` — only calls to `UserService.save` (and its interface/supertype/subtype hierarchy), filtering out `OrderService.save`, etc.
- `UserService.save(User)` — filters both definitions and call sites to the `(User)` overload.
- `UserRepository` — finds type definition, members, implementations, and usages (fields, params, locals) plus `Did you mean` suggestions if nothing matches.
- `UserService::save` or `UserService#save` — alternative qualifiers.
- `src/app/app.component.ts` or `schema.sql` — file outline (definitions, types, or component/event bindings in templates).
- `.btn-primary`, `#login-btn`, `<gov-button>`, `--surface-bg`, `sp_Blitz`, or `dbo.Orders` — CSS/SCSS selectors & tokens, HTML/Angular/Vue/Svelte components & hooks, and SQL/T-SQL tables, views, procedures, and `EXEC`/join references.
- `"Working outside of application context"` or `Connection refused` — exact literal fulltext search across source files and config/text files (`.json`, `.yaml`, `.toml`, `.xml`, `.md`, …), reporting enclosing functions where available.
- `UserController UserService save` — multi-term / natural query.

| Parameter        | Required | Default | Description                                                               |
| ---------------- | -------- | ------- | ------------------------------------------------------------------------- |
| `query`          | Yes      | —       | Symbol (`Type.method`), type, selector/tag, file path (outline), or text  |
| `path`           | No       | CWD     | Project root directory                                                    |
| `max_results`    | No       | `20`    | Maximum definitions and call sites returned (`1`–`200`)                   |
| `include_source` | No       | `true`  | Include line-numbered source code for matched definitions                 |

**Tip for lazy-loading MCP clients** (e.g. OpenCode Code Mode, Claude Code tool search): when a client hides MCP tool descriptions until searched, add a single pointer line to your global `AGENTS.md` / `CLAUDE.md` — no need to duplicate parameters, `haluz` provides its full schema on demand:

> For symbol definitions, references, call sites, and type hierarchies, use the `haluz` MCP server (`code_explore`) first before grep or reading files.

### Manual MCP Configuration

```json
{
  "mcpServers": {
    "haluz": {
      "command": "haluz",
      "args": ["mcp"]
    }
  }
}
```

Pass an explicit workspace root (`"args": ["mcp", "/path/to/repo"]`) to lock reads to that directory and reject any `path` outside it.

### CLI & JSON API

One-shot queries (compact plain text by default, or `--json` for structured output):

```sh
haluz --query "UserService.save(User)" --path /path/to/repo
haluz --query "UserService.save" --path . --no-source
haluz --query "UserService.save(User)" --path /path/to/repo --json
```

For scripts and apps running multiple queries, use the sandboxed NDJSON stdin/stdout worker (zero process-spawn overhead across queries, optionally locked to `<ROOT>`):

```sh
haluz json /path/to/repo
```

Send one JSON object per line on `stdin` (an optional `id` is echoed back):

```json
{"id": 1, "query": "UserService.save(User)", "max_results": 20, "include_source": false}
```

Response (single-line JSON on `stdout`):

```json
{"id": 1, "query": "UserService.save(User)", "symbol": "save", "total_defs": 1, "total_calls": 1, "filtered_out": 2, "types": [], "defs": [...], "calls": [...], "callees": [...]}
```

## Supported Languages (23)

| Language                          | Extensions                                   |
| --------------------------------- | -------------------------------------------- |
| **C**                             | `.c`, `.h`                                   |
| **C#**                            | `.cs`                                        |
| **C++**                           | `.cpp`, `.cc`, `.cxx`, `.hpp`, `.hh`, `.hxx` |
| **CSS / SCSS / Sass / Less**      | `.css`, `.scss`, `.sass`, `.less`            |
| **Dart**                          | `.dart`                                      |
| **Elixir**                        | `.ex`, `.exs`                                |
| **Go**                            | `.go`                                        |
| **HTML / Angular / Vue / Svelte** | `.html`, `.htm`, `.vue`, `.svelte`           |
| **Java**                          | `.java`                                      |
| **JavaScript / JSX**              | `.js`, `.jsx`, `.mjs`, `.cjs`                |
| **Kotlin**                        | `.kt`, `.kts`                                |
| **Lua**                           | `.lua`                                       |
| **Pascal / Delphi**               | `.pas`, `.pp`, `.dpr`, `.lpr`                |
| **PHP**                           | `.php`                                       |
| **Python**                        | `.py`, `.pyi`                                |
| **Ruby**                          | `.rb`                                        |
| **Rust**                          | `.rs`                                        |
| **SQL / T-SQL**                   | `.sql`, `.tsql`, `.psql`, `.ddl`, `.dml`     |
| **Scala**                         | `.scala`, `.sc`                              |
| **Swift**                         | `.swift`                                     |
| **TypeScript / TSX**              | `.ts`, `.tsx`, `.mts`, `.cts`                |
| **Visual Basic .NET**             | `.vb`                                        |
| **Zig**                           | `.zig`                                       |

## Security Model

### Architecture guarantees (all platforms)

- **Zero network dependencies**: no network or async-runtime crates in `Cargo.lock` (enforced in CI by `scripts/check.sh`).
- **Two separate binaries**: `haluz` (MCP server, CLI, and NDJSON worker) never needs to write to disk and ships with no installer or config-editing code compiled in. `haluz-setup` is a separate binary so only the installer holds write logic for `~/.local/bin` and AI client config files when you explicitly run it.

### OS kernel sandbox

| Binary        | macOS (`sandbox_init` / Seatbelt)                                                    | Linux (`prctl` + Landlock)                                            | Windows                                                                                                                     |
| ------------- | ------------------------------------------------------------------------------------ | --------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- |
| `haluz`       | No writes, no network, no `exec` (+ read-lock to `<ROOT>` in `mcp`/`json`)           | No writes, no `exec` (+ TCP bind/connect blocked on Landlock ABI v4+) | Low Integrity (blocks user/system writes), no `exec` (Job + mitigation), CFG/CET + best-effort DLL/dynamic-code mitigations |
| `haluz-setup` | No network, no `exec`; writes whitelisted to `~/.local/bin` & AI client config paths | Not implemented yet                                                   | Not implemented yet                                                                                                         |

Verify kernel enforcement on your machine at any time:

```sh
haluz sandbox-check
```

## Architecture

1. **Candidate Search (`src/search.rs`)**: Parallel ripgrep directory walk (`ignore::WalkBuilder`) + fast short-circuiting match (`grep_searcher::Searcher`) narrows a repository to candidate files in milliseconds.
2. **Language Layer (`src/lang/`)**: Each language implements `LanguageLayer` using its `tree-sitter-*` grammar to extract a normalized semantic IR (`src/ir.rs`: types, supertypes, fields, imports, symbols, locals, and call sites).
3. **Stateless Type & Overload Resolver (`src/resolve.rs`)**: Creates an ephemeral `QuerySession` per query (dropped immediately after), resolves receiver types, inferred locals, call chains, type hierarchies, and overload arguments, and formats compact plain text or structured JSON.

### Adding a New Language

1. Add the `tree-sitter-<lang>` crate to `Cargo.toml`.
2. Create `src/lang/<lang>.rs` implementing `LanguageLayer`.
3. Register the static layer in `ALL_LANGUAGES` inside `src/lang/mod.rs`.

## License

GPL-3.0-or-later — see [LICENSE](LICENSE).
