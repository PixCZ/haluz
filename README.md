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
- **Safe by construction**: strictly read-only, no network, and no exec, enforced fail-closed by the OS kernel sandbox across macOS, Linux, and Windows.

## Supported Languages (26)

Bash, C, C#, C++, CSS / SCSS / Sass / Less, Dart, Elixir, Go, HTML templates (Angular, Vue, Svelte), Java, JavaScript / JSX, Kotlin, Lua, Markdown (headings), Pascal / Delphi, PHP, Protobuf, Python, Ruby, Rust, SQL / T-SQL, Scala, Swift, TypeScript / TSX, Visual Basic .NET, and Zig.

SQL inside string literals (JDBC, `@Query`, Python, Go, TypeScript and more) counts as a reference: querying a table or view name also lists the code that selects from, inserts into, updates or deletes from it.

Configuration files (YAML, JSON, XML, TOML, `.properties`) are searched by key, so `server.port` finds its definition and `@Value("${server.port}")`, and `UserMapper.selectById` also finds its `<select id>` in the mapper XML.

<details>
<summary>File extensions</summary>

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
| **Bash**                          | `.sh`, `.bash`, `.zsh`                       |
| **Markdown**                      | `.md`, `.markdown`                           |
| **Protobuf**                      | `.proto`                                     |

</details>

## Install

Two ways, both register haluz in your AI clients for you:

- **[`npx`](#quick-setup-npx)** (any platform, updates itself): needs Node.js 18+ and `git`, and internet access whenever a client starts haluz.
- **[Binary + `haluz-setup`](#offline-install-binary)** (Homebrew, Windows zip, Linux tarball, source): works offline; update by installing a newer release.

### Quick setup (`npx`)

```sh
npx -y github:PixCZ/haluz#stable setup
```

This finds your AI clients and adds the [standard `npx` entry](#configure-a-client-by-hand) to each of them, then you restart the clients. Add `--target cursor,zed` to pick clients or `--dry-run` to preview. `npx -y github:PixCZ/haluz#stable print-config <client>` prints the snippet for one client.

Supported clients (auto-detected, or picked with `--target`): **GitHub Copilot** (**VS Code**, **VS Code Insiders**, **Copilot CLI**, **JetBrains IDEs**, **Visual Studio**), **OpenCode** (`opencode.jsonc` / `opencode.json`), **Claude Code** (with `code_explore` auto-allow), **Claude Desktop**, **Cursor**, **Windsurf**, **Gemini CLI**, **Antigravity**, **Codex CLI**, **Zed**, **JetBrains Junie / Air**, and **Kiro**.

### Configure a client by hand

Most clients accept this entry in their MCP config file:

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

On Windows, if a client fails to start `npx`, use `"command": "cmd", "args": ["/c", "npx", "-y", "github:PixCZ/haluz#stable", "mcp"]`. For an installed binary, set `"command"` to the absolute path of `haluz` (for example `~/.local/bin/haluz`) and `"args": ["mcp"]`.

<details>
<summary>Claude Code</summary>

```sh
claude mcp add --scope user haluz -- npx -y "github:PixCZ/haluz#stable" mcp
```

Without `--scope user`, Claude Code registers haluz only for the directory you ran the command in. The command only writes the config; haluz downloads itself when Claude Code next starts. Check with `claude mcp list`.

</details>

<details>
<summary>Claude Desktop</summary>

Add the standard config to `claude_desktop_config.json` (Settings → Developer → Edit Config):

- macOS: `~/Library/Application Support/Claude/claude_desktop_config.json`
- Windows: `%APPDATA%\Claude\claude_desktop_config.json`

Restart Claude Desktop. On macOS, apps started from the Dock do not see your shell's `PATH`, so an `npx` from Homebrew or nvm may not be found (`spawn npx ENOENT`). Then use the [Homebrew binary](#macos-homebrew) with `haluz-setup setup` instead.

</details>

<details>
<summary>Codex CLI</summary>

```sh
codex mcp add haluz -- npx -y "github:PixCZ/haluz#stable" mcp
```

Or add to `~/.codex/config.toml`:

```toml
[mcp_servers.haluz]
command = "npx"
args = ["-y", "github:PixCZ/haluz#stable", "mcp"]
```

</details>

<details>
<summary>OpenCode</summary>

```sh
opencode mcp add --global haluz -- npx -y "github:PixCZ/haluz#stable" mcp
```

This writes to `~/.config/opencode/opencode.json`:

```json
{
  "mcp": {
    "servers": {
      "haluz": {
        "type": "local",
        "command": ["npx", "-y", "github:PixCZ/haluz#stable", "mcp"]
      }
    }
  }
}
```

Check with `opencode mcp list`.

</details>

<details>
<summary>VS Code (GitHub Copilot)</summary>

```sh
code --add-mcp '{"name":"haluz","command":"npx","args":["-y","github:PixCZ/haluz#stable","mcp"]}'
```

Or run **MCP: Open User Configuration** and add to `mcp.json` (note `servers`, not `mcpServers`):

```json
{
  "servers": {
    "haluz": {
      "type": "stdio",
      "command": "npx",
      "args": ["-y", "github:PixCZ/haluz#stable", "mcp"]
    }
  }
}
```

VS Code Insiders: same, with `code-insiders`.

</details>

<details>
<summary>GitHub Copilot CLI</summary>

Add to `~/.copilot/mcp-config.json`:

```json
{
  "mcpServers": {
    "haluz": {
      "type": "stdio",
      "command": "npx",
      "args": ["-y", "github:PixCZ/haluz#stable", "mcp"],
      "tools": ["*"]
    }
  }
}
```

</details>

<details>
<summary>JetBrains IDEs (IntelliJ IDEA, PyCharm, Rider, …)</summary>

**GitHub Copilot plugin**: add the `servers` block from the VS Code section to `mcp.json` (Copilot Chat → Agent mode → tools icon → **Add more tools…** opens it):

- macOS/Linux: `~/.config/github-copilot/intellij/mcp.json`
- Windows: `%LOCALAPPDATA%\github-copilot\intellij\mcp.json`

**Junie**: add the standard config to `~/.junie/mcp/mcp.json`.

**JetBrains AI Assistant**: Settings → Tools → AI Assistant → Model Context Protocol (MCP) → **Add**, choose JSON, and paste the standard config.

</details>

<details>
<summary>Visual Studio (Windows)</summary>

Add the `servers` block from the VS Code section to `%USERPROFILE%\.mcp.json`.

</details>

<details>
<summary>Cursor</summary>

Add the standard config to `~/.cursor/mcp.json` (Settings → MCP → **Add new global MCP server**).

</details>

<details>
<summary>Windsurf</summary>

Add the standard config to `~/.codeium/windsurf/mcp_config.json`.

</details>

<details>
<summary>Gemini CLI</summary>

Add the standard config to `~/.gemini/settings.json`.

</details>

<details>
<summary>Antigravity</summary>

Add the standard config to `~/.gemini/config/mcp_config.json`. Check it in the Agent panel under **…** (Additional Options) → **MCP Servers**, which lists active servers and their tools.

</details>

<details>
<summary>Zed</summary>

Add to `~/.config/zed/settings.json`:

```json
{
  "context_servers": {
    "haluz": {
      "command": {
        "path": "npx",
        "args": ["-y", "github:PixCZ/haluz#stable", "mcp"]
      }
    }
  }
}
```

</details>

<details>
<summary>Kiro</summary>

Add the standard config to `~/.kiro/settings/mcp.json`.

</details>

<details>
<summary>Other clients</summary>

Any MCP client that can start a local (stdio) server works: command `npx`, arguments `-y github:PixCZ/haluz#stable mcp`. `npx -y github:PixCZ/haluz#stable print-config <client>` prints a ready-to-paste snippet for the clients above.

</details>

### How the `npx` launcher works

Nothing is published to the npm registry: `npx` runs the launcher ([`npx/haluz.js`](npx/haluz.js)) straight from this GitHub repository at the `stable` tag, which the release workflow moves only once every asset of a new release is online. On first start the launcher downloads the binary for your platform (macOS x64/arm64, Windows x64/arm64, Linux x64/arm64) from GitHub Releases, verifies its SHA-256, and caches it in `~/.cache/haluz` (`%LOCALAPPDATA%\haluz` on Windows). Every client start asks GitHub where `stable` points, so new releases arrive automatically, and haluz does not start without internet access. Only the launcher downloads; the haluz binary itself has no network code and runs in its sandbox.

### Offline install (binary)

#### macOS (Homebrew)

```sh
brew tap PixCZ/tap
brew install PixCZ/tap/haluz
haluz-setup setup          # Register haluz in detected AI clients
```

Upgrade with `brew upgrade haluz`.

#### Windows (Portable ZIP)

Download `haluz-<version>-x64.zip` (`-arm64.zip` on ARM PCs) from [GitHub Releases](https://github.com/PixCZ/haluz/releases), extract it anywhere, and double-click `haluz-setup.exe`. It copies `haluz.exe` to `%USERPROFILE%\.local\bin` and registers it in detected AI clients (same as `haluz-setup install`). `PATH` is not needed: clients get the absolute path.

If Windows shows "Windows protected your PC", click **More info → Run anyway**. SmartScreen is reputation-based: it warns about downloaded binaries that few users have run yet. Without a trusted code-signing certificate that reputation is tied to each release's exact file, so every new version starts from zero.

#### Linux (static binaries, x64 & arm64)

Download `haluz-<version>-linux-x64.tar.gz` or `haluz-<version>-linux-arm64.tar.gz` from [GitHub Releases](https://github.com/PixCZ/haluz/releases), extract it, and run `./haluz-setup install`. The binaries are statically linked (musl), so they run on any distribution.

#### From Source

```sh
cargo build --release --locked
./target/release/haluz-setup install                     # Copy haluz to ~/.local/bin & register AI clients
./target/release/haluz-setup setup                       # Register current haluz path without copying
./target/release/haluz-setup setup --target copilot      # Force-configure specific client(s) or group
./target/release/haluz-setup setup --npx                 # Register the self-updating npx launcher instead
./target/release/haluz-setup print-config opencode       # Print ready-to-paste config snippet
./target/release/haluz-setup uninstall                   # Remove haluz from AI clients & ~/.local/bin
```

Add `--dry-run` to `install`, `setup`, or `uninstall` to preview changes without touching disk.

### Uninstall

- `npx` setup: `npx -y github:PixCZ/haluz#stable uninstall` (or remove the entry by hand), then delete the cache directory (`~/.cache/haluz`, `%LOCALAPPDATA%\haluz` on Windows).
- Binary: `haluz-setup uninstall` removes haluz from AI clients and `~/.local/bin`; with Homebrew, then `brew uninstall haluz`.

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
- `UserController UserService save` — up to six names in one call, each answered.
- `src/app.go App.run App.stop` — only those names, looked up in that file.
- `UserServ` — no exact match: `Did you mean` names, or the results for the only name starting with it.

| Parameter        | Required | Default | Description                                                               |
| ---------------- | -------- | ------- | ------------------------------------------------------------------------- |
| `query`          | Yes      | —       | Symbol (`Type.method`), type, selector/tag, file path (outline), or text  |
| `path`           | No       | CWD     | Project root directory                                                    |
| `max_results`    | No       | `20`    | Maximum definitions and call sites (`1`–`200`); outlines list up to 200   |
| `include_source` | No       | `true`  | Include line-numbered source code for matched definitions                 |

**Tip for lazy-loading MCP clients** (e.g. OpenCode Code Mode, Claude Code tool search): when a client hides MCP tool descriptions until searched, add a single pointer line to your global `AGENTS.md` / `CLAUDE.md` — no need to duplicate parameters, `haluz` provides its full schema on demand:

> For symbol definitions, references, call sites, and type hierarchies, use the `haluz` MCP server (`code_explore`) first before grep or reading files.

### Locking haluz to one workspace

Append a workspace root after `mcp` (`"args": ["-y", "github:PixCZ/haluz#stable", "mcp", "/path/to/repo"]`, or `["mcp", "/path/to/repo"]` for an installed binary) to lock reads to that directory and reject any `path` outside it.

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

## Security Model

I come from a corporate environment myself and know how critical protecting proprietary source code is — even against a compromised dependency or build update. That is why `haluz` goes out of its way to defend both build time and runtime: zero network crates, supply-chain and compiled-binary scans in CI, OS kernel sandboxes on macOS, Linux, and Windows, binary hardening flags, and runtime syscall/firewall audits.

### Architecture guarantees (all platforms)

- **Supply-chain protection for your source code**: protecting company code even against a compromised dependency or build update is a top priority. `Cargo.lock` contains zero network or async-runtime crates, enforced in CI by [`scripts/check-supply-chain.py`](scripts/check-supply-chain.py): allowlisted `proc-macro` and `build.rs` crates, pre-`main` static-constructor and dependency source scans, strict Windows PE DLL allowlist, PE hardening flags (`CFG`, `ASLR`, `DEP`, `CET`), ASCII/UTF-16LE binary string scan (including static Linux builds), Mach-O/ELF symbol verification, and runtime `strace` / Windows WFP event-log tracing.
- **Two separate binaries**: `haluz` (MCP server, CLI, and NDJSON worker) never needs to write to disk and ships with no installer or config-editing code compiled in. `haluz-setup` is a separate binary so only the installer holds write logic for `~/.local/bin` and AI client config files when you explicitly run it.

### OS kernel sandbox

| Binary        | macOS (`sandbox_init` / Seatbelt)                                                    | Linux (`prctl` + Landlock)                                                                     | Windows (AppContainer + Mitigations)                                                                                          |
| ------------- | ------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------- |
| `haluz`       | No writes, no network, no `exec` (+ read-lock to `<ROOT>` in `mcp`/`json`)           | No writes, no `exec` (+ TCP bind/connect blocked on Landlock ABI v4+)                          | 0-capability AppContainer worker (no host writes, no network via WFP/BFE, no direct disk, no `exec`) + Low-IL broker          |
| `haluz-setup` | No network, no `exec`; writes whitelisted to `~/.local/bin` & AI client config paths | No `exec`, no TCP (ABI v4+); writes confined to `$HOME` / `$XDG_CONFIG_HOME` / `$COPILOT_HOME` | Zero network imports (`--no-net-binary`), PE hardening (`CFG`/`CET`), dynamic-code / extension-point / signed-DLL mitigations |

Verify kernel enforcement on your machine at any time:

```sh
haluz sandbox-check
```

On Windows, `haluz.exe` automatically re-execs itself inside a 0-capability AppContainer (requiring `ALL APPLICATION PACKAGES` read+execute permission on `haluz.exe`, which `haluz-setup` and `npx` set automatically; for a portable ZIP, run `icacls haluz.exe /grant *S-1-15-2-1:RX` if prompted). For extra defense in depth, you can also block outbound connections on `haluz.exe` in Windows Firewall from an elevated PowerShell prompt:

```powershell
New-NetFirewallRule -DisplayName "haluz no-net" -Direction Outbound -Program "$env:LOCALAPPDATA\haluz\haluz.exe" -Action Block
```

## License

GPL-3.0-or-later — see [LICENSE](LICENSE).
