# haluz

**Your SSD is faster than a graph database.**

**haluz** (`/ˈha.luz/`, *"ha-looz"*) — Czech for *a tree branch* (Tree-sitter ASTs) and slang for *a wild stroke of luck* — gives AI coding agents CodeGraph-level code intelligence across 20 languages with **zero index, zero SQLite, and zero background daemon**.

## Why haluz?

Persistent code indexers and graph databases sound faster on paper, yet in practice **parallel on-demand disk scanning with ripgrep + parsing only the narrowed candidate files with Tree-sitter is often much faster than any graph database**:

- **Zero index, zero staleness**: no initial indexing wait, no `.codegraph/` clutter, no SQLite lock contention, and no background daemon — always 100% up to date immediately after edits or `git checkout`.
- **Semantic precision without raw-grep noise**: resolves receiver types, local type inference (`var`, `:=`, `let`, `const`), return types across files, import aliases, interfaces/traits/inheritance, and method overloads instead of drowning agents in false-positive text matches.
- **One compact MCP tool (`code_explore`)**: returns focused definitions and verified call sites in a single round-trip, keeping subagent prompts and token usage minimal — all running fail-closed inside an OS kernel sandbox.

## Supported Languages (20)

- **Java** (`.java`)
- **TypeScript / TSX** (`.ts`, `.tsx`, `.mts`, `.cts`)
- **JavaScript / JSX** (`.js`, `.jsx`, `.mjs`, `.cjs`)
- **C#** (`.cs`)
- **Rust** (`.rs`)
- **Go** (`.go`)
- **C** (`.c`, `.h`)
- **C++** (`.cpp`, `.cc`, `.cxx`, `.hpp`, `.hh`, `.hxx`)
- **Python** (`.py`, `.pyi`)
- **PHP** (`.php`)
- **Kotlin** (`.kt`, `.kts`)
- **Scala** (`.scala`, `.sc`)
- **Pascal / Delphi** (`.pas`, `.pp`, `.dpr`, `.lpr`)
- **Visual Basic .NET** (`.vb`)
- **Ruby** (`.rb`)
- **Swift** (`.swift`)
- **Dart** (`.dart`)
- **Lua** (`.lua`)
- **Elixir** (`.ex`, `.exs`)
- **Zig** (`.zig`)

## Install

### macOS (Homebrew)

```sh
brew tap PixCZ/tap
brew install PixCZ/tap/haluz
haluz-setup setup
```

Upgrade with `brew upgrade haluz`.

### Windows (Portable ZIP)

Download `haluz-<version>-x64.zip` from [GitHub Releases](https://github.com/PixCZ/haluz/releases), extract `haluz.exe` and `haluz-setup.exe` to a folder on `PATH`, and run `haluz-setup setup`.

### From Source

Builds two separate binaries:
- `target/release/haluz` — strictly read-only MCP server & CLI (zero installer/write code compiled in)
- `target/release/haluz-setup` — sandboxed installer/uninstaller (no-network, no-exec, write-whitelisted only to `~/.local/bin` & AI client configs)

```sh
cargo build --release --locked
./target/release/haluz-setup install          # Copies haluz to ~/.local/bin/haluz & registers in all detected AI clients
./target/release/haluz-setup setup            # Registers sibling/specified haluz path in detected AI clients without copying
./target/release/haluz-setup uninstall        # Removes haluz from AI clients and deletes ~/.local/bin/haluz
```

Add `--dry-run` to `install`, `setup`, or `uninstall` to preview changes without touching disk.

Supported auto-detected AI clients: **Claude Code**, **Claude Desktop**, **Cursor**, **Windsurf**, **Gemini CLI**, **Antigravity**, **OpenCode**, **Codex CLI**, and **Zed**.

## Security Model

`haluz` runs **fail-closed inside an OS kernel sandbox** with zero network crates in `Cargo.lock` and zero file-writing code in the `haluz` binary:

- **macOS (`sandbox_init` / Seatbelt)**: denies all disk writes (`file-write*`), all network access (`network*`), and all child process execution (`process-exec*`). Passing `haluz mcp <ROOT>` also restricts file data reads to `<ROOT>` + OS runtime libraries and rejects any `path` outside `<ROOT>`.
- **Linux (`prctl` + Landlock)**: locks down filesystem access to read-only and blocks TCP bind/connect where supported by the kernel.
- **Separate `haluz-setup` binary**: even the installer runs under a no-network, no-exec kernel sandbox that whitelists writes only to `~/.local/bin` and AI client config paths.
- Verify enforcement on your machine at any time:

```sh
haluz sandbox-check
```

## Manual MCP Configuration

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

### Tool: `code_explore`

Parameters:
- `query` *(required)*: Symbol or natural query, e.g.:
  - `UserService.save` — only calls to `UserService.save` (and its interface/supertype/subtype hierarchy), filtering out `OrderService.save`, etc.
  - `UserService.save(User)` — filters both definitions and call sites to the `(User)` overload.
  - `UserService::save` or `UserService#save` — alternative qualifiers.
  - `UserController UserService save` — multi-term / natural query.
- `path` *(optional)*: Project root directory (defaults to current working directory).
- `max_results` *(optional, default `20`)*: Max definitions/calls returned.
- `include_source` *(optional, default `true`)*: Include line-numbered source code for matched definitions.

## CLI Usage

```sh
haluz --query "UserService.save(User)" --path /path/to/repo
haluz --query "QuerySession.explore_symbol" --path . --no-source
haluz --query "UserService.save(User)" --path /path/to/repo --json
```

## JSON API (for Apps & Scripts)

For non-MCP integrations, `haluz` provides a structured JSON output flag and a sandboxed NDJSON stdin/stdout stream (same read-only, no-network, no-exec sandbox as MCP mode):

- **One-shot CLI JSON:**
  ```sh
  haluz --query "UserService.save(User)" --path /path/to/repo --json
  ```
- **NDJSON worker stream (zero process-spawn overhead across queries, optionally locked to `<ROOT>`):**
  ```sh
  haluz json /path/to/repo
  ```
  Send one JSON object per line on `stdin` (optional `id` is echoed back):
  ```json
  {"id": 1, "query": "UserService.save(User)", "max_results": 20, "include_source": false}
  ```
  Response (single-line JSON on `stdout`):
  ```json
  {"id": 1, "query": "UserService.save(User)", "symbol": "save", "total_defs": 1, "total_calls": 1, "filtered_out": 2, "types": [], "defs": [...], "calls": [...], "callees": [...]}
  ```

## Architecture

1. **Candidate Search (`src/search.rs`)**: Parallel ripgrep directory walk (`ignore::WalkBuilder`) + fast short-circuiting match (`grep_searcher::Searcher`) filters a large repo down to candidate files in milliseconds.
2. **Language Layer (`src/lang/`)**: Each language implements `LanguageLayer` using its `tree-sitter-*` grammar to extract a normalized semantic IR (`src/ir.rs`: types, supertypes, fields, imports, symbols, locals, and call sites).
3. **Stateless Type & Overload Resolver (`src/resolve.rs`)**: Creates an ephemeral `QuerySession` per query (dropped immediately after), resolves receiver types, inferred locals, call chains, type hierarchies, and overload arguments, and formats a compact plain-text response.

## Adding a New Language

1. Add the `tree-sitter-<lang>` crate to `Cargo.toml`.
2. Create `src/lang/<lang>.rs` implementing `LanguageLayer`.
3. Register the static layer in `ALL_LANGUAGES` inside `src/lang/mod.rs`.

## License

GPL-3.0-or-later — see [LICENSE](LICENSE).
