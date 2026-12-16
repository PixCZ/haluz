# AGENTS.md

Guide for coding agents working in this repository (`haluz`).
`CLAUDE.md` imports this file; detailed rules live in `.claude/rules/code-style.md` and
`.claude/rules/testing.md`.

## Project

**haluz** is a stateless, zero-dependency, CodeGraph-style **Model Context Protocol (MCP)** server
in pure Rust powered internally by **ripgrep** (`ignore`, `grep-searcher`, `grep-regex`) and
**Tree-sitter** ASTs (and a custom VB.NET extractor) across 26 languages, plus key lookup in
YAML, JSON, XML, TOML and `.properties` files.

What users see lives in `README.md`.

Core invariants:

- **Stateless per query**: no `.codegraph/` index, no SQLite, no background daemon. Every query
  builds an ephemeral `QuerySession` and drops it on completion.
- **Zero network/telemetry**: zero network or async-runtime crates in `Cargo.lock`.
  `src/sandbox.rs` is the sole place referencing `std::net` (strictly for `run_sandbox_self_check`
  probing that the kernel denies sockets). The distribution-only npx launcher (`npx/haluz.js`) is
  not part of the crate; it downloads release binaries and must stay the only networked piece.
- **OS kernel sandbox, best effort when serving**: if it cannot be entered (kernel without Landlock,
  AppContainer refused), `haluz` warns on stderr and keeps running; `sandbox-check` stays strict.
  - `haluz`: strictly read-only, no-network, no-exec (`sandbox_init` / Seatbelt on macOS,
    `prctl` + Landlock on Linux) with zero file-writing or installer code compiled in. On Windows
    it re-execs into a 0-capability AppContainer worker (no host writes, no network via WFP/BFE, no
    direct disk, no `exec`, Job + `SetProcessMitigationPolicy`) served by an Untrusted-IL pure-`std`
    read-only pipe broker that blocks UNC/SMB and device paths.
  - `haluz-setup`: separate binary with zero network imports verified in CI (`--no-net-binary`).
    Enters a write-whitelisted sandbox on macOS (Seatbelt no-network, no-exec) and Linux (`prctl`
    + Landlock no-exec, no TCP on ABI v4+, writes confined to `$HOME` / `$XDG_CONFIG_HOME` /
    `$COPILOT_HOME`), and applies `SetProcessMitigationPolicy` hardening on Windows.
- **Single compact MCP tool (`code_explore`)**: keeps subagent prompts and token usage minimal.
- **No panics in production paths**: `[lints.clippy]` in `Cargo.toml` denies `unwrap_used`,
  `expect_used`, `panic`, `todo`, `unimplemented`, `undocumented_unsafe_blocks`, and
  `disallowed_methods`.

## Structure

| Path                             | Purpose                                                                           |
| -------------------------------- | --------------------------------------------------------------------------------- |
| `src/main.rs`                    | `haluz` CLI & MCP stdio entrypoint (`mcp`, `--query`, `impact`, `sandbox-check`)  |
| `src/lib.rs`                     | Crate module exports                                                              |
| `src/search.rs`                  | Parallel ripgrep walk (`ignore`) + short-circuit matcher (`grep-searcher`)        |
| `src/ir.rs`                      | Normalized semantic IR (types, supertypes, fields, imports, symbols, calls)       |
| `src/lang/`                      | `LanguageLayer` implementations across 26 languages (Tree-sitter + VB.NET)        |
| `src/lang/config.rs`             | YAML, JSON, XML, TOML, `.properties`: keys as defs, queried on demand             |
| `src/resolve.rs`                 | Ephemeral `QuerySession`, type/overload/hierarchy resolver, compact output        |
| `src/impact.rs`                  | Optional blast-radius analysis (transitive callers, diff/line mapping, tests)     |
| `src/sandbox.rs`                 | macOS Seatbelt & Linux Landlock sandboxes + `run_sandbox_self_check`              |
| `src/bin/haluz-setup/`           | Separate `haluz-setup` installer (`install`, `setup`, `uninstall`)                |
| `tests/integration.rs`           | End-to-end language, MCP stdio, sandbox, and installer integration tests          |
| `scripts/check.sh`               | Verification gate (`cargo fmt --check`, `clippy -D warnings`, `cargo test`)       |
| `scripts/prune-target.sh`        | Prunes superseded `target/` artifacts while keeping active caches warm            |
| `package.json`, `npx/haluz.js`   | Distribution-only npx launcher from GitHub (never published to npm)               |
| `scripts/create-dev-cert.sh`     | One-time self-signed `"haluz Dev"` `.p12` generator for release signing           |
| `packaging/homebrew/haluz.rb`    | Source-build Homebrew formula (`PixCZ/homebrew-tap`)                              |
| `packaging/winget/PixCZ.Haluz/`  | Portable winget manifest drafts (`PixCZ.Haluz`)                                   |
| `packaging/release-notes/`       | User-facing notes per tag (`vX.Y.Z.md`), placed on the GitHub Release             |
| `.github/workflows/`             | CI (`check.sh` + release build), Audit (`cargo audit`), and Release               |
| `.claude/rules/`                 | Style and testing rules                                                           |
| `.claude/agents/cmd-runner.md`   | Subagent instructions for long build/test/audit command runs                      |

## Working Mode: Write Less Code

Follow Ponytail minimalism:

- Map every call site before editing; choose the smallest complete solution using stdlib and
  existing dependencies first. Never add a crate without a clear gap stdlib cannot cover.
- Fix bugs once at the root in shared code rather than duplicating logic or adding special cases.
- Clean-room & honesty: never invent unverified behavior or numbers, and never report an unrun
  check as passing.
- `unsafe` belongs strictly in OS sandbox FFI boundaries (`src/sandbox.rs`), and every `unsafe`
  block must carry an accurate `// SAFETY:` comment.
- Navigate this repo with haluz itself before grep/sed/Read: `mcp__haluz__code_explore`, or
  `target/release/haluz -q 'Type.method' --path . --no-source` (also in subagent briefs). It is
  the cheapest lookup and dogfoods the tool.
- Mechanical multi-site edits (add an argument to every caller, rename, swap a pattern): use
  ast-grep, `sg run -l rust -p 'f($$$A)' -r 'f($$$A, None)'` (preview the diff, then `-U`), not
  sed or pasted patches. Logic changes stay with normal edits; macro bodies are token trees and
  do not match structurally.
- MCP-facing text (`instructions`, tool and parameter descriptions in `src/main.rs`) is paid in
  context by every agent and subagent that loads haluz, whether it calls the tool or not. Keep it
  as short as it can be while still naming every query form an agent needs; say each thing once
  (not in both `instructions` and the description, nor restating schema `default`s), and compare
  its size before and after a change.
- Parse fallbacks: when a grammar misparses valid code, reparse a byte-for-byte patched copy
  (same length, so spans still slice the original) and keep it only if it is no worse; see
  `ts_generic_line_fallback`, `export_macro_fallback`, `c_header_fallback` in `src/lang/mod.rs`.

## Dev Loop & Checks

- Quick compile check: `cargo check`
- Full verification gate: `./scripts/check.sh` (`cargo fmt -- --check`,
  `cargo clippy --all-targets -- -D warnings`, `cargo test`)
- Release binaries: `cargo build --release --locked` (`target/release/haluz`,
  `target/release/haluz-setup`)
- Sandbox self-check: `./target/release/haluz sandbox-check`
- Prune stale build cache: `./scripts/prune-target.sh` (`--dry-run` to preview; keeps active debug/release caches warm)
- Never touch real user configs (`~/.claude.json`, `~/.codex`, etc.) in tests; use isolated temp
  directories.
- Markdown tables: pad cells with spaces so columns align in plain text.
- Extractor/resolver fixes: add a `Case` to `GAPS` in `tests/matrix.rs` (`Def`/`Has`/`Not`
  checks on query output) and confirm it fails without the fix.
- Quality measurement (optional, local, not committed): a SCIP-index and text-oracle harness
  scores defs and call recall/precision per language on pinned public repos; scripts and the
  devlog live in `.claude/local/` (git-excluded), clones and indexes in `.claude/tmp/scip-eval/`.
  Treat indexer artifacts (macro-expanded refs, dynamic dispatch, generic calls) as noise, not bugs.

## Release & Distribution

- **GitHub repositories (owner `PixCZ`, license `GPL-3.0-or-later`)**:
  - Main repo: `https://github.com/PixCZ/haluz` (`main` branch, annotated tags `vX.Y.Z`, GitHub
    Releases).
  - Homebrew tap repo: `https://github.com/PixCZ/homebrew-tap` (`Formula/haluz.rb`, installable via
    `brew install PixCZ/tap/haluz`).
- **Git & GitHub auth hygiene**: before committing or pushing in either `haluz` or `homebrew-tap`,
  verify `gh api user --jq '.login'` returns `PixCZ` and that repo-local git config (`user.name`,
  personal `user.email`, `user.useConfigOnly = true`, and repo-local `credential.helper` cleared
  then set to `!/opt/homebrew/bin/gh auth git-credential`) is active rather than inherited global
  config or keychain entries. Never embed email addresses in source, docs, or formulas.
- **Release checklist**:
  1. Check crate updates (`cargo update --dry-run --verbose` and `cargo audit`), apply
     compatible/supported updates, and bump `version` in `Cargo.toml` and `package.json`.
  2. Verify with `./scripts/check.sh` and `cargo build --release --locked`.
  3. Write `packaging/release-notes/vX.Y.Z.md` (committed before tagging) with user-facing
     highlights.
  4. Commit on `main`, create annotated tag `vX.Y.Z`, and push `main` + `vX.Y.Z` to `PixCZ/haluz`.
     The tag triggers `.github/workflows/release.yml`: it builds the CycloneDX SBOM, the verified
     Apple Silicon Homebrew bottle, the signed Windows portable zips `haluz-X.Y.Z-x64.zip` and `-arm64.zip`, static
     (musl) Linux x64/arm64 tarballs, and the gzipped per-platform binaries (macOS x64/arm64,
     Windows x64/arm64, Linux x64/arm64) the npx launcher downloads, with SLSA provenance. A final `publish` job then creates the GitHub Release with all
     assets at once, moves the `stable` tag (followed by `npx github:PixCZ/haluz#stable`), and pushes
     the formula to `PixCZ/homebrew-tap` (requires `TAP_TOKEN` secret). Never move `stable` by hand.
     Code signing on macOS and Windows uses optional `SIGNING_CERT_P12` and
     `SIGNING_CERT_PASSWORD` secrets (created once via `scripts/create-dev-cert.sh`).
  5. Run `./scripts/prune-target.sh` after pushing the release to remove superseded build
     artifacts while keeping the active debug and release caches warm.
