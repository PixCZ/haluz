# AGENTS.md

Guide for coding agents working in this repository (`haluz`).
`CLAUDE.md` imports this file; detailed rules live in `.claude/rules/code-style.md` and
`.claude/rules/testing.md`.

## Project

**haluz** is a stateless, CodeGraph-style **Model Context Protocol (MCP)** server in pure Rust: one
binary with nothing to install beside it, powered internally by **ripgrep** (`ignore`,
`grep-searcher`, `grep-regex`) and **Tree-sitter** ASTs (and custom VB.NET and SQL scanners) across
26 languages, plus key lookup in YAML, JSON, XML, TOML and `.properties` files.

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

| Path                   | Purpose                                                                                |
| ---------------------- | -------------------------------------------------------------------------------------- |
| `src/main.rs`          | CLI & MCP stdio entrypoint (`mcp`, `--query`, `impact`, `sandbox-check`)               |
| `src/search.rs`        | Parallel ripgrep walk (`ignore`) + short-circuit matcher (`grep-searcher`)             |
| `src/vfs.rs`           | Capped file reads, UNC / device path checks, Windows read-only broker                  |
| `src/ir.rs`            | Normalized semantic IR (types, supertypes, fields, imports, symbols, calls)            |
| `src/lang/`            | `LanguageLayer` table; Tree-sitter, `vb.rs`, `sql_scan.rs`; `config.rs` = config keys  |
| `src/resolve.rs`       | Ephemeral `QuerySession`; entry points in `resolve/entry.rs`                           |
| `src/resolve/`         | Symbols, hierarchy, callers (`calls.rs`), typing (`infer.rs`), output (`format.rs`)    |
| `src/resolve/rules/`   | Receiver-typing rules: see "Which code types a call"                                   |
| `src/impact.rs`        | Blast-radius analysis (transitive callers, tests); steps in `src/impact/`              |
| `src/sandbox.rs`       | macOS Seatbelt & Linux Landlock sandboxes + `run_sandbox_self_check`                   |
| `src/bin/haluz-setup/` | Separate installer binary (`install`, `setup`, `uninstall`)                            |
| `tests/`               | `integration.rs`, `matrix.rs` (`GAPS`), `coverage.rs` (spec maps), `impact_changes.rs` |
| `scripts/`             | `check.sh` (gate), `prune-target.sh`; releasing: `packaging/RELEASING.md`              |

### Which code types a call

Paths are under `src/resolve/`. The switch is `typed_by_rules` in `src/ir.rs`; `rules/facts.rs`
builds the input of `solve.rs` and `terms.rs`. `kotlin.rs`, `ruby.rs`, `vb.rs`, `sql.rs` and
`java_types.rs` hold what only that language needs; `rules/cxx.rs` and `rules/go.rs` also hold
helpers other languages use.

| Languages                 | Callers                                       | Other types (callees, arguments) |
| ------------------------- | --------------------------------------------- | -------------------------------- |
| Rust, Go, C++, Java, Dart | `rules/solve.rs`                              | `rules/solve.rs`                 |
| C#                        | `rules/solve.rs`, types from `rules/terms.rs` | `rules/terms.rs`                 |
| TypeScript, JavaScript    | `rules/ts.rs`, `rules/ts/`                    | `rules/ts.rs`, `rules/ts/`       |
| C and all others          | `calls.rs`                                    | `infer.rs`                       |

## What Is Worth Changing

- A change must give the MCP client a better answer: fewer silent misses, fewer wrong `exact`,
  fewer follow-up `Read`s, no crash, less waiting. Saving lines alone is no reason for a rewrite.
- Admit what is unknown instead of guessing: a receiver of unknown type is counted in the header,
  a skipped file or unread template gets a note. `exact` stays strict.
- Types from installed packages are out of scope: haluz reads the repository only.
- Put a language's special case in its extractor or a general IR field first; branch on a language
  in `rules/solve.rs` only when neither can express it.
- Ask the owner before moving a language to another typing engine, replacing `datafrog` or
  rewriting the extractors.

## Working Mode: Write Less Code

Follow Ponytail minimalism:

- Map every call site before editing; choose the smallest complete solution using stdlib and
  existing dependencies first. Never add a crate without a clear gap stdlib cannot cover.
- Fix bugs once at the root in shared code rather than duplicating logic or adding special cases.
- Clean-room & honesty: never invent unverified behavior or numbers, and never report an unrun
  check as passing.
- `unsafe` belongs strictly in OS sandbox FFI boundaries (`src/sandbox.rs`), and every `unsafe`
  block must carry an accurate `// SAFETY:` comment.
- Navigate with haluz itself, before grep/sed/Read: `mcp__haluz__code_explore`, or
  `target/release/haluz -q 'Type.method' --path . --no-source`. Say so in every subagent brief; a
  diff is checked with `impact diff:FILE`.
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
- Full verification gate: `./scripts/check.sh` (steps in `.claude/rules/testing.md`)
- Release binaries: `cargo build --release --locked` (`target/release/haluz`,
  `target/release/haluz-setup`)
- Sandbox self-check: `./target/release/haluz sandbox-check`
- Prune stale build cache: `./scripts/prune-target.sh` (`--dry-run` to preview; keeps active debug/release caches warm); `check.sh` runs it with `--auto`,
  which also removes Cargo targets under `.claude/tmp/` unused for a day
- Markdown tables: pad cells with spaces so columns align in plain text.
- Extractor/resolver fixes: add a `Case` to `GAPS` in `tests/matrix.rs` (`Def`/`Has`/`Not`
  checks on query output) and confirm it fails without the fix.
- Spec coverage: `tests/coverage/<lang>/cells.json` records each answer in `got`; when an answer
  changes on purpose, update `got` and the README table. A new gap needs a reason.
- Quality measurement (optional, local, not committed): a SCIP-index and text-oracle harness
  scores defs and call recall/precision per language on pinned public repos; scripts and the
  devlog live in `.claude/local/` (git-excluded), clones and indexes in `.claude/tmp/scip-eval/`.
  Treat indexer artifacts (macro-expanded refs, dynamic dispatch, generic calls) as noise, not bugs.

## Git & Releases

- **Git & GitHub auth hygiene**: before committing or pushing in either `haluz` or `homebrew-tap`,
  verify `gh api user --jq '.login'` returns `PixCZ` and that repo-local git config (`user.name`,
  personal `user.email`, `user.useConfigOnly = true`, and repo-local `credential.helper` cleared
  then set to `!/opt/homebrew/bin/gh auth git-credential`) is active rather than inherited global
  config or keychain entries. Never embed email addresses in source, docs, or formulas.

Repos, tag workflow and the release checklist: `packaging/RELEASING.md`.
