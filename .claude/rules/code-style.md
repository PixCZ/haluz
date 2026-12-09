# Code Style

## General

- Formatting is handled by `rustfmt` (`rustfmt.toml`: 100 columns, Unix LF, 2024 edition). Do not
  hand-format against `rustfmt`.
- Prefer `use` imports over repeated inline module paths; alias name collisions cleanly.
- Comments explain **why** (invariants, sandbox subtleties, safety), not **what**.
- Keep names aligned with current design; when replacing an implementation, remove stale fields,
  constants, and comments too.

## Rust & Lints

- Avoid `println!` / `eprintln!` in library code (`src/ir.rs`, `src/search.rs`, `src/lang/*`,
  `src/resolve.rs`, `src/sandbox.rs`). Reserve stdout for MCP JSON-RPC frames or CLI query output.
- Avoid panics outside tests. `[lints.clippy]` in `Cargo.toml` denies `unwrap_used`, `expect_used`,
  `panic`, `todo`, `unimplemented`, `clone_on_copy`, `needless_return`, `redundant_field_names`,
  `undocumented_unsafe_blocks`, and `disallowed_methods`.
- `clippy.toml` forbids `RefCell::borrow` and `RefCell::borrow_mut`.
- Prefer fixing lints directly. If an exception is truly required, use
  `#[expect(..., reason = "...")]` (or `#[allow]` only for `cfg`-specific cases with a comment).
- Every `unsafe` block requires a specific `// SAFETY:` comment documenting the upheld invariant.
- Keep `haluz` strictly read-only: installer/config-writing code belongs exclusively in
  `src/bin/haluz-setup/`.
