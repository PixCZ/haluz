# Testing

## Verification Gate

- Run `./scripts/check.sh` after code changes:
  1. Zero-network and supply-chain check of the sources and dependencies
     (`scripts/check-supply-chain.py`)
  2. `package.json` version equals `Cargo.toml`; npx launcher tests (skipped without `node`)
  3. `cargo fmt -- --check`
  4. `cargo clippy --all-targets -- -D warnings`
  5. `cargo test`, the spec coverage maps and their README table included
  6. Supply-chain probe of the built `haluz` and `haluz-setup`
  7. Local fixtures (`.claude/local/eval/gaps.py`), when present
- Run `cargo build --release --locked` when verifying optimized binary output (`target/release/haluz`
  and `target/release/haluz-setup`).
- Before every release, check dependency updates (`cargo update --dry-run --verbose` and
  `cargo audit`), update `Cargo.lock`/`Cargo.toml` where compatible, and verify with
  `./scripts/check.sh` and `cargo build --release --locked`.

## Rules & Isolation

- Never delete, weaken, or `#[ignore]` existing tests just to pass a check.
- Use `std::env::temp_dir()` with cleanup in tests; never read or mutate real user AI client
  configs (`~/.claude.json`, `~/.codex/config.toml`, etc.) or `~/.local/bin`.
- Bug fixes: include an integration or unit test covering the regression whenever practical.
