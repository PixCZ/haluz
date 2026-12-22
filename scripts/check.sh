#!/usr/bin/env bash
set -euo pipefail

# Enforce zero-network and supply-chain invariants for haluz's sources and dependency tree.
python3 scripts/check-supply-chain.py --self-test --deps

# package.json exists only for `npx github:PixCZ/haluz#stable`; its launcher downloads the
# release asset named after this version, so it must match the crate.
cargo_ver=$(sed -n 's/^version = "\(.*\)"/\1/p' Cargo.toml | head -1)
if ! grep -q "\"version\": \"$cargo_ver\"" package.json; then
    echo "ERROR: package.json version must equal Cargo.toml version ($cargo_ver)" >&2
    exit 1
fi
if command -v node >/dev/null; then
    node --check npx/haluz.js
    node --test npx/haluz.test.js
else
    echo "WARNING: node not found; skipping npx launcher checks" >&2
fi

cargo fmt -- --check
cargo clippy --all-targets -- -D warnings
cargo test
python3 scripts/check-supply-chain.py --probe-binary target/debug/haluz --no-net-binary target/debug/haluz-setup

# Per-construct fixtures kept outside git (`.claude/local`): run them when present, against the
# debug binary `cargo test` just built.
if [ -f .claude/local/eval/gaps.py ]; then
    HALUZ_BIN="$PWD/target/debug/haluz" python3 .claude/local/eval/gaps.py
fi

# CI starts from a clean checkout; a developer's build output grows until something prunes it.
if [ -z "${CI:-}" ]; then
    ./scripts/prune-target.sh --auto
fi
