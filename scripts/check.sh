#!/usr/bin/env bash
set -euo pipefail

# Enforce zero-network invariant for haluz's own source and dependency tree.
# `src/sandbox.rs` is the sole intentional exception where `run_sandbox_self_check`
# probes that the OS kernel denies `TcpListener::bind` and `TcpStream::connect`.
if grep -rnE '\b(std::net|TcpStream|TcpListener|UdpSocket|reqwest|ureq|hyper|surf|isahc|attohttpc|rustls|native_tls)\b' src/ --exclude=sandbox.rs; then
    echo "ERROR: Forbidden network API or crate reference found outside src/sandbox.rs" >&2
    exit 1
fi

if cargo tree --prefix none --format '{p}' | grep -E '^(tokio|reqwest|ureq|hyper|curl|surf|isahc|rustls|native-tls|tungstenite|async-std|smol) '; then
    echo "ERROR: Forbidden network/async-runtime dependency found in cargo tree" >&2
    exit 1
fi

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

# Per-construct fixtures kept outside git (`.claude/local`): run them when present, against the
# debug binary `cargo test` just built.
if [ -f .claude/local/eval/gaps.py ]; then
    HALUZ_BIN="$PWD/target/debug/haluz" python3 .claude/local/eval/gaps.py
fi
