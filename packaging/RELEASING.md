# Releasing haluz

Read before bumping a version, tagging or pushing a release. Small docs or workflow tweaks go
to `main` without a version bump or tag.

- **GitHub repositories (owner `PixCZ`, license `GPL-3.0-or-later`)**:
  - Main repo: `https://github.com/PixCZ/haluz` (`main` branch, annotated tags `vX.Y.Z`, GitHub
    Releases).
  - Homebrew tap repo: `https://github.com/PixCZ/homebrew-tap` (`Formula/haluz.rb`, installable via
    `brew install PixCZ/tap/haluz`).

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
