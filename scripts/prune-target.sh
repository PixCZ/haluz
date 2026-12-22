#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'EOF'
Usage: scripts/prune-target.sh [OPTIONS]

Remove stale Cargo build artifacts in target/ that are no longer referenced by
the current debug or release build graph, keeping active caches warm.

Options:
  --auto          Prune target/ only above 5 GB, and remove Cargo target directories under
                  .claude/tmp/ that nothing has written to for a day (scip-eval/ and a target
                  holding a .keep file are left alone);
                  scripts/check.sh runs this after every local pass
  -n, --dry-run   Show what would be removed without deleting anything
  -h, --help      Show this help message
EOF
}

DRY_RUN=0
AUTO=0
while [[ $# -gt 0 ]]; do
    case "$1" in
        -n|--dry-run)
            DRY_RUN=1
            shift
            ;;
        --auto)
            AUTO=1
            shift
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "Unknown option: $1" >&2
            usage >&2
            exit 1
            ;;
    esac
done

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd -- "$SCRIPT_DIR/.." && pwd)"

exec python3 - "$ROOT_DIR" "$DRY_RUN" "$AUTO" <<'PY'
import json
import os
import pathlib
import shutil
import subprocess
import sys
import time

root_dir = pathlib.Path(sys.argv[1]).resolve()
dry_run = sys.argv[2] == "1"
auto = sys.argv[3] == "1"
target_dir = root_dir / "target"

def run_cargo(args: list[str]) -> str:
    proc = subprocess.run(
        ["cargo", *args],
        cwd=root_dir,
        # Built elsewhere, nothing in target/ would look referenced and all of it would go.
        env={k: v for k, v in os.environ.items() if k != "CARGO_TARGET_DIR"},
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        sys.stderr.write(
            f"ERROR: 'cargo {' '.join(args)}' failed with exit code {proc.returncode}; "
            "aborting without deleting anything.\n"
        )
        sys.exit(proc.returncode)
    return proc.stdout


def dir_size(path: pathlib.Path) -> int:
    """Disk space used: Cargo hard-links its outputs, so each inode counts once."""
    paths = [str(path)]
    if path.is_dir() and not path.is_symlink():
        paths = [os.path.join(d, f) for d, _, files in os.walk(path) for f in files]
    blocks: dict[tuple[int, int], int] = {}
    for p in paths:
        try:
            st = os.lstat(p)
        except OSError:
            continue
        blocks[st.st_dev, st.st_ino] = st.st_blocks * 512
    return sum(blocks.values())


def format_bytes(n: int) -> str:
    units = ("B", "KB", "MB", "GB", "TB")
    val = float(n)
    for unit in units:
        if val < 1000.0 or unit == units[-1]:
            return f"{val:.2f} {unit}" if unit != "B" else f"{int(val)} B"
        val /= 1000.0
    return f"{n} B"


def prune_scratch_targets(scratch: pathlib.Path) -> None:
    day_ago = time.time() - 24 * 3600
    for dirpath, dirnames, _ in os.walk(scratch, followlinks=False):
        for name in list(dirnames):
            path = pathlib.Path(dirpath, name)
            if name == "scip-eval" or path.is_symlink():
                dirnames.remove(name)
                continue
            try:
                if "created by cargo" not in (path / "CACHEDIR.TAG").read_text(errors="ignore"):
                    continue
            except OSError:
                continue
            dirnames.remove(name)
            if (path / ".keep").exists():
                continue
            try:
                newest = max(
                    (
                        os.lstat(os.path.join(d, f)).st_mtime
                        for d, _, files in os.walk(path)
                        for f in files
                    ),
                    default=0.0,
                )
            except OSError:
                continue  # Files vanish while a build runs: in use.
            if newest > day_ago:
                continue
            size = format_bytes(dir_size(path))
            if not dry_run:
                shutil.rmtree(path, ignore_errors=True)
            prefix = "[dry-run] " if dry_run else ""
            print(f"{prefix}Removed {path.relative_to(root_dir)} ({size}).")


if auto:
    prune_scratch_targets(root_dir / ".claude" / "tmp")

if not target_dir.is_dir():
    print("Nothing to prune: target/ does not exist.")
    sys.exit(0)

profiles = [p for p in ("debug", "release") if (target_dir / p).is_dir()]
if not profiles:
    print("Nothing to prune: no debug/ or release/ directory in target/.")
    sys.exit(0)

if auto:
    if dir_size(target_dir) < 5_000_000_000:
        sys.exit(0)
    # Finding what release/ still needs may take a full LTO build; it stays small anyway.
    profiles = [p for p in profiles if p == "debug"]

started = time.time()

meta = json.loads(run_cargo(["metadata", "--no-deps", "--format-version", "1"]))
packages = meta.get("packages", [])
pkg_names = {pkg["name"] for pkg in packages}
if not pkg_names:
    sys.stderr.write("ERROR: Could not determine package name from cargo metadata.\n")
    sys.exit(1)
pkg_name = next(iter(pkg_names))
bin_names = {
    t["name"]
    for pkg in packages
    for t in pkg.get("targets", [])
    if "bin" in t.get("kind", [])
}

commands: list[list[str]] = []
if "debug" in profiles:
    commands.extend([
        ["check", "--message-format=json"],
        ["clippy", "--all-targets", "--message-format=json", "--", "-D", "warnings"],
        ["test", "--no-run", "--message-format=json"],
        ["build", "--message-format=json"],
    ])
if "release" in profiles:
    commands.append(["build", "--release", "--locked", "--message-format=json"])

keep_units: set[pathlib.Path] = set()
bin_exes: set[pathlib.Path] = set()
for cmd in commands:
    out = run_cargo(cmd)
    for line in out.splitlines():
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        paths = list(msg.get("filenames") or [])
        out_dir = msg.get("out_dir")
        if out_dir:
            paths.append(out_dir)
        exe = msg.get("executable")
        if exe:
            paths.append(exe)
        for raw_path in paths:
            try:
                resolved = pathlib.Path(raw_path).resolve()
                rel = resolved.relative_to(target_dir)
            except (OSError, ValueError):
                continue
            parts = rel.parts
            if len(parts) >= 4 and parts[1] == "build":
                keep_units.add(target_dir / parts[0] / parts[1] / parts[2] / parts[3])
            elif len(parts) == 2 and raw_path == exe:
                bin_exes.add(resolved)

for exe in bin_exes:
    try:
        exe_stat = exe.stat()
        profile = exe.relative_to(target_dir).parts[0]
    except (OSError, ValueError, IndexError):
        continue
    build_root = target_dir / profile / "build"
    if not build_root.is_dir():
        continue
    matches: list[tuple[float, pathlib.Path]] = []
    for cand in build_root.glob(f"*/*/out/{exe.name}"):
        try:
            st = cand.stat()
        except OSError:
            continue
        if st.st_size == exe_stat.st_size:
            matches.append((abs(st.st_mtime - exe_stat.st_mtime), cand.parent.parent))
    if matches:
        matches.sort(key=lambda item: item[0])
        keep_units.add(matches[0][1])

before_bytes = dir_size(target_dir)
removed_unit_dirs = 0
removed_crate_dirs = 0
removed_inc_dirs = 0
removed_top_files = 0
freed_bytes = 0

for profile in profiles:
    profile_dir = target_dir / profile
    build_dir = profile_dir / "build"

    if build_dir.is_dir():
        for crate_dir in sorted(build_dir.iterdir()):
            if not crate_dir.is_dir():
                continue
            kept_any = False
            for unit_dir in sorted(crate_dir.iterdir()):
                if not unit_dir.is_dir():
                    continue
                # Newer than this run: another build is writing it.
                if unit_dir in keep_units or unit_dir.stat().st_mtime > started:
                    kept_any = True
                    continue
                freed_bytes += dir_size(unit_dir)
                removed_unit_dirs += 1
                if not dry_run:
                    shutil.rmtree(unit_dir)
            if not kept_any:
                removed_crate_dirs += 1
                if not dry_run:
                    try:
                        crate_dir.rmdir()
                    except OSError:
                        pass

    inc_dir = profile_dir / "incremental"
    if inc_dir.is_dir():
        pkg_build_dir = build_dir / pkg_name
        kept_pkg_mtimes: list[float] = []
        if pkg_build_dir.is_dir():
            for unit_dir in pkg_build_dir.iterdir():
                if unit_dir in keep_units and unit_dir.is_dir():
                    try:
                        kept_pkg_mtimes.append(unit_dir.stat().st_mtime)
                    except OSError:
                        pass
        oldest_pkg_mtime = min(kept_pkg_mtimes) if kept_pkg_mtimes else None

        inc_entries: list[tuple[float, pathlib.Path]] = []
        for entry in inc_dir.iterdir():
            if not entry.is_dir():
                continue
            try:
                mtime = entry.stat().st_mtime
            except OSError:
                mtime = 0.0
            inc_entries.append((mtime, entry))
        inc_entries.sort(key=lambda item: item[0], reverse=True)

        for idx, (mtime, entry) in enumerate(inc_entries):
            keep_recent = idx < 12
            keep_active = oldest_pkg_mtime is not None and mtime >= (oldest_pkg_mtime - 60.0)
            if keep_recent or keep_active:
                continue
            freed_bytes += dir_size(entry)
            removed_inc_dirs += 1
            if not dry_run:
                shutil.rmtree(entry)

    valid_stems = {name for p in pkg_names for name in (p, f"lib{p}")} | bin_names
    for item in sorted(profile_dir.iterdir()):
        if not item.is_file() and not item.is_symlink():
            continue
        if item.suffix not in (".rlib", ".d"):
            continue
        if item.stem in valid_stems:
            continue
        freed_bytes += dir_size(item)
        removed_top_files += 1
        if not dry_run:
            item.unlink()

after_bytes = before_bytes - freed_bytes if dry_run else dir_size(target_dir)
prefix = "[dry-run] " if dry_run else ""
print(
    f"{prefix}Pruned target/: removed {removed_unit_dirs} stale build unit(s) "
    f"({removed_crate_dirs} empty crate dir(s)), {removed_inc_dirs} old incremental dir(s), "
    f"and {removed_top_files} stale top-level artifact(s)."
)
print(
    f"{prefix}Freed ~{format_bytes(freed_bytes)} "
    f"({format_bytes(before_bytes)} -> {format_bytes(after_bytes)})."
)
PY
