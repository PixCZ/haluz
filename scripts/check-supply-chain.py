#!/usr/bin/env python3
"""Supply-chain, binary-import, hardening, and runtime-trace gate for haluz.

Uses only the Python 3 standard library so it runs on Linux, macOS, and Windows CI
without installing extra packages.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
import json
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent

OWN_SOURCE_FORBIDDEN_RE = re.compile(
    r"\b(?:std::net|TcpStream|TcpListener|UdpSocket|reqwest|ureq|hyper|surf|"
    r"isahc|attohttpc|rustls|native_tls|ws2_32|WinHttp|InternetOpen|URLDownload)\b"
)

FORBIDDEN_CRATES = frozenset(
    {
        "tokio",
        "reqwest",
        "ureq",
        "minreq",
        "hyper",
        "hyper-util",
        "curl",
        "curl-sys",
        "surf",
        "isahc",
        "attohttpc",
        "rustls",
        "webpki",
        "rustls-webpki",
        "native-tls",
        "openssl",
        "openssl-sys",
        "ring",
        "aws-lc-rs",
        "schannel",
        "security-framework",
        "tungstenite",
        "async-std",
        "async-io",
        "async-net",
        "smol",
        "polling",
        "socket2",
        "mio",
        "http",
        "h2",
        "h3",
        "quinn",
        "dns-lookup",
        "hickory-resolver",
        "trust-dns-resolver",
        "libssh2-sys",
        "git2",
        "gix-transport",
        "tonic",
        "zbus",
    }
)

WINDOWS_FORBIDDEN_FEATURE_RE = re.compile(
    r"(?:Networking|WinSock|WinHttp|WinInet)", re.IGNORECASE
)

PROC_MACRO_ALLOWLIST = frozenset(
    {
        "multiversion_no_op",
        "rustversion",
        "serde_derive",
    }
)

BUILD_SCRIPT_ALLOWLIST = frozenset(
    {
        "crossbeam-deque",
        "crossbeam-epoch",
        "crossbeam-utils",
        "encoding_rs",
        "libc",
        "proc-macro2",
        "quote",
        "rustversion",
        "serde",
        "serde_core",
        "serde_json",
        "tree-sitter",
        "zmij",
    }
)

DEP_SOURCE_SCAN_EXTS = (".rs", ".c", ".cc", ".cpp", ".h", ".hpp")

DEP_SOURCE_FORBIDDEN_RE = re.compile(
    r"\b(?:std::net|TcpStream|TcpListener|UdpSocket|ws2_32|WinHttp|InternetOpen|"
    r"URLDownload|WSASocket|WSAConnect|SOCK_STREAM|AF_INET|getaddrinfo|libcurl|"
    r"NSURLSession|CFNetwork)\b|Device\\\\Afd|Device\\Afd"
)

PRE_MAIN_CONSTRUCTOR_RE = re.compile(
    r"\.CRT\$|__attribute__\s*\(\s*\(\s*constructor|\.init_array|__mod_init_func|\blink_section\b"
)

PRE_MAIN_EXEMPTIONS: dict[str, frozenset[str]] = {
    "libc": frozenset({"link_section"}),
    "tree-sitter-zig": frozenset({"link_section"}),
}

DEP_TOKEN_EXEMPTIONS: dict[str, frozenset[str]] = {
    "libc": frozenset({"AF_INET", "SOCK_STREAM", "getaddrinfo"}),
    "windows-sys": frozenset(
        {"AF_INET", "SOCK_STREAM", "WSAConnect", "WinHttp", "getaddrinfo", "ws2_32"}
    ),
    "serde": frozenset({"std::net"}),
    "serde_core": frozenset({"std::net"}),
    "log": frozenset({"std::net"}),
    "quote": frozenset({"std::net"}),
    "serde_json": frozenset({"std::net", "TcpStream", "TcpListener"}),
}

PE_ALLOWED_DLLS = frozenset(
    {
        "kernel32.dll",
        "kernelbase.dll",
        "ntdll.dll",
        "advapi32.dll",
        "bcryptprimitives.dll",
        "bcrypt.dll",
        "userenv.dll",
        "vcruntime140.dll",
        "vcruntime140_1.dll",
        "ucrtbase.dll",
        "ws2_32.dll",
    }
)

PE_ALLOWED_DLL_PREFIXES = (
    "api-ms-win-crt-",
    "api-ms-win-core-synch-",
    "api-ms-win-core-path-",
    "api-ms-win-core-libraryloader-",
    "api-ms-win-core-errorhandling-",
    "api-ms-win-core-processthreads-",
    "api-ms-win-core-handle-",
    "api-ms-win-core-memory-",
    "api-ms-win-core-file-",
    "api-ms-win-core-sysinfo-",
    "api-ms-win-core-console-",
    "api-ms-win-core-heap-",
    "api-ms-win-core-string-",
    "api-ms-win-core-debug-",
    "api-ms-win-core-localization-",
    "api-ms-win-core-profile-",
    "api-ms-win-core-rtlsupport-",
    "api-ms-win-core-interlocked-",
    "api-ms-win-core-util-",
    "api-ms-win-core-datetime-",
    "api-ms-win-core-timezone-",
    "api-ms-win-core-namedpipe-",
    "api-ms-win-core-io-",
    "api-ms-win-core-kernel32-",
)

PE_WS2_NO_NET_ALLOWED = frozenset({"WSACleanup"})

PE_WS2_PROBE_ALLOWED = frozenset(
    {
        "WSAStartup",
        "WSACleanup",
        "WSAGetLastError",
        "WSASocketW",
        "socket",
        "bind",
        "listen",
        "connect",
        "closesocket",
        "setsockopt",
        "getsockopt",
        "getaddrinfo",
        "GetAddrInfoW",
        "freeaddrinfo",
        "FreeAddrInfoW",
        "ioctlsocket",
        "htons",
        "ntohs",
        "htonl",
        "ntohl",
        "WSADuplicateSocketW",
        "WSAIoctl",
        # Fixed Windows ws2_32.lib ABI ordinals for the same probe-only symbols:
        "#3",    # closesocket
        "#4",    # connect
        "#111",  # WSAGetLastError
        "#115",  # WSAStartup
        "#116",  # WSACleanup
    }
)

PE_USERENV_ALLOWED = frozenset(
    {
        "GetUserProfileDirectoryW",
        "CreateAppContainerProfile",
        "DeriveAppContainerSidFromAppContainerName",
    }
)

PE_MACHINE_AMD64 = 0x8664
PE_DLL_CHAR_HIGH_ENTROPY_VA = 0x0020
PE_DLL_CHAR_DYNAMIC_BASE = 0x0040
PE_DLL_CHAR_NX_COMPAT = 0x0100
PE_DLL_CHAR_GUARD_CF = 0x4000
PE_DEBUG_TYPE_EX_DLLCHARACTERISTICS = 20
PE_EX_DLLCHAR_CET_COMPAT = 0x0001

BINARY_FORBIDDEN_STRINGS = (
    b"ws2_32",
    b"winhttp",
    b"wininet",
    b"urlmon.dll",
    b"dnsapi.dll",
    b"mswsock",
    b"httpapi.dll",
    b"cryptnet.dll",
    b"device\\afd",
    b"winhttpopen",
    b"internetopen",
    b"urldownloadtofile",
    b"wsasocket",
    b"wsaconnect",
    b"http://",
    b"https://",
)

UNIX_ALWAYS_FORBIDDEN_SYMS = frozenset(
    {
        "send",
        "sendto",
        "sendmmsg",
        "recvfrom",
        "recvmmsg",
        "accept",
        "accept4",
        "gethostbyname",
        "gethostbyname2",
        "gethostbyaddr",
    }
)

UNIX_FORBIDDEN_PREFIXES = (
    "curl_",
    "SSL_",
    "CFNetwork",
    "NSURLSession",
    "nw_connection_",
)

UNIX_PROBE_ONLY_SYMS = frozenset(
    {
        "socket",
        "socketpair",
        "connect",
        "bind",
        "listen",
        "setsockopt",
        "getaddrinfo",
        "freeaddrinfo",
        "recv",
        "recvmsg",
        "sendmsg",
    }
)

MACHO_MAGICS = (
    b"\xcf\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf",
    b"\xce\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe",
)

STRACE_META_RE = re.compile(
    r"^(?:\[pid\s+\d+\]\s+|\d+\s+)?(?:\+\+\+ exited with \d+ \+\+\+|--- SIG\w+ .* ---)$"
)

WFP_FILTERING_PLATFORM_GUID = "{0CCE9226-69AE-11D9-BED3-505054503030}"


@dataclass
class PeInfo:
    imports: dict[str, list[str]]
    ws2_name_spans: list[tuple[int, int]]
    machine: int
    is_pe64: bool
    dll_characteristics: int
    ex_dll_characteristics: int


def is_grammar_crate(name: str) -> bool:
    return name.startswith("tree-sitter-") or name.startswith("cortexkit-tree-sitter-")


def check_own_sources() -> list[str]:
    errors: list[str] = []
    src_dir = REPO_ROOT / "src"
    sandbox_file = (src_dir / "sandbox.rs").resolve()
    for path in sorted(src_dir.rglob("*.rs")):
        if path.resolve() == sandbox_file:
            continue
        text = path.read_text(encoding="utf-8", errors="ignore")
        for lineno, line in enumerate(text.splitlines(), 1):
            m = OWN_SOURCE_FORBIDDEN_RE.search(line)
            if m:
                rel = path.relative_to(REPO_ROOT)
                errors.append(f"{rel}:{lineno}: forbidden network token `{m.group(0)}`")
    return errors


def check_deps() -> list[str]:
    errors = check_own_sources()

    proc = subprocess.run(
        ["cargo", "metadata", "--format-version", "1", "--locked"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return errors + [f"cargo metadata failed: {proc.stderr.strip()}"]

    meta = json.loads(proc.stdout)
    pkgs = {p["id"]: p for p in meta["packages"]}
    root_id = meta["resolve"]["root"]

    scanned_dirs: set[Path] = set()
    for node in meta["resolve"]["nodes"]:
        pkg_id = node["id"]
        if pkg_id == root_id:
            continue
        pkg = pkgs[pkg_id]
        name = pkg["name"]

        if name in FORBIDDEN_CRATES:
            errors.append(f"forbidden network/async crate in Cargo.lock: `{name}`")

        if name.startswith("windows"):
            for feat in node.get("features", []):
                if WINDOWS_FORBIDDEN_FEATURE_RE.search(feat):
                    errors.append(f"forbidden Windows networking feature `{feat}` on `{name}`")

        for target in pkg.get("targets", []):
            kinds = target.get("kind", [])
            if "proc-macro" in kinds and name not in PROC_MACRO_ALLOWLIST:
                errors.append(f"unapproved proc-macro crate in Cargo.lock: `{name}`")
            if (
                "custom-build" in kinds
                and not is_grammar_crate(name)
                and name not in BUILD_SCRIPT_ALLOWLIST
            ):
                errors.append(f"unapproved build.rs (custom-build) crate in Cargo.lock: `{name}`")

        pkg_dir = Path(pkg["manifest_path"]).parent
        if not pkg_dir.is_dir() or pkg_dir in scanned_dirs:
            continue
        scanned_dirs.add(pkg_dir)

        allowed_tokens = DEP_TOKEN_EXEMPTIONS.get(name, frozenset())
        allowed_pre_main = PRE_MAIN_EXEMPTIONS.get(name, frozenset())
        unexpected: dict[str, set[str]] = {}
        unexpected_pre_main: dict[str, set[str]] = {}
        for fpath in pkg_dir.rglob("*"):
            if fpath.suffix not in DEP_SOURCE_SCAN_EXTS or not fpath.is_file():
                continue
            txt = fpath.read_text(encoding="utf-8", errors="ignore")
            rel = fpath.relative_to(pkg_dir).as_posix()
            for m in DEP_SOURCE_FORBIDDEN_RE.finditer(txt):
                tok = m.group(0)
                if tok not in allowed_tokens:
                    unexpected.setdefault(tok, set()).add(rel)
            for m in PRE_MAIN_CONSTRUCTOR_RE.finditer(txt):
                tok = m.group(0)
                if tok not in allowed_pre_main:
                    unexpected_pre_main.setdefault(tok, set()).add(rel)

        for tok, files in sorted(unexpected.items()):
            sample = ", ".join(sorted(files)[:3])
            errors.append(
                f"unexpected network token `{tok}` in dependency `{name}` ({sample})"
            )
        for tok, files in sorted(unexpected_pre_main.items()):
            sample = ", ".join(sorted(files)[:3])
            errors.append(
                f"unexpected pre-main constructor `{tok}` in dependency `{name}` ({sample})"
            )

    return errors


def _read_cstr_span(data: bytes, offset: int) -> tuple[str, int, int]:
    if offset < 0 or offset >= len(data):
        return ("", offset, offset)
    end = data.find(b"\x00", offset)
    if end == -1:
        end = len(data)
    return (data[offset:end].decode("ascii", errors="replace"), offset, end)


class PeHeaderError(ValueError):
    """Raised when a PE binary cannot be parsed."""


def parse_pe_info(data: bytes) -> PeInfo:
    if len(data) < 0x40 or data[:2] != b"MZ":
        raise PeHeaderError("not a valid MZ/PE image")
    e_lfanew = struct.unpack_from("<I", data, 0x3C)[0]
    if e_lfanew + 24 > len(data) or data[e_lfanew : e_lfanew + 4] != b"PE\x00\x00":
        raise PeHeaderError("missing PE signature")

    coff_off = e_lfanew + 4
    machine, num_sections, _, _, _, size_opt_hdr, _ = struct.unpack_from("<HHIIIHH", data, coff_off)
    opt_off = coff_off + 20
    if opt_off + size_opt_hdr > len(data) or size_opt_hdr < 96:
        raise PeHeaderError("invalid optional header size")

    magic = struct.unpack_from("<H", data, opt_off)[0]
    if magic == 0x10B:  # PE32
        is_pe64 = False
        image_base = struct.unpack_from("<I", data, opt_off + 28)[0]
        num_rva_off = opt_off + 92
        data_dir_off = opt_off + 96
    elif magic == 0x20B:  # PE32+
        is_pe64 = True
        image_base = struct.unpack_from("<Q", data, opt_off + 24)[0]
        num_rva_off = opt_off + 108
        data_dir_off = opt_off + 112
    else:
        raise PeHeaderError(f"unsupported PE optional header magic 0x{magic:x}")

    if num_rva_off + 4 > opt_off + size_opt_hdr:
        raise PeHeaderError("truncated PE optional header")
    dll_characteristics = struct.unpack_from("<H", data, opt_off + 70)[0]
    num_rva = struct.unpack_from("<I", data, num_rva_off)[0]

    sec_off = opt_off + size_opt_hdr
    if sec_off + num_sections * 40 > len(data):
        raise PeHeaderError("truncated PE section table")

    sections: list[tuple[int, int, int, int]] = []
    for i in range(num_sections):
        s_off = sec_off + i * 40
        vsize, va, raw_size, raw_ptr = struct.unpack_from("<IIII", data, s_off + 8)
        sections.append((va, vsize, raw_size, raw_ptr))

    def rva_to_off(rva: int) -> int | None:
        if rva == 0:
            return None
        for va, vsize, raw_size, raw_ptr in sections:
            span = max(vsize, raw_size)
            if va <= rva < va + span and (rva - va) < raw_size:
                off = raw_ptr + (rva - va)
                if off < len(data):
                    return off
        return None

    def get_dir(index: int) -> tuple[int, int]:
        if index >= num_rva:
            return (0, 0)
        entry_off = data_dir_off + index * 8
        if entry_off + 8 > opt_off + size_opt_hdr:
            return (0, 0)
        return struct.unpack_from("<II", data, entry_off)

    def read_thunks(thunk_rva: int, record_spans: bool = False) -> list[str]:
        syms: list[str] = []
        off = rva_to_off(thunk_rva)
        if off is None:
            return syms
        step = 8 if is_pe64 else 4
        ord_mask = (1 << 63) if is_pe64 else (1 << 31)
        while off + step <= len(data):
            val = struct.unpack_from(fmt_thunk, data, off)[0]
            if val == 0:
                break
            if val & ord_mask:
                syms.append(f"#{val & 0xFFFF}")
            else:
                hint_rva = val & (ord_mask - 1)
                hint_off = rva_to_off(hint_rva)
                if hint_off is not None and hint_off + 2 < len(data):
                    sym, sym_start, sym_end = _read_cstr_span(data, hint_off + 2)
                    if record_spans:
                        ws2_name_spans.append((sym_start, sym_end))
                    syms.append(sym)
            off += step
        return syms

    fmt_thunk = "<Q" if is_pe64 else "<I"
    imports: dict[str, list[str]] = {}
    ws2_name_spans: list[tuple[int, int]] = []

    # IMAGE_DIRECTORY_ENTRY_IMPORT (index 1)
    imp_rva, _ = get_dir(1)
    if imp_rva:
        imp_off = rva_to_off(imp_rva)
        if imp_off is None:
            raise PeHeaderError(f"invalid import directory RVA 0x{imp_rva:x}")
        while imp_off + 20 <= len(data):
            orig_first, _, _, name_rva, first_thunk = struct.unpack_from("<IIIII", data, imp_off)
            if orig_first == 0 and name_rva == 0 and first_thunk == 0:
                break
            name_off = rva_to_off(name_rva)
            if name_off is not None:
                dll, span_start, span_end = _read_cstr_span(data, name_off)
                is_ws2 = dll.lower() == "ws2_32.dll"
                if is_ws2:
                    ws2_name_spans.append((span_start, span_end))
                thunk_rva = orig_first if orig_first != 0 else first_thunk
                imports.setdefault(dll, []).extend(read_thunks(thunk_rva, record_spans=is_ws2))
            imp_off += 20

    # IMAGE_DIRECTORY_ENTRY_DELAY_IMPORT (index 13)
    dimp_rva, _ = get_dir(13)
    if dimp_rva:
        dimp_off = rva_to_off(dimp_rva)
        if dimp_off is None:
            raise PeHeaderError(f"invalid delay-import directory RVA 0x{dimp_rva:x}")
        while dimp_off + 32 <= len(data):
            attrs, name_val, _, iat_val, int_val, _, _, _ = struct.unpack_from(
                "<IIIIIIII", data, dimp_off
            )
            if attrs == 0 and name_val == 0 and int_val == 0:
                break
            rva_mode = (attrs & 1) != 0
            to_rva = (lambda v: v) if rva_mode else (lambda v: v - image_base)
            name_off = rva_to_off(to_rva(name_val))
            if name_off is not None:
                dll, span_start, span_end = _read_cstr_span(data, name_off)
                is_ws2 = dll.lower() == "ws2_32.dll"
                if is_ws2:
                    ws2_name_spans.append((span_start, span_end))
                thunk_val = int_val if int_val != 0 else iat_val
                imports.setdefault(dll, []).extend(
                    read_thunks(to_rva(thunk_val), record_spans=is_ws2)
                )
            dimp_off += 32

    # IMAGE_DIRECTORY_ENTRY_DEBUG (index 6) for extended DLL characteristics (/CETCOMPAT)
    ex_dll_characteristics = 0
    dbg_rva, dbg_size = get_dir(6)
    if dbg_rva and dbg_size >= 28:
        dbg_off = rva_to_off(dbg_rva)
        if dbg_off is not None:
            for idx in range(dbg_size // 28):
                entry_off = dbg_off + idx * 28
                if entry_off + 28 > len(data):
                    break
                _, _, _, _, dbg_type, size_of_data, addr_raw, ptr_raw = struct.unpack_from(
                    "<IIHHIIII", data, entry_off
                )
                if dbg_type == PE_DEBUG_TYPE_EX_DLLCHARACTERISTICS and size_of_data >= 4:
                    raw_off = ptr_raw if ptr_raw != 0 else rva_to_off(addr_raw)
                    if raw_off is not None and raw_off + 4 <= len(data):
                        ex_dll_characteristics |= struct.unpack_from("<I", data, raw_off)[0]

    return PeInfo(
        imports=imports,
        ws2_name_spans=ws2_name_spans,
        machine=machine,
        is_pe64=is_pe64,
        dll_characteristics=dll_characteristics,
        ex_dll_characteristics=ex_dll_characteristics,
    )


def _is_allowed_pe_dll(dll: str) -> bool:
    low = dll.lower()
    return low in PE_ALLOWED_DLLS or low.startswith(PE_ALLOWED_DLL_PREFIXES)


def _ws2_is_benign_only(imports: dict[str, list[str]], allow_probe: bool = False) -> bool:
    allowed = PE_WS2_PROBE_ALLOWED if allow_probe else PE_WS2_NO_NET_ALLOWED
    ws2_syms = [s for dll, syms in imports.items() if dll.lower() == "ws2_32.dll" for s in syms]
    return bool(ws2_syms) and all(s in allowed for s in ws2_syms)


def check_pe_imports(
    imports: dict[str, list[str]], label: str, allow_probe: bool = False
) -> list[str]:
    errors: list[str] = []
    ws2_allowed = PE_WS2_PROBE_ALLOWED if allow_probe else PE_WS2_NO_NET_ALLOWED
    for dll, syms in sorted(imports.items()):
        if not _is_allowed_pe_dll(dll):
            errors.append(f"{label}: unapproved DLL `{dll}` imported ({syms})")
        low = dll.lower()
        if low == "ws2_32.dll":
            bad = [s for s in syms if s not in ws2_allowed]
            if bad:
                mode = "probe-binary" if allow_probe else "no-net-binary"
                errors.append(
                    f"{label} ({mode}): forbidden ws2_32.dll imports: {bad}"
                )
        elif low == "userenv.dll":
            bad = [s for s in syms if s not in PE_USERENV_ALLOWED]
            if bad:
                errors.append(
                    f"{label}: forbidden userenv.dll imports: {bad}"
                )
    return errors


def check_pe_hardening(pe: PeInfo, label: str) -> list[str]:
    errors: list[str] = []
    required = [
        (PE_DLL_CHAR_DYNAMIC_BASE, "DYNAMIC_BASE"),
        (PE_DLL_CHAR_NX_COMPAT, "NX_COMPAT"),
        (PE_DLL_CHAR_GUARD_CF, "GUARD_CF"),
    ]
    if pe.is_pe64:
        required.append((PE_DLL_CHAR_HIGH_ENTROPY_VA, "HIGH_ENTROPY_VA"))
    for bit, name in required:
        if (pe.dll_characteristics & bit) == 0:
            errors.append(f"{label}: missing PE DllCharacteristics flag {name} (0x{bit:04x})")
    if pe.machine == PE_MACHINE_AMD64 and (pe.ex_dll_characteristics & PE_EX_DLLCHAR_CET_COMPAT) == 0:
        errors.append(f"{label}: missing PE extended characteristic CET_COMPAT (/CETCOMPAT)")
    print(
        f"[pe:hardening] {label}: machine=0x{pe.machine:04x} "
        f"dll_chars=0x{pe.dll_characteristics:04x} ex_chars=0x{pe.ex_dll_characteristics:04x}"
    )
    return errors


def check_binary_strings(
    data: bytes, label: str, mask_spans: list[tuple[int, int]] = ()
) -> list[str]:
    buf = bytearray(data.lower())
    for start, end in mask_spans:
        if 0 <= start <= end <= len(buf):
            buf[start:end] = b"\x00" * (end - start)

    found: list[str] = []
    for tok in BINARY_FORBIDDEN_STRINGS:
        tok_text = tok.decode("ascii")
        if tok in buf:
            found.append(f"ascii:{tok_text}")
        utf16_tok = tok_text.encode("utf-16le")
        if utf16_tok in buf:
            found.append(f"utf16:{tok_text}")

    if found:
        return [f"{label}: forbidden network string(s) embedded in binary: {found}"]
    print(f"[strings] {label}: 0 forbidden ASCII/UTF-16LE network strings")
    return []


def check_pe_binary(
    path: Path, data: bytes, allow_probe: bool, require_pe_hardening: bool
) -> list[str]:
    try:
        pe = parse_pe_info(data)
    except PeHeaderError as e:
        return [f"{path}: failed to parse PE imports: {e}"]

    dlls = sorted(pe.imports.keys(), key=str.lower)
    mode = "probe-binary" if allow_probe else "no-net-binary"
    print(f"[pe:{mode}] {path}: DLLs = {', '.join(dlls) if dlls else '(none)'}")
    for dll, syms in pe.imports.items():
        if dll.lower() == "ws2_32.dll":
            print(f"[pe:{mode}] {path}: ws2_32.dll symbols = {', '.join(syms)}")

    errors = check_pe_imports(pe.imports, str(path), allow_probe=allow_probe)
    if require_pe_hardening:
        errors.extend(check_pe_hardening(pe, str(path)))
    mask_spans = pe.ws2_name_spans if _ws2_is_benign_only(pe.imports, allow_probe=allow_probe) else []
    errors.extend(check_binary_strings(data, str(path), mask_spans=mask_spans))
    return errors


def elf_has_pt_dynamic(data: bytes) -> bool:
    if len(data) < 56 or data[:4] != b"\x7fELF":
        return False
    ei_class = data[4]
    ei_data = data[5]
    endian = "<" if ei_data == 1 else ">" if ei_data == 2 else ""
    if not endian:
        return True
    if ei_class == 2 and len(data) >= 64:  # ELF64
        e_phoff = struct.unpack_from(f"{endian}Q", data, 32)[0]
        e_phentsize, e_phnum = struct.unpack_from(f"{endian}HH", data, 54)
    elif ei_class == 1 and len(data) >= 52:  # ELF32
        e_phoff = struct.unpack_from(f"{endian}I", data, 28)[0]
        e_phentsize, e_phnum = struct.unpack_from(f"{endian}HH", data, 42)
    else:
        return True

    if e_phoff == 0 or e_phentsize < 4:
        return False
    for idx in range(e_phnum):
        off = e_phoff + idx * e_phentsize
        if off + 4 > len(data):
            break
        p_type = struct.unpack_from(f"{endian}I", data, off)[0]
        if p_type == 2:  # PT_DYNAMIC
            return True
    return False


def check_unix_binary(path: Path, is_elf: bool, allow_probe: bool) -> list[str]:
    cmd = ["nm", "-D", "-u", str(path)] if is_elf else ["nm", "-u", str(path)]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        return [f"{path}: `{' '.join(cmd)}` failed: {proc.stderr.strip()}"]

    syms: set[str] = set()
    for raw in proc.stdout.splitlines():
        line = raw.strip()
        if not line or line.endswith(":"):
            continue
        tok = line.split()[-1]
        if tok.startswith("_"):
            tok = tok[1:]
        tok = tok.split("@", 1)[0]
        if tok:
            syms.add(tok)

    forbidden = set(UNIX_ALWAYS_FORBIDDEN_SYMS)
    if not allow_probe:
        forbidden.update(UNIX_PROBE_ONLY_SYMS)

    bad: list[str] = []
    for sym in sorted(syms):
        if sym in forbidden or sym.startswith(UNIX_FORBIDDEN_PREFIXES):
            bad.append(sym)

    mode = "probe-binary" if allow_probe else "no-net-binary"
    fmt = "elf" if is_elf else "macho"
    print(f"[{fmt}:{mode}] {path}: {len(syms)} undefined symbols checked")
    if bad:
        return [f"{path} ({mode}): forbidden network symbols imported: {bad}"]
    return []


def check_binary(path: Path, allow_probe: bool, require_pe_hardening: bool) -> list[str]:
    if not path.is_file():
        return [f"binary not found: {path}"]
    data = path.read_bytes()
    if data[:2] == b"MZ":
        return check_pe_binary(
            path,
            data,
            allow_probe=allow_probe,
            require_pe_hardening=require_pe_hardening,
        )
    if data[:4] == b"\x7fELF":
        errors: list[str] = []
        if elf_has_pt_dynamic(data):
            errors.extend(check_unix_binary(path, is_elf=True, allow_probe=allow_probe))
        else:
            print(f"[elf:static] {path}: static ELF binary string scan")
        errors.extend(check_binary_strings(data, str(path)))
        return errors
    if data[:4] in MACHO_MAGICS:
        errors = check_unix_binary(path, is_elf=False, allow_probe=allow_probe)
        errors.extend(check_binary_strings(data, str(path)))
        return errors
    return [f"{path}: unrecognized executable format (magic {data[:4]!r})"]


def _trace_workloads(bin_path: Path) -> list[tuple[str, list[str], str | None]]:
    src_arg = str(REPO_ROOT / "src")
    mcp_stdin = (
        json.dumps(
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "protocolVersion": "2024-11-05",
                    "capabilities": {},
                    "clientInfo": {"name": "supply-chain-trace", "version": "1"},
                },
            }
        )
        + "\n"
        + json.dumps(
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "code_explore",
                    "arguments": {
                        "query": "enter_readonly_sandbox",
                        "include_source": False,
                    },
                },
            }
        )
        + "\n"
    )
    return [
        (
            "cli",
            [str(bin_path), "--query", "enter_readonly_sandbox", "--path", src_arg, "--no-source"],
            None,
        ),
        (
            "json",
            [str(bin_path), "json", src_arg],
            '{"id":1,"query":"enter_readonly_sandbox","include_source":false}\n',
        ),
        ("mcp", [str(bin_path), "mcp", src_arg], mcp_stdin),
    ]


def trace_linux_binary(bin_path: Path) -> list[str]:
    if not bin_path.is_file():
        return [f"trace-linux binary not found: {bin_path}"]
    if shutil.which("strace") is None:
        return ["`strace` is not installed on PATH for --trace-linux"]

    errors: list[str] = []
    with tempfile.TemporaryDirectory(prefix="haluz_strace_") as tmpdir:
        for mode, cmd, stdin_data in _trace_workloads(bin_path):
            log_path = Path(tmpdir) / f"{mode}.strace"
            full_cmd = ["strace", "-f", "-e", "trace=network", "-o", str(log_path), *cmd]
            proc = subprocess.run(
                full_cmd,
                cwd=REPO_ROOT,
                input=stdin_data,
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            if proc.returncode != 0:
                errors.append(
                    f"trace-linux ({mode}) `{bin_path}` exited {proc.returncode}: {proc.stderr.strip()}"
                )
                continue
            if "enter_readonly_sandbox" not in proc.stdout:
                errors.append(f"trace-linux ({mode}) `{bin_path}` missing expected query output")
                continue
            trace_lines = log_path.read_text(encoding="utf-8", errors="replace").splitlines()
            syscalls = [
                ln for ln in trace_lines if ln.strip() and not STRACE_META_RE.match(ln.strip())
            ]
            if syscalls:
                sample = "; ".join(syscalls[:5])
                errors.append(
                    f"trace-linux ({mode}) `{bin_path}` performed network syscall(s): {sample}"
                )

    if not errors:
        print(f"[trace:linux] {bin_path}: 3 workloads (cli/json/mcp) ran with 0 network syscalls")
    return errors


def _auditpol_set(success: str, failure: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [
            "auditpol",
            "/set",
            f"/subcategory:{WFP_FILTERING_PLATFORM_GUID}",
            f"/success:{success}",
            f"/failure:{failure}",
        ],
        capture_output=True,
        text=True,
        check=False,
    )


def trace_windows_binary(bin_path: Path) -> list[str]:
    if not bin_path.is_file():
        return [f"trace-windows binary not found: {bin_path}"]

    ps_exe = shutil.which("pwsh") or shutil.which("powershell")
    if ps_exe is None:
        return ["neither `pwsh` nor `powershell` found on PATH for --trace-windows"]

    enable = _auditpol_set("enable", "enable")
    if enable.returncode != 0:
        return [
            f"auditpol enable failed (requires admin on Windows CI): "
            f"{enable.stdout.strip()} {enable.stderr.strip()}"
        ]

    errors: list[str] = []
    start_iso = (datetime.now(timezone.utc) - timedelta(seconds=2)).isoformat()
    try:
        for mode, cmd, stdin_data in _trace_workloads(bin_path):
            proc = subprocess.run(
                cmd,
                cwd=REPO_ROOT,
                input=stdin_data,
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            if proc.returncode != 0:
                errors.append(
                    f"trace-windows ({mode}) `{bin_path}` exited {proc.returncode}: "
                    f"{proc.stderr.strip()}"
                )
            elif "enter_readonly_sandbox" not in proc.stdout:
                errors.append(
                    f"trace-windows ({mode}) `{bin_path}` missing expected query output"
                )

        time.sleep(1.5)
        ps_script = (
            "$ErrorActionPreference = 'Stop'; "
            f"$start = [DateTime]::Parse('{start_iso}').ToUniversalTime(); "
            "try { "
            "$events = Get-WinEvent -FilterHashtable @{ LogName = 'Security'; "
            "Id = 5154,5155,5156,5157,5158,5159; StartTime = $start } -ErrorAction Stop "
            "} catch [System.Exception] { "
            "if ($_.FullyQualifiedErrorId -like '*NoMatchingEventsFound*') { exit 0 } throw "
            "}; "
            "foreach ($ev in $events) { "
            "[xml]$x = $ev.ToXml(); "
            "$d = $x.Event.EventData.Data; "
            "$app = ($d | Where-Object { $_.Name -eq 'Application' }).'#text'; "
            "$dst = ($d | Where-Object { $_.Name -eq 'DestAddress' }).'#text'; "
            "$prt = ($d | Where-Object { $_.Name -eq 'DestPort' }).'#text'; "
            "[PSCustomObject]@{ Id = $ev.Id; Application = $app; DestAddress = $dst; "
            "DestPort = $prt } | ConvertTo-Json -Compress "
            "}"
        )
        ev_proc = subprocess.run(
            [ps_exe, "-NoProfile", "-NonInteractive", "-Command", ps_script],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if ev_proc.returncode != 0:
            errors.append(
                f"WFP Security log query failed: {ev_proc.stderr.strip() or ev_proc.stdout.strip()}"
            )
        else:
            target_suffix = f"\\{bin_path.name.lower()}"
            for line in ev_proc.stdout.splitlines():
                stripped = line.strip()
                if not stripped:
                    continue
                ev = json.loads(stripped)
                app = str(ev.get("Application") or "").lower()
                if app.endswith(target_suffix) or app == bin_path.name.lower():
                    errors.append(
                        f"trace-windows `{bin_path}` triggered WFP Security event: {stripped}"
                    )
    finally:
        disable = _auditpol_set("disable", "disable")
        if disable.returncode != 0:
            errors.append(
                f"auditpol cleanup failed: {disable.stdout.strip()} {disable.stderr.strip()}"
            )

    if not errors:
        print(f"[trace:windows] {bin_path}: 3 workloads (cli/json/mcp) ran with 0 WFP network events")
    return errors


def _build_synthetic_pe64(
    regular_imports: list[tuple[str, list[str | int]]] | None = None,
    delay_imports: list[tuple[str, list[str | int]]] | None = None,
    machine: int = PE_MACHINE_AMD64,
    dll_characteristics: int = 0x4160,
    cet_compat: bool = True,
    extra_rdata: bytes = b"",
) -> bytes:
    """Builds a minimal PE32+ image with import, delay-load, and debug tables."""
    regular_imports = regular_imports or []
    delay_imports = delay_imports or []

    # Place headers in [0x000..0x400), .rdata section at RVA 0x1000, file offset 0x400.
    sec_rva = 0x1000
    sec_file_off = 0x400
    rdata = bytearray()

    def alloc_rdata(blob: bytes, align: int = 8) -> int:
        while len(rdata) % align:
            rdata.append(0)
        rva = sec_rva + len(rdata)
        rdata.extend(blob)
        return rva

    def build_thunk_table(entries: list[str | int]) -> int:
        hint_rvas: list[int] = []
        for item in entries:
            if isinstance(item, int):
                hint_rvas.append((1 << 63) | (item & 0xFFFF))
            else:
                hint_rvas.append(alloc_rdata(b"\x00\x00" + item.encode("ascii") + b"\x00", 2))
        table = b"".join(struct.pack("<Q", v) for v in hint_rvas) + struct.pack("<Q", 0)
        return alloc_rdata(table, 8)

    imp_dir_rva = 0
    imp_dir_size = 0
    if regular_imports:
        descs = bytearray()
        for dll, entries in regular_imports:
            name_rva = alloc_rdata(dll.encode("ascii") + b"\x00", 2)
            int_rva = build_thunk_table(entries)
            descs.extend(struct.pack("<IIIII", int_rva, 0, 0, name_rva, int_rva))
        descs.extend(b"\x00" * 20)
        imp_dir_size = len(descs)
        imp_dir_rva = alloc_rdata(bytes(descs), 4)

    dimp_dir_rva = 0
    dimp_dir_size = 0
    if delay_imports:
        ddescs = bytearray()
        for dll, entries in delay_imports:
            name_rva = alloc_rdata(dll.encode("ascii") + b"\x00", 2)
            int_rva = build_thunk_table(entries)
            ddescs.extend(struct.pack("<IIIIIIII", 1, name_rva, 0, int_rva, int_rva, 0, 0, 0))
        ddescs.extend(b"\x00" * 32)
        dimp_dir_size = len(ddescs)
        dimp_dir_rva = alloc_rdata(bytes(ddescs), 4)

    dbg_dir_rva = 0
    dbg_dir_size = 0
    if cet_compat:
        cet_rva = alloc_rdata(struct.pack("<I", PE_EX_DLLCHAR_CET_COMPAT), 4)
        cet_file_off = sec_file_off + (cet_rva - sec_rva)
        dbg_entry = struct.pack(
            "<IIHHIIII",
            0,
            0,
            0,
            0,
            PE_DEBUG_TYPE_EX_DLLCHARACTERISTICS,
            4,
            cet_rva,
            cet_file_off,
        )
        dbg_dir_size = len(dbg_entry)
        dbg_dir_rva = alloc_rdata(dbg_entry, 4)

    if extra_rdata:
        alloc_rdata(extra_rdata, 4)

    while len(rdata) < 0x200:
        rdata.append(0)

    pe_off = 0x80
    size_opt = 240  # PE32+ optional header with 16 data directories
    buf = bytearray(sec_file_off + len(rdata))
    buf[0:2] = b"MZ"
    struct.pack_into("<I", buf, 0x3C, pe_off)
    buf[pe_off : pe_off + 4] = b"PE\x00\x00"

    # COFF Header
    struct.pack_into("<HHIIIHH", buf, pe_off + 4, machine, 1, 0, 0, 0, size_opt, 0x22)

    # Optional Header (PE32+)
    opt_off = pe_off + 24
    struct.pack_into("<H", buf, opt_off, 0x20B)
    struct.pack_into("<Q", buf, opt_off + 24, 0x140000000)
    struct.pack_into("<H", buf, opt_off + 70, dll_characteristics)
    struct.pack_into("<I", buf, opt_off + 108, 16)
    data_dir_off = opt_off + 112
    struct.pack_into("<II", buf, data_dir_off + 1 * 8, imp_dir_rva, imp_dir_size)
    struct.pack_into("<II", buf, data_dir_off + 6 * 8, dbg_dir_rva, dbg_dir_size)
    struct.pack_into("<II", buf, data_dir_off + 13 * 8, dimp_dir_rva, dimp_dir_size)

    # Section Header (.rdata)
    sec_off = opt_off + size_opt
    buf[sec_off : sec_off + 8] = b".rdata\x00\x00"
    struct.pack_into("<IIII", buf, sec_off + 8, len(rdata), sec_rva, len(rdata), sec_file_off)
    buf[sec_file_off:] = rdata
    return bytes(buf)


def run_self_test() -> list[str]:
    # (description, PE bytes, allow_probe, expect_pass)
    cases: list[tuple[str, bytes, bool, bool]] = [
        (
            "clean x64 PE (KERNEL32.dll!ExitProcess) + hardening",
            _build_synthetic_pe64(regular_imports=[("KERNEL32.dll", ["ExitProcess"])]),
            False,
            True,
        ),
        (
            "forbidden winhttp.dll!WinHttpOpen (allowlist)",
            _build_synthetic_pe64(regular_imports=[("winhttp.dll", ["WinHttpOpen"])]),
            False,
            False,
        ),
        (
            "unapproved rpcrt4.dll!RpcBindingFromStringBindingW (allowlist)",
            _build_synthetic_pe64(
                regular_imports=[("rpcrt4.dll", ["RpcBindingFromStringBindingW"])]
            ),
            False,
            False,
        ),
        (
            "forbidden ws2_32.dll!connect (no-net-binary)",
            _build_synthetic_pe64(regular_imports=[("ws2_32.dll", ["connect"])]),
            False,
            False,
        ),
        (
            "allowed ws2_32.dll!connect (probe-binary)",
            _build_synthetic_pe64(regular_imports=[("ws2_32.dll", ["connect"])]),
            True,
            True,
        ),
        (
            "forbidden ws2_32.dll!WSASend (probe-binary)",
            _build_synthetic_pe64(regular_imports=[("ws2_32.dll", ["connect", "WSASend"])]),
            True,
            False,
        ),
        (
            "benign ws2_32.dll!WSACleanup only (import + masked string scan)",
            _build_synthetic_pe64(regular_imports=[("ws2_32.dll", ["WSACleanup"])]),
            False,
            True,
        ),
        (
            "forbidden ws2_32.dll data-transfer ordinal #19 (send)",
            _build_synthetic_pe64(regular_imports=[("ws2_32.dll", [19])]),
            True,
            False,
        ),
        (
            "allowed ws2_32.dll probe ordinals + WSASocketW IAT (probe-binary)",
            _build_synthetic_pe64(regular_imports=[("ws2_32.dll", [3, 4, 111, 115, "WSASocketW"])]),
            True,
            True,
        ),
        (
            "forbidden ws2_32.dll ordinal #4 (no-net-binary)",
            _build_synthetic_pe64(regular_imports=[("ws2_32.dll", [4])]),
            False,
            False,
        ),
        (
            "forbidden delay-loaded wininet.dll!InternetOpenW",
            _build_synthetic_pe64(delay_imports=[("wininet.dll", ["InternetOpenW"])]),
            False,
            False,
        ),
        (
            "hidden ASCII winhttp.dll string in .rdata",
            _build_synthetic_pe64(
                regular_imports=[("KERNEL32.dll", ["ExitProcess"])],
                extra_rdata=b"winhttp.dll\x00",
            ),
            False,
            False,
        ),
        (
            "hidden UTF-16LE \\Device\\Afd string in .rdata",
            _build_synthetic_pe64(
                regular_imports=[("KERNEL32.dll", ["ExitProcess"])],
                extra_rdata="\\Device\\Afd\x00".encode("utf-16le"),
            ),
            False,
            False,
        ),
        (
            "ws2_32.dll!WSACleanup import + extra ws2_32.dll string in .rdata",
            _build_synthetic_pe64(
                regular_imports=[("ws2_32.dll", ["WSACleanup"])],
                extra_rdata=b"ws2_32.dll\x00",
            ),
            False,
            False,
        ),
        (
            "x64 PE missing GUARD_CF hardening",
            _build_synthetic_pe64(
                regular_imports=[("KERNEL32.dll", ["ExitProcess"])],
                dll_characteristics=0x0160,
            ),
            False,
            False,
        ),
        (
            "x64 PE missing CET_COMPAT hardening",
            _build_synthetic_pe64(
                regular_imports=[("KERNEL32.dll", ["ExitProcess"])],
                cet_compat=False,
            ),
            False,
            False,
        ),
        (
            "ARM64 PE with GUARD_CF and no CET_COMPAT",
            _build_synthetic_pe64(
                regular_imports=[("KERNEL32.dll", ["ExitProcess"])],
                machine=0xAA64,
                cet_compat=False,
            ),
            False,
            True,
        ),
    ]

    errors: list[str] = []
    for desc, blob, allow_probe, expect_pass in cases:
        pe = parse_pe_info(blob)
        errs = check_pe_imports(pe.imports, desc, allow_probe=allow_probe)
        errs.extend(check_pe_hardening(pe, desc))
        mask_spans = pe.ws2_name_spans if _ws2_is_benign_only(pe.imports, allow_probe=allow_probe) else []
        errs.extend(check_binary_strings(blob, desc, mask_spans=mask_spans))
        passed = len(errs) == 0
        if passed != expect_pass:
            errors.append(
                f"self-test `{desc}` failed: expected pass={expect_pass}, got pass={passed} ({errs})"
            )
    if not errors:
        print(f"[self-test] {len(cases)}/{len(cases)} synthetic PE checks passed")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="haluz supply-chain & binary verification")
    parser.add_argument("--deps", action="store_true", help="verify sources and Cargo.lock tree")
    parser.add_argument("--self-test", action="store_true", help="run synthetic PE parser self-tests")
    parser.add_argument(
        "--no-net-binary",
        action="append",
        default=[],
        metavar="PATH",
        help="verify binary imports zero network APIs and zero network strings",
    )
    parser.add_argument(
        "--probe-binary",
        action="append",
        default=[],
        metavar="PATH",
        help="verify binary imports at most sandbox-check probe APIs and zero network strings",
    )
    parser.add_argument(
        "--require-pe-hardening",
        action="store_true",
        help="require CFG, ASLR, DEP, HighEntropyVA, and x64 CETCOMPAT on PE binaries",
    )
    parser.add_argument(
        "--trace-linux",
        action="append",
        default=[],
        metavar="BIN",
        help="run cli/json/mcp workloads under strace and assert 0 network syscalls",
    )
    parser.add_argument(
        "--trace-windows",
        action="append",
        default=[],
        metavar="BIN",
        help="run cli/json/mcp workloads with WFP audit enabled and assert 0 network events",
    )
    args = parser.parse_args()

    if not (
        args.deps
        or args.self_test
        or args.no_net_binary
        or args.probe_binary
        or args.trace_linux
        or args.trace_windows
    ):
        parser.print_help()
        return 2

    errors: list[str] = []
    if args.self_test:
        errors.extend(run_self_test())
    if args.deps:
        dep_errs = check_deps()
        if not dep_errs:
            print("[deps] source scan, Cargo.lock allowlists, and dependency scan passed")
        errors.extend(dep_errs)
    for b in args.no_net_binary:
        errors.extend(
            check_binary(Path(b), allow_probe=False, require_pe_hardening=args.require_pe_hardening)
        )
    for b in args.probe_binary:
        errors.extend(
            check_binary(Path(b), allow_probe=True, require_pe_hardening=args.require_pe_hardening)
        )
    for b in args.trace_linux:
        errors.extend(trace_linux_binary(Path(b)))
    for b in args.trace_windows:
        errors.extend(trace_windows_binary(Path(b)))

    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
