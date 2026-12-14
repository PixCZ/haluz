#!/usr/bin/env node
// Distribution only: this launcher exists so MCP clients can run haluz with
// `npx -y github:PixCZ/haluz#stable mcp` straight from GitHub. It is never published to the npm
// registry. It downloads this version's release binary once, verifies its SHA-256, caches it, and
// runs it with the same arguments and stdio. `setup`, `uninstall` and `print-config` run
// `haluz-setup` instead (`setup`/`print-config` with `--npx`), so
// `npx -y github:PixCZ/haluz#stable setup` registers this launcher in every detected AI client. The network access lives here only: the haluz binary
// itself has no network code and runs inside its OS sandbox.
'use strict';

const { createHash } = require('node:crypto');
const { spawn, spawnSync } = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { gunzipSync } = require('node:zlib');

const { version } = require('../package.json');

const argv = process.argv.slice(2);
const tool = ['setup', 'uninstall', 'print-config'].includes(argv[0]) ? 'haluz-setup' : 'haluz';
const toolArgs = ['setup', 'print-config'].includes(argv[0]) ? [argv[0], '--npx', ...argv.slice(1)] : argv;

// Must match the `<tool>-<version>-<platform>-<arch>.gz` assets built by .github/workflows/release.yml.
const SUPPORTED = ['macos-arm64', 'macos-x64', 'win32-x64', 'win32-arm64', 'linux-x64', 'linux-arm64'];
const platform = process.platform === 'darwin' ? 'macos' : process.platform;
const target = `${platform}-${process.arch}`;
const asset = `${tool}-${version}-${target}.gz`;
// Override for local testing or an internal mirror.
const base =
  process.env.HALUZ_DOWNLOAD_BASE || `https://github.com/PixCZ/haluz/releases/download/v${version}`;
const cacheRoot = path.join(
  process.env.LOCALAPPDATA || process.env.XDG_CACHE_HOME || path.join(os.homedir(), '.cache'),
  'haluz',
);
const bin = path.join(cacheRoot, version, process.platform === 'win32' ? `${tool}.exe` : tool);

function fail(msg) {
  process.stderr.write(`haluz launcher: ${msg}\n`);
  process.exit(1);
}

async function download(url) {
  const res = await fetch(url);
  if (!res.ok) throw new Error(`GET ${url}: HTTP ${res.status}`);
  return Buffer.from(await res.arrayBuffer());
}

async function install() {
  if (!SUPPORTED.includes(target)) {
    throw new Error(`no prebuilt binary for ${target} (available: ${SUPPORTED.join(', ')})`);
  }
  if (typeof fetch !== 'function') throw new Error('needs Node.js 18 or newer');
  process.stderr.write(`haluz launcher: downloading ${tool} ${version} for ${target}\n`);
  const [gz, sums] = await Promise.all([
    download(`${base}/${asset}`),
    download(`${base}/${asset}.sha256`),
  ]);
  const expected = sums.toString().trim().split(/\s+/)[0].toLowerCase();
  if (createHash('sha256').update(gz).digest('hex') !== expected) {
    throw new Error(`SHA-256 mismatch for ${asset}; refusing to run it`);
  }
  fs.mkdirSync(path.dirname(bin), { recursive: true });
  const tmp = `${bin}.tmp.${process.pid}`;
  fs.writeFileSync(tmp, gunzipSync(gz), { mode: 0o755 });
  if (process.platform === 'win32' && tool === 'haluz') {
    spawnSync('icacls', [tmp, '/grant', '*S-1-15-2-1:RX'], {
      stdio: 'ignore',
      windowsHide: true,
    });
  }
  try {
    fs.renameSync(tmp, bin);
  } catch (e) {
    // A concurrent first start may have placed (and on Windows locked) the same version already.
    fs.rmSync(tmp, { force: true });
    if (!fs.existsSync(bin)) throw e;
  }
  // Best effort: a version still running (Windows locks it) is removed on a later update. Only a
  // new `haluz` replaces old versions: they keep the fallback binary until then.
  if (tool !== 'haluz') return;
  for (const old of fs.readdirSync(cacheRoot)) {
    if (old === version) continue;
    try {
      fs.rmSync(path.join(cacheRoot, old), { recursive: true, force: true });
    } catch {}
  }
}

// Most recently downloaded binary of any version, or null.
function newestCached() {
  let best = null;
  for (const v of fs.existsSync(cacheRoot) ? fs.readdirSync(cacheRoot) : []) {
    const b = path.join(cacheRoot, v, path.basename(bin));
    const mtime = fs.existsSync(b) ? fs.statSync(b).mtimeMs : -1;
    if (mtime >= 0 && (!best || mtime > best.mtime)) best = { b, mtime };
  }
  return best && best.b;
}

async function main() {
  let exe = bin;
  if (!fs.existsSync(bin)) {
    try {
      await install();
    } catch (e) {
      // Download failed (GitHub hiccup, missing asset): keep serving the last good version.
      exe = newestCached();
      if (!exe) throw e;
      process.stderr.write(`haluz launcher: ${e.message}; using cached ${exe}\n`);
    }
  }
  const child = spawn(exe, toolArgs, { stdio: 'inherit', windowsHide: true });
  child.on('error', (e) => fail(e.message));
  for (const sig of ['SIGINT', 'SIGTERM']) process.on(sig, () => child.kill(sig));
  child.on('exit', (code) => process.exit(code ?? 1));
}

main().catch((e) => fail(e.message));
