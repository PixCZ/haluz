// Distribution only: tests for the npx launcher (run by scripts/check.sh on Unix). Not shipped:
// package.json `files` lists only npx/haluz.js.
'use strict';

const assert = require('node:assert/strict');
const { createHash } = require('node:crypto');
const { execFile } = require('node:child_process');
const fs = require('node:fs');
const http = require('node:http');
const os = require('node:os');
const path = require('node:path');
const { test } = require('node:test');
const { gzipSync } = require('node:zlib');

const { version } = require('../package.json');
// Same platform naming as the release assets (macOS is `macos`, not `darwin`).
const platform = process.platform === 'darwin' ? 'macos' : process.platform;
const asset = `haluz-${version}-${platform}-${process.arch}.gz`;
const launcher = path.join(__dirname, 'haluz.js');
// Stand-in for the haluz binary.
const gz = gzipSync('#!/bin/sh\necho "fake haluz $*"\n');

async function withServer(files, fn) {
  const server = http.createServer((req, res) => {
    const body = files[req.url.slice(1)];
    res.writeHead(body ? 200 : 404).end(body);
  });
  await new Promise((r) => server.listen(0, '127.0.0.1', r));
  try {
    return await fn(`http://127.0.0.1:${server.address().port}`);
  } finally {
    server.close();
  }
}

function run(base, cache, args = ['mcp']) {
  const env = { ...process.env, HALUZ_DOWNLOAD_BASE: base, XDG_CACHE_HOME: cache };
  delete env.LOCALAPPDATA;
  return new Promise((resolve) =>
    execFile(process.execPath, [launcher, ...args], { env }, (err, stdout, stderr) =>
      resolve({ code: err ? err.code : 0, stdout, stderr }),
    ),
  );
}

const tmpCache = () => fs.mkdtempSync(path.join(os.tmpdir(), 'haluz-launcher-'));
const sha = (buf) => `${createHash('sha256').update(buf).digest('hex')}  ${asset}\n`;

test('downloads, verifies, caches and removes older versions', { skip: process.platform === 'win32' }, async () => {
  const cache = tmpCache();
  fs.mkdirSync(path.join(cache, 'haluz', '0.0.1'), { recursive: true });
  const files = { [asset]: gz, [`${asset}.sha256`]: sha(gz) };
  await withServer(files, async (base) => {
    const first = await run(base, cache);
    assert.equal(first.code, 0, first.stderr);
    assert.equal(first.stdout.trim(), 'fake haluz mcp');
    assert.deepEqual(fs.readdirSync(path.join(cache, 'haluz')), [version]);
  });
  // Cached: works with the server gone.
  const cached = await run('http://127.0.0.1:9', cache);
  assert.equal(cached.stdout.trim(), 'fake haluz mcp');
  fs.rmSync(cache, { recursive: true, force: true });
});

test('rejects a checksum mismatch', { skip: process.platform === 'win32' }, async () => {
  const cache = tmpCache();
  const files = { [asset]: gz, [`${asset}.sha256`]: `${'0'.repeat(64)}  ${asset}\n` };
  const res = await withServer(files, (base) => run(base, cache));
  assert.notEqual(res.code, 0);
  assert.match(res.stderr, /SHA-256 mismatch/);
  assert.equal(fs.existsSync(path.join(cache, 'haluz', version)), false);
  fs.rmSync(cache, { recursive: true, force: true });
});

test('falls back to a cached older version while assets are missing', { skip: process.platform === 'win32' }, async () => {
  const cache = tmpCache();
  const old = path.join(cache, 'haluz', '0.0.1');
  fs.mkdirSync(old, { recursive: true });
  fs.writeFileSync(path.join(old, 'haluz'), '#!/bin/sh\necho "old haluz $*"\n', { mode: 0o755 });
  const res = await withServer({}, (base) => run(base, cache));
  assert.equal(res.code, 0, res.stderr);
  assert.equal(res.stdout.trim(), 'old haluz mcp');
  assert.match(res.stderr, /using cached/);
  fs.rmSync(cache, { recursive: true, force: true });
});

test('setup runs haluz-setup with --npx', { skip: process.platform === 'win32' }, async () => {
  const cache = tmpCache();
  // The previous haluz stays as the offline fallback until a new haluz replaces it.
  const old = path.join(cache, 'haluz', '0.0.1', 'haluz');
  fs.mkdirSync(path.dirname(old), { recursive: true });
  fs.writeFileSync(old, '');
  const setupAsset = `haluz-setup-${version}-${platform}-${process.arch}.gz`;
  const setupGz = gzipSync('#!/bin/sh\necho "fake haluz-setup $*"\n');
  const files = {
    [setupAsset]: setupGz,
    [`${setupAsset}.sha256`]: `${createHash('sha256').update(setupGz).digest('hex')}  ${setupAsset}\n`,
  };
  const res = await withServer(files, (base) => run(base, cache, ['setup', '--target', 'cursor']));
  assert.equal(res.code, 0, res.stderr);
  assert.equal(res.stdout.trim(), 'fake haluz-setup setup --npx --target cursor');
  assert.equal(fs.existsSync(path.join(cache, 'haluz', version, 'haluz')), false);
  assert.equal(fs.existsSync(old), true);
  fs.rmSync(cache, { recursive: true, force: true });
});
