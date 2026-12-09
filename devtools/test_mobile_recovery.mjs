import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import vm from 'node:vm';
import {test} from 'node:test';

const read = path => readFileSync(new URL(path, import.meta.url), 'utf8');
const android = read('../priv/android_sample/app/src/main/java/com/example/template_app/LiveViewRecovery.kt')
  .split('fun recoveryScript(')[1].split('"""')[1]
  .replaceAll('${recoveryURL}', '"http://localhost:4000/"');
const ios = read('../priv/xcodegen/TemplateApp/Bridge.swift')
  .split('let jsGeneration = generation.uuidString')[1].split('"""')[1]
  .replaceAll('\\(jsGeneration)', "' + (++window.testGeneration) + '")
  .replaceAll('\\(url.absoluteString)', 'http://localhost:4000/');

function harness(script, fetchImpl) {
  let now = 0, id = 0, calls = 0, connects = 0, disconnects = 0, timeouts = 0, joined = false;
  const pendingCloses = [];
  const timers = new Map();
  const window = {
    testGeneration: 0,
    webkit: {messageHandlers: {forceReconnect: {postMessage() { timeouts++; }}}},
    liveSocket: {
      connect() { connects++; },
      disconnect(callback) { disconnects++; pendingCloses.push(callback); },
      main: {isConnected: () => joined},
    },
  };
  const context = vm.createContext({
    window,
    fetch: (...args) => { calls++; return fetchImpl(...args); },
    AbortController,
    Date: {now: () => now},
    setTimeout(fn, delay) { const key = ++id; timers.set(key, {fn, time: now + delay}); return key; },
    clearTimeout(key) { timers.delete(key); },
  });
  const settle = () => new Promise(resolve => setImmediate(resolve));
  return {
    window,
    run: () => vm.runInContext(script, context),
    calls: () => calls,
    connects: () => connects,
    disconnects: () => disconnects,
    failed: () => window.__bridgeRecoveryFailed === true || timeouts > 0,
    join: () => { joined = true; },
    finishDisconnect: () => pendingCloses.shift()?.(),
    async tick(ms) {
      const end = now + ms;
      for (let i = 0; ; i++) {
        assert.ok(i < 1000, 'runaway timers');
        await settle();
        const [next] = [...timers].sort(([, a], [, b]) => a.time - b.time);
        if (!next || next[1].time > end) break;
        const [key, timer] = next;
        timers.delete(key);
        now = timer.time;
        timer.fn();
      }
      now = end;
    },
  };
}

async function waitForCalls(h, count) {
  for (let i = 0; h.calls() < count && i < 160; i++) await h.tick(25);
  assert.equal(h.calls(), count);
}

for (const [name, script] of Object.entries({android, ios})) {
  const ok = () => Promise.resolve({ok: true});

  test(`${name}: already joined does not fetch or touch the transport`, async () => {
    const h = harness(script, ok);
    h.join(); h.run(); await h.tick(20000);
    assert.equal(h.window.__bridgeRecoveryVerified, true);
    assert.equal(h.calls(), 0);
    assert.equal(h.connects(), 0);
    assert.equal(h.disconnects(), 0);
    assert.equal(h.failed(), false);
  });

  test(`${name}: stale channel join does not count if the transport is disconnected`, async () => {
    const h = harness(script, ok);
    h.join();
    h.window.liveSocket.isConnected = () => false;
    h.run(); await waitForCalls(h, 1);
    assert.notEqual(h.window.__bridgeRecoveryVerified, true);
  });

  test(`${name}: hung HTTP requests are aborted and recovery terminates`, async () => {
    let aborted = 0;
    const h = harness(script, (_url, {signal}) => new Promise((_, reject) => {
      signal.addEventListener('abort', () => { aborted++; reject(Error('aborted')); });
    }));
    h.run(); await h.tick(20000);
    assert.ok(aborted > 0);
    assert.ok(h.calls() > 1);
    assert.equal(h.failed(), true);
    const calls = h.calls(); await h.tick(20000); assert.equal(h.calls(), calls);
  });

  test(`${name}: HTTP errors never trigger a transport reset`, async () => {
    const h = harness(script, () => Promise.resolve({ok: false}));
    h.run(); await h.tick(4000);
    assert.ok(h.calls() > 1);
    assert.equal(h.disconnects(), 0);
    assert.notEqual(h.window.__bridgeRecoveryVerified, true);
  });

  test(`${name}: suspension aborts HTTP and invalidates pending callbacks`, async () => {
    let resolve, signal;
    const h = harness(script, (_url, options) => {
      signal = options.signal;
      return new Promise(r => { resolve = r; });
    });
    h.run(); await waitForCalls(h, 1);
    assert.ok(signal && !signal.aborted);
    h.window.__bridgeSuspended = true;
    h.window.__bridgeCancelRecovery();
    assert.equal(signal.aborted, true);
    resolve({ok: true}); await h.tick(20000);
    assert.equal(h.calls(), 1);
    assert.equal(h.disconnects(), 0);
    assert.equal(h.failed(), false);
  });

  test(`${name}: fallback waits for old transport close and verifies join`, async () => {
    const h = harness(script, ok);
    h.run(); await h.tick(1500);
    assert.equal(h.disconnects(), 1);
    const connects = h.connects();
    h.finishDisconnect(); assert.equal(h.connects(), connects + 1);
    assert.notEqual(h.window.__bridgeRecoveryVerified, true);
    h.join(); await h.tick(300); assert.equal(h.window.__bridgeRecoveryVerified, true);
  });

  test(`${name}: newer attempts invalidate earlier requests`, async () => {
    const pending = [];
    const h = harness(script, () => new Promise(resolve => pending.push(resolve)));
    h.run(); await waitForCalls(h, 1);
    h.run(); await waitForCalls(h, 2);
    pending[0]({ok: true}); await h.tick(0);
    assert.equal(h.disconnects(), 0);
    pending.at(-1)({ok: true}); await h.tick(0);
    assert.equal(h.disconnects(), 1);
  });

  test(`${name}: missing LiveSocket and unjoined channels have finite recovery`, async () => {
    const missing = harness(script, ok);
    delete missing.window.liveSocket;
    missing.run(); await missing.tick(20000);
    assert.equal(missing.failed(), true);
    assert.equal(missing.calls(), 0);
    const unjoined = harness(script, ok);
    unjoined.run(); await unjoined.tick(1500);
    unjoined.finishDisconnect(); await unjoined.tick(20000);
    assert.equal(unjoined.failed(), true);
  });

  test(`${name}: late close callback cannot restart an expired attempt`, async () => {
    const h = harness(script, ok);
    h.run(); await h.tick(20000);
    assert.equal(h.disconnects(), 1);
    const connects = h.connects();
    h.finishDisconnect(); assert.equal(h.connects(), connects);
  });
}

test('android: a fast rejoin skips HTTP and does not reset the transport', async () => {
  const h = harness(android, () => Promise.resolve({ok: true}));
  h.run();
  assert.equal(h.connects(), 1);
  h.join(); await h.tick(2000);
  assert.equal(h.window.__bridgeRecoveryVerified, true);
  assert.equal(h.calls(), 0);
  assert.equal(h.disconnects(), 0);
});
