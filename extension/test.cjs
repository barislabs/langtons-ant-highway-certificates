'use strict';
const assert = require('node:assert/strict');
const { verify } = require('../core.js');
const { near } = require('./near.cjs');
const { point, worst, run } = require('./predict.cjs');
const { bases, certify } = require('./study.cjs');
const [four, eleven] = require('./results.json');

assert.equal(run(['list', '4']).length, 220);
assert.equal(run(['list', '11']).length, 66);
assert.throws(() => run(['max', '5', '20']));
assert.throws(() => worst(-1n, four));
assert.throws(() => near([[0, 0], [0, 0]], 1));
assert.deepEqual(near([], 1), [[0, 0, 9978, 0]]);
assert.deepEqual(near([[0, 0]], 1), []);
for (const summary of [four, eleven]) {
  const { mask, q, onset } = summary.finite;
  const res = run([String(mask), ...q.map(String)]);
  assert.equal(res.onset, String(onset));
  assert(verify([...res.black, q], onset));
  const r = BigInt(summary.tailFrom);
  assert.equal(worst(r - 1n, summary), String(onset));
  assert(BigInt(worst(r, summary)) > BigInt(onset));
  assert.equal(worst(r, summary), worst(r + 1n, summary));
  assert.equal(BigInt(worst(r + 2n, summary)) - BigInt(worst(r, summary)),
               2n * BigInt(summary.sharpBound.a));
}

for (const [k, mask] of [[3, 65796], [10, 318772675]]) {
  const p = certify(bases(k).find(b => b.mask === mask));
  assert.throws(() => point(p.black[0].map(BigInt), p));
  assert.equal(point([10n ** 40n, 0n], p).type, 'never read');
  for (const [x, y, first] of p.rows.filter((_, i) => i % 83 === 0)) {
    assert(verify([...p.black, [x, y]], first));
    assert(!verify([...p.black, [x, y]], first + 1));
  }
  for (const c of p.channels) {
    for (const n of [0, 1, 80]) {
      const q = c.q.map((x, i) => x + n * p.shift[i]);
      const answer = point(q.map(BigInt), p);
      assert.equal(answer.type, c.mode);
      assert.equal(answer.onset, String(c.anchorOnset + c.movesPerDepth * n));
      assert(verify([...p.black, q], Number(answer.onset)));
    }
  }
  if (k === 10) {
    const n = 10n ** 40n;
    const answer = point([-129n - 2n*n, 151n + 2n*n], p);
    assert.equal(answer.type, 'reverse-forward');
    assert.equal(answer.onset, String(117053n + 312n*n));
  }
}
console.log('PASS: early placements, far placements, unused sites, bounds and integer arithmetic.');
