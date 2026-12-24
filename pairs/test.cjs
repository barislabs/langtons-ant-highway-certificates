'use strict';
const assert = require('node:assert/strict');
const { verify } = require('./study.cjs');
const { bases } = require('./source.cjs');
const core = require('../core.js');
const results = require('./results.json');
const catalogue = bases();
const shift = (p,d,n) => p.map((x,i) => x + n*d[i]);

assert.equal(results.returns.length,94);
assert.equal(verify(285218183).count,198);
assert.throws(()=>verify(0),/Unknown/);
let checked = 0;
for (const r of results.returns) {
  const b = catalogue.find(b => b.mask === r.mask);
  for (const [n,m] of [[0,0],[1,0],[0,1],[2,5],[51,37]]) {
    const board = [...b.black,shift(r.p,r.shift,n),shift(r.q,r.shift,n+m)];
    assert.equal(new Set(board.map(String)).size,11);
    assert(core.verify(board,r.onset+n*r.nSlope+m*r.slope));
    checked++;
  }
}
for (const t of [122998,125182,172271]) {
  const { black } = require('./examples/'+t+'.json');
  assert(core.verify(black,t));
  assert(!core.verify(black,t+104));
}
console.log('PASS | 198 families on one base and '+checked+' direct replays');
