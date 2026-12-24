// Verify the hypotheses independently of the two single-board certificate tools.
const assert = require('node:assert/strict');
const { find, verify } = require('../../core.js');
const { decode } = require('../../replay.cjs').family();
const samples = require('./samples.json');
const cai = new Set(require('../../twelve.json').starts[0].black.map(String));
const names = new Set();
const moves = [[0,1],[1,0],[0,-1],[-1,0]];

assert.equal(samples.length,9);
for (const {name, mask, certificate, firstRead, secondRead} of samples) {
  assert(!names.has(name));
  names.add(name);
  const {ant, heading, black, T} = certificate;
  assert.deepEqual(ant,[0,0]);
  assert.equal(heading,0);
  assert.equal(black.length,11);
  const board = new Set(black.map(String));
  assert.equal(board.size,11);
  const kept = black.filter(p => cai.has(String(p)));
  assert.equal(kept.length,9);
  assert.deepEqual(new Set(kept.map(String)), new Set(decode(mask).map(String)));
  const base = find(kept, firstRead + 104);
  assert(Number.isInteger(base) && verify(kept,base));
  assert(verify(black,T));
  assert(firstRead >= base+6240 && secondRead > firstRead && secondRead <= firstRead+104);
  const unread = new Set(black.map(String).filter(p => !cai.has(p)));
  const hits = [];
  let x=0, y=0, h=0;
  for (let t=0; t<=secondRead; t++) {
    const p = [x,y].join(',');
    if (unread.delete(p)) hits.push(t);
    if (board.delete(p)) h=(h+3)%4;
    else { board.add(p); h=(h+1)%4; }
    x+=moves[h][0];
    y+=moves[h][1];
  }
  assert.deepEqual(hits,[firstRead,secondRead]);
  if (name==='stride-18-exception') {
    assert.deepEqual(certificate, require('./stride-18-exception.json'));
  }
  console.log(name, 'base', base, 'contacts', ...hits, 'onset', T);
}
assert(names.has('stride-18-exception'));
