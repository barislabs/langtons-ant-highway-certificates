'use strict';
const assert = require('node:assert/strict');
const { bases, first } = require('./source.cjs');
const { doubles } = require('./double.cjs');
const expected = require('./results.json');

function verify(mask, emit) {
  const all = mask === undefined;
  const group = bases().filter(b => all || b.mask === mask);
  assert.equal(group.length, all ? 220 : 1, 'Unknown nine-cell base');
  const matrix = Array(9).fill(0), returns = [];
  for (const b of group) {
    const result = doubles(b,first(b),emit);
    result.matrix.forEach((x,i) => { matrix[i] += x; });
    returns.push(...result.returns);
  }
  const count = matrix.reduce((x,y)=>x+y,0);
  assert.equal(count,group.length*9*22);
  assert.deepEqual(returns,expected.returns.filter(r => all || r.mask === mask));
  if (all) assert.deepEqual(matrix,expected.matrix);
  return { bases: group.length, count, matrix, joint: returns.length };
}

if (require.main === module) {
  const args = process.argv.slice(2);
  if (args.length === 0) console.log(JSON.stringify(verify()));
  else if (args.length === 2 && args[0] === '--base' && /^[0-9]+$/.test(args[1])) {
    const summary = verify(Number(args[1]),r=>console.log(JSON.stringify(r)));
    console.error(JSON.stringify(summary));
  } else throw Error('Use node pairs/study.cjs [--base MASK]');
}
module.exports = { verify };
