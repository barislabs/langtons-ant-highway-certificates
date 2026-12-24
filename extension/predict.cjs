'use strict';
// Exact first periodic turn for a single added square, including integers beyond 2^53.
const { bases, certify } = require('./study.cjs');

function point(input, p) {
  const [x, y] = input;
  const { mask, black, t, rows, shift, channels } = p;
  const equal = ([u, v]) => x === BigInt(u) && y === BigInt(v);
  const info = { mask, black, added: input.map(String) };
  if (black.some(equal)) throw Error('The added square must start white');
  const early = rows.find(equal);
  if (early) return { ...info, type: 'early', firstRead: String(early[3]), onset: String(early[2]) };
  for (const c of channels) {
    const ax = x - BigInt(c.q[0]), ay = y - BigInt(c.q[1]);
    const n = ax / BigInt(shift[0]);
    if (n < 0n || ax !== n * BigInt(shift[0]) || ay !== n * BigInt(shift[1])) continue;
    return { ...info, type: c.mode, anchor: c.q, shift, n: String(n),
      firstRead: String(BigInt(p.cutoff + c.phase) + 104n * n),
      onset: String(BigInt(c.anchorOnset) + BigInt(c.movesPerDepth) * n) };
  }
  return { ...info, type: 'never read', onset: String(t) };
}

function worst(r, summary) {
  if (r < 0n) throw Error('Negative radius');
  if (r >= BigInt(summary.tailFrom)) {
    return String(BigInt(summary.sharpBound.a) * r + BigInt(summary.tailIntercepts[Number(r % 2n)]));
  }
  let value;
  for (const [i, t] of summary.earlierRecords) if (BigInt(i) <= r) value = t;
  if (value === undefined) throw Error('Missing radius');
  return String(value);
}

function run(args) {
  if (args.length === 2 && args[0] === 'list' && ['4', '11'].includes(args[1])) {
    return bases(Number(args[1]) - 1);
  }
  if (args.length !== 3 || !args.slice(1).every(s => /^-?\d+$/.test(s))) {
    throw Error('Usage: node predict.cjs MASK X Y  or  max SIZE RADIUS  or  list SIZE');
  }
  const [key, a, b] = args;
  if (key === 'max') {
    const summary = require('./results.json').find(z => String(z.size) === a);
    if (!summary) throw Error('Size must be 4 or 11');
    return { size: summary.size, radius: b, latestOnset: worst(BigInt(b), summary) };
  }
  const base = bases(3).concat(bases(10)).find(z => String(z.mask) === key);
  if (!base) throw Error('Expected one of the 286 base masks');
  return point([BigInt(a), BigInt(b)], certify(base));
}
if (require.main === module) console.log(JSON.stringify(run(process.argv.slice(2)), null, 2));
module.exports = { point, worst, run };
