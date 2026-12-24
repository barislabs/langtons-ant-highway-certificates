'use strict';
const { family } = require('../replay.cjs');
const { find } = require('../core.js');
const { far } = require('../extension/far.cjs');

function check(ok, message) {
  if (!ok) throw Error(message);
}

function bases() {
  const { parents, masks, decode } = family();
  const p = parents[0];
  const choices = masks.filter(m => (m & p) === m && decode(m).length === 9);
  check(choices.length === 220, 'Incomplete population');
  return choices.map(mask => ({ mask, black: decode(mask) }));
}

function first({mask, black}) {
  const t = find(black);
  check(t !== null, 'Unresolved base ' + mask);
  const { depth, shift, channels } = far(black,t,mask);
  return { T: t + 104*depth, shift, channels };
}
module.exports = { bases, check, first };
