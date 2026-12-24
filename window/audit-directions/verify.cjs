'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const read=f=>fs.readFileSync(path.join(__dirname,f),'utf8');
const load=f=>JSON.parse(read(f));
const source=read('twelve.json');
if(require('node:crypto').createHash('sha256').update(source).digest('hex')!==
  '0a24ab473a7d0ac6aa78d21a5f1f2072230cce0e80fcbf2e1dfdaa3375e290df')throw Error('Input');
const atlas=JSON.parse(source);
const data=Array.from({length:11},(_,i)=>{
  const lines=read('all-directions/rows/'+String(i+1).padStart(2,'0')+'.ndjson')
    .trim().split(/\r?\n/).map(JSON.parse);
  assert.equal(lines.length,20);
  return lines;
}).flat();
const verdict=load('all-directions/verdict.json'),finite=load('all-directions/finite.json');
const fixed=load('pairs/results.json').selected.concat(
  load('pairs/first-returns.json').map(r=>[r.mask,...r.q]));
assert.equal(fixed.length,229);
const options=process.argv.slice(2);
assert.ok(options.length===0||options.length===1&&options[0]==='--windows');
const result={
  windows:require('./windows.cjs')(atlas,data),
  supplementary:require('./supplementary.cjs')(data,fixed,finite),
  replay:require('./independent.cjs')(atlas,data,verdict,finite,{windowsOnly:!!options.length})
};
console.log(JSON.stringify(result,null,2));
const expected=load('verified.json');
assert.deepEqual(result.windows,expected.windows);
assert.deepEqual(result.supplementary,expected.supplementary);
assert.deepEqual(result.supplementary.offsets,verdict.remainingOffsets);
assert.deepEqual(result.replay,options.length?expected.windowsOnly:expected.full);
