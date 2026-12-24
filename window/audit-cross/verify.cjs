'use strict';
const fs=require('node:fs'), path=require('node:path');
const read=f=>fs.readFileSync(path.join(__dirname,f),'utf8');
const source=read('twelve.json');
if(require('node:crypto').createHash('sha256').update(source).digest('hex')!==
  '0a24ab473a7d0ac6aa78d21a5f1f2072230cce0e80fcbf2e1dfdaa3375e290df')throw Error('Input');
const atlas=JSON.parse(source);
const data=Array.from({length:11},(_,i)=>read('cross/rows/'+String(i+1).padStart(2,'0')+'.ndjson')
  .trim().split(/\r?\n/).map(JSON.parse)).flat();
const fixed=JSON.parse(read('pairs/results.json')).selected.concat(
  JSON.parse(read('pairs/first-returns.json')).map(r=>[r.mask,...r.q]));
const windows=require('./windows.cjs'), run=require('./independent.cjs');
const result={windows:windows(atlas,data)};
if(!process.argv.includes('--windows'))result.full=run(atlas,data,fixed,[2,9,37,97,211]);
console.log(JSON.stringify(result,null,2));
const expected=JSON.parse(read('verified.json'));
if(process.argv.includes('--windows'))delete expected.full;
require('node:assert/strict').deepEqual(result,expected);
