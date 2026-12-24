'use strict';
// Print a concrete atlas input together with its exact prediction.
// This consumes the recorded joint plans. study.cjs verifies them.
const { bases, check } = require('./source.cjs');
const saved = require('./results.json');
const [id,nn,mm] = process.argv.slice(2);
check(process.argv.length === 5 && [id,nn,mm].every(s=>/^(0|[1-9][0-9]*)$/.test(s)),
  'Use node example.cjs INDEX N M (INDEX is 0 to 93, N and M are non-negative)');
const r = saved.returns[Number(id)];
check(r, 'No such return family');
const n=BigInt(nn), m=BigInt(mm);
const shift = (p,k) => p.map((x,i)=>BigInt(x)+k*BigInt(r.shift[i]));
const b = bases().find(b=>b.mask===r.mask);
const a = shift(r.p,n), c = shift(r.q,n+m);
const t = BigInt(r.onset)+BigInt(r.nSlope)*n+BigInt(r.slope)*m;
// Keep arbitrary precision for the mathematical prediction. The atlas itself
// has finite coordinate, time and memory limits.
console.error('Mask '+b.mask+', exact onset '+t+', n slope '+r.nSlope+', m slope '+r.slope);
const black = [...b.black,a,c].map(p=>'['+p.join(',')+']').join(',');
console.log('{"ant":[0,0],"heading":0,"black":['+black+']}');
