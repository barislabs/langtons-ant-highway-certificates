'use strict';
// Emit untrusted data only. No declaration in this file asserts checkCai = true.
const { bases, certify } = require('../extension/study.cjs');
const { replay } = require('../replay.cjs');
const word = replay([],9977).word.repeat(2);
const cell = p => '(' + p.join(', ') + ')';
const grid = new Uint32Array(1024 ** 2);
let serial = 0;
function address(x,y) {
  if (Math.abs(x)>511 || Math.abs(y)>511) throw Error('Outside export grid');
  return (x+512)*1024 + y+512;
}

// Derive the phase and displacement by replay from time zero. A cutoff
// need not be the earliest onset. A block may start exactly at contact.
function block(black,start,visit) {
  if (++serial >= 2**32) throw Error('Epoch exhausted');
  const epoch=serial;
  for (const p of black) grid[address(...p)] = epoch;
  let x=0, y=0, u=0, v=1, a,b,h,k, bits='';
  for (let i=0; i<start+104; i++) {
    if (i === start) { a=x; b=y; h=u; k=v; }
    if (visit && i<start) visit(i,x,y);
    const j=address(x,y), c=grid[j]===epoch;
    grid[j]=c?0:epoch;
    if (i>=start) bits+=c?'1':'0';
    const old=u;
    u=c?-v:v; v=c?old:-old; x+=u; y+=v;
  }
  const phase=word.indexOf(bits), d=[x-a,y-b];
  if (phase<0 || u!==h || v!==k || d.some(t=>Math.abs(t)!==2)) throw Error('Invalid block');
  return {phase,d};
}

function entry(base) {
  const {black,cutoff,rows,channels}=certify(base);
  const initial=new Set(black.map(String)), seen=new Map(), codes=[];
  let next=0;
  const trace=[];
  const {phase,d}=block(black,cutoff,(i,x,y)=>trace.push([i,x,y]));
  for (const [i,x,y] of trace) {
    const key=String([x,y]);
    if (initial.has(key)) codes.push(0);
    else if (seen.has(key)) codes.push(2*seen.get(key)+1);
    else {
      const [a,b,onset,contact]=rows[next++];
      if (a!==x || b!==y || contact!==i) throw Error('Contact mismatch');
      const t=Math.max(onset,i);
      const z=block([...black,[x,y]],t);
      const sign=(z.d[0]===2?1:0)+(z.d[1]===2?2:0);
      codes.push(2*(1+z.phase+104*(sign+4*(t-i))));
    }
    if (!seen.has(key)) seen.set(key,i);
  }
  if (next!==rows.length) throw Error('Skipped contact');
  const heads=channels.map(c=>{
    const z=block([...black,c.q],c.anchorOnset);
    let at=cutoff, prefix='';
    for (const step of c.insertions) {
      prefix+='.insert '+(step.time-at)+' (';
      at=step.time;
    }
    const end='.finish '+(c.anchorOnset-at)+' '+z.phase+' '+cell(z.d);
    return '('+cell(c.q)+', '+prefix+end+')'.repeat(c.insertions.length)+')';
  });
  const value='(['+black.map(cell).join(', ')+'], ⟨⟨'+cutoff+', '+phase+', '+cell(d)+
    '⟩,\n    unpack "'+codes.join(' ')+'",\n    ['+heads.join(',\n     ')+']⟩)';
  return { value, moves:cutoff, early:next, heads:heads.length };
}

const prelude=`import Langton.CheckFamily
open Langton
namespace CaiData

private def decode (code : Nat) : EarlyInput :=
  if code = 0 then .initiallyBlack
  else if code % 2 = 1 then .previous (code / 2)
  else
    let k := code / 2 - 1
    let x : Int := if k / 104 % 2 = 1 then 2 else -2
    let y : Int := if k / 208 % 2 = 1 then 2 else -2
    .highway ⟨k / 416, k % 104, (x,y)⟩

private def unpack (s : String) : Array EarlyInput :=
  ((s.splitOn " ").map fun x => decode x.toNat!).toArray
`;
function generate(id,write) {
  const group=[...bases(3),...bases(10)].filter(b=>id==='all'||String(b.mask)===id);
  if (group.length===0) throw Error('Use node export.cjs MASK or node export.cjs all');
  write(prelude);
  let early=0, moves=0, heads=0;
  for (const b of group) {
    const r=entry(b);
    early+=r.early; moves+=r.moves; heads+=r.heads;
    write('def b'+b.mask+' : List Cell × AdditionInput :=\n  '+r.value+'\n');
  }
  write('def entries : List (List Cell × AdditionInput) :=\n  [' +
    group.map(b=>'b'+b.mask).join(', ') + ']\n');
  write('#eval (entries.length, entries.foldl (fun n e => n + e.2.early.size) 0,\n' +
    '  entries.foldl (fun n e => n + e.2.heads.length) 0)\nend CaiData');
  return {count:group.length,moves,early,heads};
}
module.exports={generate,entry};
if (require.main===module) {
  const stats=generate(process.argv[2],s=>process.stdout.write(s+'\n'));
  console.error(JSON.stringify(stats));
}
