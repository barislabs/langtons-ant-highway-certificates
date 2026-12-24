'use strict'
const assert=require('node:assert/strict')
const {load}=require('./verify.cjs')
const {verify,meets,rayUnion,pos}=require('./independent.cjs')
const data=load()
let tests=0
function reject(change,expected) {
  const broken=structuredClone(data)
  change(broken)
  assert.throws(()=>verify(broken,false),expected)
  tests++
}
reject(d=>d.six.found.pop(),/witness count/)
reject(d=>d.verdict.gaps[0].phase++,/first phase/)
reject(d=>d.verdict.gaps[0].shift[0]*=-1,/base onset or cut drift/)
reject(d=>d.six.found[1].anchorDepth=0,/overlapping residues/)
reject(d=>d.six.found[0].blocks[1].length++,/block heading or displacement/)
reject(d=>d.six.found[0].blocks.pop(),/finite ray guard/)
reject(d=>d.six.found[0].anchorOnset++,/predecessor/)
reject(d=>d.finite.rows[2].onset[1]++,/predecessor/)

// Compare against explicit point lists. For offsets no larger than 6, the
// first crossing needs at most 3 strides and 18 highway steps.
const signs=[-1,1]
const steps=k=>signs.flatMap(x=>signs.map(y=>pos([k*x,k*y])))
let rays=0
for (const v of [2,12,36].flatMap(steps)) for (const w of steps(2)) {
  const A=new Set([0,v,-v+pos([-3,2]),2*v,-v])
  const R=rayUnion(A,v)
  const trace=p=>Array.from({length:9},(_,i)=>p+i*v)
  const combined=new Set([...A].flatMap(trace))
  const single=new Set(trace(0))
  for (let x=-6;x<=6;x++) for (let y=-6;y<=6;y++) {
    const q=pos([x,y])
    const ray=Array.from({length:81},(_,j)=>q+j*w)
    assert.equal(meets(0,v,q,w),ray.some(a=>single.has(a)))
    assert.equal(R.clear(q),!combined.has(q))
    assert.equal(R.missesTail([q],w),!ray.some(a=>combined.has(a)))
    rays++
  }
}
// A hit far beyond any finite prefix still invalidates the tail.
const delayed=rayUnion([pos([400,400])],pos([36,-36]))
assert.equal(delayed.clear(0),true)
assert.equal(delayed.missesTail([0],pos([2,2])),false)
assert.equal(delayed.missesTail([0],pos([-2,-2])),true)
console.log({rejected:tests,rayComparisons:rays,distantHit:true})
