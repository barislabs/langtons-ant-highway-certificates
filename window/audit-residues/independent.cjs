'use strict'

// No solver or earlier checker imports. Black sets and positions use signed packed keys.
const P = 104, W = 2 ** 20
function need(condition, message) {
  if (!condition) throw Error(message)
}
function int(i, lo = 0, hi = 490000) {
  need(Number.isSafeInteger(i) && lo <= i && i <= hi, 'integer outside bounds')
  return i
}
function pos([x,y]) { return W * int(x,-1000,1000) + int(y,-1000,1000) }
function X(p) { return Math.round(p / W) }
function Y(p) { return p - W * X(p) }
function toggle(board,p) { if (!board.delete(p)) board.add(p) }
function diagonal(v,size) {
  need(Math.abs(X(v)) === size && Math.abs(Y(v)) === size, 'wrong diagonal vector')
}

// rayContains(p,v,q) asks if some nonnegative integer j satisfies p+jv=q.
function rayContains(p,v,q) {
  const j = (X(q)-X(p))/X(v)
  return Number.isInteger(j) && j >= 0 && Y(p)+j*Y(v) === Y(q)
}

// Intersect two discrete rays. The second always has a standard highway step w.
function meets(p,v,q,w) {
  const dx=X(q)-X(p), dy=Y(q)-Y(p)
  const det=X(v)*Y(w)-Y(v)*X(w)
  if (!det) {
    // w divides v on the common diagonal. Same sense always catches up
    // on the shared lattice. Opposite senses meet iff q is ahead of p.
    if (dx*Y(w) !== dy*X(w) || dx%2 !== 0) return false
    return X(v)*X(w)>0 || dx*X(v)>=0
  }
  const a=dx*Y(w)-dy*X(w), b=dx*Y(v)-dy*X(v)
  return a%det===0 && b%det===0 && a*det>=0 && b*det>=0
}

// Each diagonal intercept and x residue class needs just its rearmost head.
function rayUnion(A,v) {
  const step=Math.abs(X(v)), s=Math.sign(X(v)), slope=Y(v)/X(v)
  need([2,12,36].includes(step) && Math.abs(slope)===1, 'bad archive step')
  const key=p=>64*(Y(p)-slope*X(p)) + ((X(p)%step)+step)%step
  const heads=new Map()
  for (const p of A) {
    const i=key(p)
    if (!heads.has(i) || s*X(p)<s*X(heads.get(i))) heads.set(i,p)
  }
  return {
    clear(p) {
      const h=heads.get(key(p))
      return h===undefined || s*X(p)<s*X(h)
    },
    missesTail(F,w) {
      diagonal(w,2)
      for (const q of F) {
        for (const p of heads.values()) if (meets(p,v,q,w)) return false
      }
      return true
    }
  }
}

function walk(seed,until,stats) {
  int(until)
  const p=new Float64Array(until+1), h=new Uint8Array(until+1)
  const c=new Uint8Array(until), board=new Set(seed)
  need(board.size===seed.length,'initial collision')
  const inc=[1,W,-1,-W]
  for (let t=0;t<until;t++) {
    if (board.delete(p[t])) c[t]=1
    else board.add(p[t])
    h[t+1]=(h[t]+(c[t]?3:1))%4
    p[t+1]=p[t]+inc[h[t+1]]
  }
  stats.moves+=until
  // Reconstruct requested boards from the read locations, independent of the final set.
  function at(t) {
    const B=new Set(seed)
    for (let j=0;j<t;j++) toggle(B,p[j])
    return B
  }
  function delta(b,L,v) {
    need(h[b]===h[b+L] && p[b+L]-p[b]===v,'block heading or displacement')
    const D=at(b)
    for (const point of at(b+L)) toggle(D,point-v)
    return D
  }
  return {p,h,c,delta}
}

function highway(run,a,word,exact=true) {
  const v=run.p[a+P]-run.p[a]
  diagonal(v,2)
  const F=new Set(run.p.subarray(a,a+P))
  const turns=run.c.subarray(a,a+P).join('')
  need(turns.length===P && (word+word).includes(turns),'nonstandard word')
  if (exact && a>0) need(run.c[a-1]!==run.c[a+P-1],'predecessor')
  const future=rayUnion(F,v)
  for (const point of run.delta(a,P,v)) need(future.clear(point),'unstable tail')
  return {F,v}
}

function id(x) { return x.mask+'/'+x.read }
function family(g,universe,cai,word,stats) {
  const {mask,T,phase,read}=g, p=pos(g.first), q=pos(g.second), d=pos(g.shift)
  int(mask,1,2**31-1); int(T,60*P); int(phase,0,P-1); int(read,T+phase+1,T+phase+P)
  diagonal(d,2)
  const seed=universe.filter((_,i)=>mask & 2**i)
  need(seed.length===9 && seed.every(z=>cai.has(z)) && p!==q,'bad seed or pair')
  const base=walk(seed,T+P,stats)
  const H=highway(base,T,word,false)
  need(highway(base,T-60*P,word).v===d && H.v===d,'base onset or cut drift')
  for (const z of [p,q]) {
    for (const u of cai) need(!rayContains(z,d,u),'Cai collision')
    for (let t=0;t<T;t++) need(!rayContains(z,d,base.p[t]),'early base visit')
    for (const u of H.F) need(!rayContains(z+d,d,u),'earlier translated block')
  }
  need(base.p.indexOf(p)===T+phase,'first phase')
  function paired(n,a) {
    int(n,0,256); int(a,read+n*P+1)
    const z=p+n*d, u=q+n*d
    const run=walk([...seed,z,u],a+P,stats)
    need(run.p.indexOf(z)===T+phase+n*P && run.p.indexOf(u)===read+n*P,
         'contact mismatch')
    const tail=highway(run,a,word)
    return {...run,...tail}
  }
  return {seed,T,p,q,d,phase,read,mask,paired}
}

function schedule(f,w,word,stats,extra) {
  const {step:k,anchorDepth:r,anchorOnset:a,blocks}=w
  const u=f.T+r*P, J=k*P, e=k*f.d
  const run=f.paired(r,a)
  const base=walk(f.seed,u+J,stats)
  need(highway(base,u,word,false).v===f.d,'base drift at anchor')
  need(run.p[u]===base.p[u] && run.h[u]===base.h[u],'cut pose')
  let A=base.delta(u,J,e), v=-e, last=u, after=f.read+P*r+1, delay=J
  const guard=(from,to)=>{
    const rays=rayUnion(A,v)
    for (let j=from;j<to;j++) need(rays.clear(run.p[j]),'finite ray guard')
    stats.guarded+=to-from
    return rays
  }
  for (const {time:b,length:L} of blocks) {
    int(b,after,a-1); int(L,1,a-b)
    guard(last,b+L)                           // Incoming, including the entire block.
    const next=run.delta(b,L,v)
    for (const z of A) toggle(next,z-v)
    A=next
    v=-v
    last=b                                   // Outgoing includes the original copy.
    after=b+L
    delay+=L
    stats.blocks++
  }
  need(last<a,'predecessor not copied')
  need(guard(last,a).missesTail(run.F,run.v),'infinite guard')
  stats.delays[delay]=(stats.delays[delay]||0)+1
  stats.direction[run.v===f.d?'same':run.v===-f.d?'opposite':'perpendicular']++
  if (extra) {
    // Independent spot check of the entire predicted suffix for the first extra unit.
    const trial=f.paired(r+k,a+delay)
    let time=u+J, shift=e, sign=-1, start=u
    function copy(lo,hi) {
      for (let t=lo;t<hi;t++,time++) {
        need(run.p[t]+shift===trial.p[time] && run.h[t]===trial.h[time] &&
             run.c[t]===trial.c[time],'translated copy')
      }
    }
    for (const {time:b,length:L} of blocks) {
      copy(start,b+L)
      shift+=sign*e
      sign=-sign
      start=b
    }
    copy(start,a+P)
    need(time===a+P+delay && trial.v===run.v,'shifted highway')
    stats.extra++
  }
  return delay
}

function verify({atlas,verdict,finite,six,eighteen},extra=true) {
  const stats={families:0,residues:0,byStride:{6:0,18:0},exceptions:[],finiteMatches:0,
               blocks:0,delays:{},direction:{same:0,opposite:0,perpendicular:0},
               guarded:0,extra:0,moves:0}
  const blank=walk([],9977+P,stats), word=blank.c.subarray(9977).join('')
  need(highway(blank,9977,word).v===pos([-2,-2]),'blank drift')
  need((word+word).indexOf(word,1)===P,'word is imprimitive')
  const cai=new Set(atlas.starts[0].black.map(pos))
  const universe=[...new Set(atlas.starts.flatMap(row=>row.black.map(pos)))].sort((a,b)=>a-b)
  need(atlas.starts[0].by==='Peiyuan Cai' && cai.size===12 && universe.length===31,'atlas')
  need(verdict.gaps.length===22 && finite.rows.length===22 && finite.through===256,'inventory')
  need(six.found.length===94 && eighteen.length===114,'witness count')
  const groups=new Map(), classes=new Set(), exceptions=new Set()
  for (const g of verdict.gaps) {
    need(!groups.has(id(g)),'duplicate gap')
    const f=family(g,universe,cai,word,stats)
    // Distinct first encounters force distinct boards, including unordered pairs.
    const key=[f.mask,f.phase,f.q].join('/')
    need(!classes.has(key),'duplicate geometric family')
    classes.add(key)
    const tables=finite.rows.filter(z=>id(z)===id(g))
    need(tables.length===1 && tables[0].onset.length===257 &&
         tables[0].onset[0]===g.end,'finite table mismatch')
    groups.set(id(g),{f,table:tables[0].onset,slots:new Map(),values:new Map()})
  }
  for (const [k,list] of [[6,six.found],[18,eighteen]]) for (const w of list) {
    need(groups.has(id(w)) && w.step===k,'schedule identification')
    const {slots,values,f}=groups.get(id(w))
    const r=int(w.anchorDepth,0,256-k)
    for (let j=r%k;j<18;j+=k) {
      need(!slots.has(j),'overlapping residues')
      slots.set(j,w)
    }
    const delay=schedule(f,w,word,stats,extra)
    for (let n=r;n<=256;n+=k) values.set(n,w.anchorOnset+((n-r)/k)*delay)
    stats.byStride[k]++
  }
  for (const [label,{f,table,slots,values}] of groups) {
    need(slots.size===18,'missing residue')
    stats.families++
    stats.residues+=slots.size
    for (let n=0;n<=256;n++) {
      const w=slots.get(n%18)
      if (n<w.anchorDepth) {
        need(!values.has(n) && !exceptions.has(label+'/'+n),'exception collision')
        f.paired(n,table[n])
        exceptions.add(label+'/'+n)
        stats.exceptions.push({mask:f.mask,read:f.read,n,onset:table[n]})
      } else {
        need(values.get(n)===table[n],'finite onset mismatch')
        stats.finiteMatches++
      }
    }
  }
  need(exceptions.size===12 && stats.finiteMatches===5642,'exception count')
  return stats
}

module.exports={verify,meets,rayUnion,rayContains,pos}
