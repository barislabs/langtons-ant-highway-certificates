'use strict';
// This verifier imports no solver code. Coordinates are transformed by
// A = x+y and B = x-y, turning all diagonal rays into axis-parallel rays.
function run(atlas, data, verdict, finite, options = {}) {
 const need=(ok,msg)=>{if(!ok)throw Error(msg)};
 const S=2048, mid=(S+1)*(S/2), idx=(x,y)=>mid+x+S*y;
 const unpack=k=>[(k%S)-S/2,Math.floor(k/S)-S/2];
 const A=k=>{let [x,y]=unpack(k);return x+y};
 const B=k=>{let [x,y]=unpack(k);return x-y};
 const code=([x,y])=>idx(x,y), delta=([x,y])=>x+S*y;
 const rev=d=>unpack(mid+d);
 const diag=d=>rev(d).every(x=>Math.abs(x)===2);
 const cell=new Uint8Array(S*S), touched=new Uint8Array(S*S), list=new Int32Array(S*S);
 const loc=new Int32Array(500001), bit=new Uint8Array(500001), heading=new Int8Array(500001);
 let nused=0,u,v,x,y,t,xmin,xmax,steps=0;
 function reset(seed) {
   while(nused){let k=list[--nused];cell[k]=touched[k]=0}
   x=y=t=xmin=xmax=u=0;v=1;
   for(const k of seed){const [first,axis]=unpack(k);need(Math.abs(first)<1010&&Math.abs(axis)<1010,"seed range");xmin=Math.min(xmin,first);xmax=Math.max(xmax,first);need(!touched[k],'duplicate');cell[k]=touched[k]=1;list[nused++]=k}
 }
 function through(end){
   need(end<=500000 && end>=t,'length');steps+=end-t;
   while(t<end){
     if(x< -1020||x>1020||y< -1020||y>1020)throw Error('grid');
     const k=idx(x,y), c=cell[k];cell[k]=1-c;
     if(!touched[k]){touched[k]=1;list[nused++]=k}
     if(x<xmin)xmin=x;if(x>xmax)xmax=x;
     loc[t]=k;heading[t]=u+2*v;bit[t++]=c;
     const r=c?-v:v; v=c?u:-u; u=r; x+=u;y+=v;
   }
   loc[t]=idx(x,y);heading[t]=u+2*v;
 }
 function current(){let s=new Set();for(let i=0;i<nused;i++)if(cell[list[i]])s.add(list[i]);return s}
 function flip(s,k){if(!s.delete(k))s.add(k)}
 function diff(start,d,incoming=[]){
   const r=new Set(start);
   for(let j=0;j<nused;j++)if(cell[list[j]])flip(r,list[j]-d);
   for(let k of incoming){need(unpack(k).every(w=>Math.abs(w)<1022),"archive range");flip(r,k-d)}
   return r
 }
 reset([]);through(9977+104);const w=bit.slice(9977,t).join(''),ww=w+w;
 for(let j=1;j<104;j++)need(ww.slice(j,j+104)!==w,'primitive');
 function checkBlock(i,d){
   need(diag(d)&&heading[i]===heading[i+104]&&loc[i+104]-loc[i]===d,'shape');
   need(ww.includes(bit.slice(i,i+104).join('')),'word')
 }
 // Compare aligned boards point by point on the infinite footprint.
 // Beyond the finite x support both compared bits are necessarily zero.
 function stable(i,d){
   checkBlock(i,d);
   const odd=new Set();for(let j=i;j<i+104;j++)flip(odd,loc[j]);
   const dx=rev(d)[0],start=new Set(loc.slice(i,i+104));
   for(let p of start){
     let h=unpack(p)[0];
     while(h>=xmin&&h<=xmax){
       let [a,b]=unpack(p);
       need(a===h&&Math.abs(b)<=1022,'support overflow');
       if(Math.abs(b)>1020){
         // The trajectory and seeds are confined to [-1020,1020]^2.
         // The footprint has left this square vertically and moves away.
         need(b*rev(d)[1]>0,'y direction'); break;
       }
       if((cell[p]^Number(odd.has(p)))!==cell[p+d])return false;
       p+=d; h+=dx;
     }
   }
   return true
 }
 function getShift(i){
   for(let j=i+208;j<=499900;j+=104){
     through(j);let same=true;
     for(let k=j-104;k<j;k++)if(bit[k]!==bit[k-104]){same=false;break}
     let d=loc[j]-loc[j-104];
     if(same&&diag(d)&&ww.includes(bit.slice(j-104,j).join(''))&&stable(j-104,d))return d
   }
   throw Error('single classification');
 }
 // In rotated coordinates, along an axis the step is +4 or -4.
 // A ray can meet a point precisely in the matching congruence class.
 function rays(set,d){
   need(diag(d),'diagonal');
   let along=A,across=B;if(A(mid+d)===0){along=B;across=A}
   const s=along(mid+d)/4, mins=new Int32Array(16384);mins.fill(100000);
   function key(h,k){return 8192+(h&3)+4*k}
   const heads=[];
   for(let p of set){
     let h=along(p),b=across(p),g=key(h,b);need(g>=0&&g<mins.length,'ray overflow');
     if(mins[g]===100000)heads.push([h,b]);
     mins[g]=Math.min(mins[g],s*h)
   }
   function hit(p){let a=along(p),g=key(a,across(p));need(g>=0&&g<mins.length,'hit key');return s*a>=mins[g]}
   function test(i,j){for(let k=i;k<j;k++)if(hit(loc[k]))throw Error('guard '+k)}
   function tail(i,e){
     let v=along(mid+e)/4, w=across(mid+e)/4;
     for(let p of new Set(loc.slice(i,i+104))){
       let a=along(p),b=across(p);
       if(v===s)need(mins[key(a,b)]===100000,'parallel');
       else if(v===-s)need(!hit(p),'antiparallel');
       else for(let [h,c] of heads)if((b-c)%4===0&&(c-b)*w>=0)
         need(key(a,c)>=0&&key(a,c)<mins.length&&s*a<mins[key(a,c)],'perpendicular')
     }
   }
   return {hit,test,tail}
 }
 const universe=[...new Set(atlas.starts.flatMap(r=>r.black.map(code)))].sort((a,b)=>{
   let [x,y]=unpack(a),[h,k]=unpack(b);return x-h||y-k
 });
 const C=atlas.starts[0].black.map(code);
 const masks=[];
 for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)
   masks.push(C.reduce((m,z,l)=>[i,j,k].includes(l)?m:m+2**universe.indexOf(z),0));
 masks.sort((a,b)=>a-b);need(data.length===220,'base count');
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const blank=()=>({channels:0,checkedReads:0,failedWindows:0,repeat:0,earlier:[],
    fresh:0,freshnessGaps:0,certified:[0,0,0,0]});
 const init=()=>({same:blank(),opposite:blank()});
 const totals={heads:0,perpendicular:0,modes:init(),certified:0,unscheduled:0,onsetAtFirst:0,
    minFirst:Infinity,maxFirst:0,minSignedCoordinate:Infinity,extra:0,
    finite:0,largest:0};
 need(verdict.window===104 && verdict.depthAtCut===60 && verdict.bases===220,'parameters');
 const gaps=[];
 for(let ib=0;ib<data.length;ib++){
   const {mask,T,shift,rows,counts}=data[ib];
   need(masks[ib]===mask,'mask');
   const seed=universe.filter((z,i)=>mask&2**i),d=delta(shift);
   need(seed.length===9&&same(shift,rev(d))&&Number.isInteger(T)&&T>6240,'base geometry');
   reset(seed);through(T-6240+104);
   need(stable(t-104,d)&&bit[t-105]!==bit[t-1],'base onset');
   through(T);const past=new Set(loc.slice(0,T)),base=current();
   through(T+104);need(stable(T,d),'T blocked');
   const F=loc.slice(T,T+104),D=diff(base,d),guard=rays(D,-d);
   const forbidden=new Set([...past,...C,...F.map(p=>p-d)]);
   const fresh=rays(forbidden,-d);
   let ri=0,heads=0;
   const c=init(), local=[], witnesses={};
   for(let p of new Set(F)){
     if(past.has(p)){
       // p + nd was already read in block n-j. Even for n=0 these
       // earlier blocks exist since the cut follows 60 complete periods.
       let j=1;while(j<61&&!F.includes(p+j*d))j++;
       need(j<=2,'omitted first ray');
       totals.omitted??={};
       totals.omitted[j]=(totals.omitted[j]||0)+1;
       continue
     }
     heads++;const phase=F.indexOf(p);
     need(!fresh.hit(p),'p geometry');
     reset([...seed,p]);const e=getShift(T+phase);
     if(d!==e && -d!==e) {totals.perpendicular++;continue}
     const mode=d===e?'same':'opposite',m=c[mode];
     m.channels++;
     guard.test(T,T+phase+105);
     m.checkedReads+=phase+105;
     const trace=loc.slice(T,T+phase+105);
     need(trace.indexOf(p)===phase&&bit[T+phase]===1,'first');
     for(let j=phase+1;j<=phase+104;j++){
       const q=trace[j];if(trace.indexOf(q)!==j){m.repeat++;continue}
       if(fresh.hit(q)){
         const l=F.includes(q+d)?0:1;
         need(F.includes(q+(l+1)*d)&&past.has(q),'prior block missing');
         m.earlier[l]=(m.earlier[l]||0)+1;
         continue
       }
       m.fresh++;
       const [h,a,b,second,r]=rows[ri++];
       need(h===phase&&same(a,unpack(p))&&same(b,unpack(q))&&second===T+j,'row');
       need(Number.isInteger(r.end)&&r.end>T,'onset time');
       if(r.end<=second){
         need(r.end===T+phase&&second-r.end===85&&r.times.length===0,'onset boundary');
         totals.onsetAtFirst++
       }
       totals.minFirst=Math.min(totals.minFirst,T+phase);
       totals.minSignedCoordinate=Math.min(totals.minSignedCoordinate,
          ...[...a,...b].map((z,i)=>shift[i%2]*z/2));
       totals.maxFirst=Math.max(totals.maxFirst,T+phase);
       const record={mode,phase,first:a,second:b,read:second,...r};
       if(r.status!=='certified'){
         need(r.status==='plan-budget'&&mode==='same'&&!r.times,'bad gap');
         totals.unscheduled++;
         gaps.push({mask,T,shift,...record});local.push(record);
         continue
       }
       need(Array.isArray(r.times)&&r.times.length<=3,'schedule');
       m.certified[r.times.length]++;totals.certified++;
       witnesses[mode+r.times.length]??=record;
       if(options.windowsOnly)continue;
       reset([...seed,p,q]);let archive=D,motion=-d,G=guard,lo=T;
       for(const i of r.times){
         need(Number.isInteger(i)&&i>second&&i>=lo&&i+104<=r.end,'order');
         through(i);const before=current();through(i+104);
         checkBlock(i,motion);G.test(lo,i+104);
         archive=diff(before,motion,archive);motion=-motion;
         G=rays(archive,motion);G.test(i,i+104);lo=i+104
       }
       through(r.end+104);const out=delta(r.drift);
       need(same(r.drift,rev(out))&&loc[T+h]===p&&loc[second]===q&&bit[second]===1,'reads');
       need(stable(r.end,out)&&bit[r.end-1]!==bit[r.end+103],'onset');
       G.test(lo,r.end);G.tail(r.end,out);
       if(r.times.length===3)for(const n of [1,2,9,37,97,211,256]){
         const P=p+n*d,Q=q+n*d;
         reset([...seed,P,Q]);const end=r.end+416*n;through(end+104);
         need(loc.indexOf(P)===T+phase+104*n&&loc.indexOf(Q)===second+104*n,'extra times');
         need(stable(end,out)&&bit[end-1]!==bit[end+103],'extra onset');totals.extra++
       }
     }
   }
   need(heads===22&&ri===rows.length,'groups');
   need(same(c,counts)&&same(local,data[ib].gaps)&&same(witnesses,data[ib].witnesses),'per-base census');
   totals.heads+=heads;
   for(const mode of Object.keys(c)){
     const m=c[mode],u=totals.modes[mode];
     need(m.repeat+m.earlier.reduce((i,j)=>i+j,0)+m.fresh===104*m.channels,'window');
     for(const field of Object.keys(m)){
       if(Array.isArray(m[field]))m[field].forEach((n,i)=>u[field][i]=(u[field][i]||0)+n);
       else u[field]+=m[field]
     }
   }
 }
 need(same(verdict.modes,totals.modes)&&same(verdict.gaps,gaps)&&
     same(verdict.unresolved,{'plan-budget':gaps.length}),'global census');
 if(!options.windowsOnly){
   need(finite.through===256&&finite.rows.length===gaps.length,'finite dimensions');
   for(let i=0;i<gaps.length;i++){
     const {mask,T,shift,phase,first,second,read,end}=gaps[i],row=finite.rows[i];
     const seed=universe.filter((z,l)=>mask&2**l),d=delta(shift);
     need(row.mask===mask&&row.read===read&&row.onset.length===257&&row.onset[0]===end,'binding');
     for(let n=0;n<=256;n++){
       const P=code(first)+n*d,Q=code(second)+n*d,a=row.onset[n];
       need(Number.isInteger(a)&&a>read+104*n,'finite time');
       reset([...seed,P,Q]);through(a+104);
       need(loc.indexOf(P)===T+phase+104*n&&loc.indexOf(Q)===read+104*n,'gap contacts');
       need(stable(a,loc[a+104]-loc[a])&&bit[a-1]!==bit[a+103],'finite onset');
       totals.finite++;totals.largest=Math.max(totals.largest,a)
     }
   }
   need(totals.finite===finite.count&&totals.largest===finite.largest,'finite totals');
 }
 return {...totals,steps};
}

module.exports=run;
