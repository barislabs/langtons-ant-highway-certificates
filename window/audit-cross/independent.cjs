'use strict';
// This verifier imports no solver code. Coordinates are transformed by
// A = x+y and B = x-y, turning all diagonal rays into axis-parallel rays.
function run(atlas, data, fixed, extra) {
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
   for(const k of seed){const first=unpack(k)[0];xmin=Math.min(xmin,first);xmax=Math.max(xmax,first);need(!touched[k],'duplicate');cell[k]=touched[k]=1;list[nused++]=k}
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
   for(let k of incoming)flip(r,k-d);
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
       need(a===h&&Math.abs(b)<1022,'support overflow');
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
   function hit(p){let a=along(p);return s*a>=mins[key(a,across(p))]}
   function test(i,j){for(let k=i;k<j;k++)if(hit(loc[k]))throw Error('guard '+k)}
   function tail(i,e){
     let v=along(mid+e)/4, w=across(mid+e)/4;
     for(let p of new Set(loc.slice(i,i+104))){
       let a=along(p),b=across(p);
       if(v===s)need(mins[key(a,b)]===100000,'parallel');
       else if(v===-s)need(!hit(p),'antiparallel');
       else for(let [h,c] of heads)if((b-c)%4===0&&(c-b)*w>=0)
         need(s*a<mins[key(a,c)],'perpendicular')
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
 let totals={heads:0,same:0,opposite:0,perp:0,repeat:0,earlier:0,laterDepthOnly:0,
    valid:0,counts:[0,0,0,0],minFirst:1e6,minAbs:1e6,extra:0,overlaps:0,pOverlap:0,qOverlap:0,lateHits:0,preBlocks:[0,0],maxFirst:0};
 for(let ib=0;ib<data.length;ib++){
   const {mask,T,shift,excluded,rows,perpendicular}=data[ib];
   need(masks[ib]===mask,'mask');
   const seed=universe.filter((z,i)=>mask&2**i),d=delta(shift);
   reset(seed);through(T-6240+104);
   need(stable(t-104,d)&&bit[t-105]!==bit[t-1],'base onset');
   through(T);const past=new Set(loc.slice(0,T)),base=current();
   through(T+104);need(stable(T,d),'T blocked');
   const F=loc.slice(T,T+104),D=diff(base,d),guard=rays(D,-d);
   const forbidden=new Set([...past,...C,...F.map(p=>p-d)]);
   const fresh=rays(forbidden,-d);
   let repeat=0,earlier=0,perp=0,ri=0,heads=0;
   const fsites=fixed.filter(t=>t[0]===mask).map(t=>code([t[1],t[2]]));
   for(let p of new Set(F)){
     if(past.has(p))continue;
     heads++;const phase=F.indexOf(p);
     need(!fresh.hit(p),'p geometry');
     reset([...seed,p]);const e=getShift(T+phase);
     if(d===e){totals.same++; continue}
     if(-d===e){totals.opposite++;continue}
     perp++;
     const trace=loc.slice(T,T+phase+105);
     need(trace.indexOf(p)===phase,'first');
     for(let j=phase+1;j<=phase+104;j++){
       const q=trace[j];if(trace.indexOf(q)!==j){repeat++;continue}
       if(fresh.hit(q)){
         earlier++;
         if(F.includes(q+d))totals.preBlocks[0]++;
         else {need(F.includes(q+2*d),"prior base block");totals.preBlocks[1]++}
         if(!past.has(q)&&!C.includes(q))totals.laterDepthOnly++;
         continue
       }
       const [h,a,b,second,r]=rows[ri++];
       need(h===phase&&p===code(a)&&q===code(b)&&second===T+j,'row');
       need(r.status==='certified'&&r.end>second,'status');
       totals.minFirst=Math.min(totals.minFirst,T+phase);
       totals.minAbs=Math.min(totals.minAbs,...[...a,...b].map(Math.abs));
       for(const k of fsites)for(const h of [p,q])if(rays([k],-d).hit(h)){
         totals.overlaps++;
         if(h===p)totals.pOverlap++;else totals.qOverlap++;
         if(h!==k)totals.lateHits++;
       }
       need([...a,...b].every((z,k)=>shift[k%2]*z>=176),'too close');
       totals.maxFirst=Math.max(totals.maxFirst,T+phase);
       reset([...seed,p,q]);let archive=D,motion=-d,G=guard,lo=T;
       for(const i of r.times){
         need(i>second&&i>=lo&&i+104<=r.end,'order');
         through(i);const before=current();through(i+104);
         checkBlock(i,motion);G.test(lo,i+104);
         archive=diff(before,motion,archive);motion=-motion;
         G=rays(archive,motion);G.test(i,i+104);lo=i+104
       }
       through(r.end+104);const out=delta(r.drift);
       need(loc[T+h]===p&&loc[second]===q&&bit[second]===1,'reads');
       need(stable(r.end,out)&&bit[r.end-1]!==bit[r.end+103],'onset');
       G.test(lo,r.end);G.tail(r.end,out);
       totals.counts[r.times.length]++;totals.valid++;
       if(r.times.length===3)for(const n of extra){
         const P=p+n*d,Q=q+n*d;
         need([P,Q].every(c=>unpack(c).every(z=>Math.abs(z)<950)),'extra finite area');
         reset([...seed,P,Q]);const end=r.end+416*n;through(end+104);
         need(loc.indexOf(P)===T+phase+104*n&&loc.indexOf(Q)===second+104*n,'extra times');
         need(stable(end,out)&&bit[end-1]!==bit[end+103],'extra onset');totals.extra++
       }
     }
   }
   need(heads===22&&perp===perpendicular&&ri===rows.length,'groups');
   need(excluded.repeat===repeat&&excluded.earlier===earlier,'exclusions');
   totals.heads+=heads;totals.perp+=perp;totals.repeat+=repeat;totals.earlier+=earlier
 }
 return {...totals,steps};
}

module.exports=run;
