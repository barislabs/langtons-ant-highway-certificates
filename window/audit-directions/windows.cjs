'use strict';
// Independent addendum. The full replay already checked head eligibility and
// ray classification. This shorter pass tests the original single-site path.
function windows(atlas, data) {
  const need=b=>{if(!b)throw Error('window guard failed')};
  const S=4096, k=([x,y])=>x+S*y;
  const Y=a=>Math.round(a/S), X=a=>a-S*Y(a);
  const all=[...new Set(atlas.starts.flatMap(r=>r.black.map(k)))].sort((a,b)=>X(a)-X(b)||Y(a)-Y(b));
  const flip=(A,p)=>{if(!A.delete(p))A.add(p)};
  let heads=0,reads=0,repeat=0,first=0,second=0,ok=0;
  for(const b of data){
    const d=k(b.shift),st=new Set(all.filter((a,i)=>b.mask&2**i));
    let x=0,y=0,u=0,v=1;
    function next(A){
      const z=x+S*y;need(Math.abs(x)<1800&&Math.abs(y)<1800);
      const sign=A.has(z)?-1:1;
      flip(A,z);
      const m=v*sign;v=-u*sign;u=m;x+=u;y+=v;
      return z
    }
    for(let i=0;i<b.T;i++)next(st);
    const start=[x,y,u,v], B=new Set(st),D=new Set(B),F=new Set();
    for(let i=0;i<104;i++)F.add(next(st));
    for(const z of st)flip(D,z-d);
    const channels=new Map(b.rows.map(([h,p])=>[h,k(p)]));
    need(channels.size===b.counts.same.channels+b.counts.opposite.channels);
    for(const [h,p] of channels){
      heads++;[x,y,u,v]=start;
      const C=new Set(B),seen=new Set();C.add(p);
      const rowTimes=new Set(b.rows.filter(r=>r[0]===h).map(r=>r[3]-b.T));
      for(let t=0;t<=h+104;t++){
        const z=next(C);reads++;
        // A hit would mean there is a in D with a - z = j d, j>=0.
        for(const a of D){
          const j=(X(a)-X(z))/b.shift[0];
          need(!(Number.isInteger(j)&&j>=0&&(Y(a)-Y(z))===j*b.shift[1]));
        }
        if(t===h)need(z===p);
        if(t>h){
          if(seen.has(z))repeat++;
          else if(rowTimes.has(t))ok++;
          else if(F.has(z+d))first++;
          else {need(F.has(z+2*d));second++}
        }
        seen.add(z)
      }
    }
  }
  return {heads,reads,repeat,first,second,ok};
}

module.exports=windows;
