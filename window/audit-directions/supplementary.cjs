'use strict';
// Compare the 1,109 prior fixed-site tests exactly. Extras are diagonal rays.
module.exports=function supplementary(data,fixed,finite){
  const result={meetings:0,first:0,second:0,late:0,gaps:0,atFirstBases:0,stepSix:[],offsets:{},nonAffine:0};
  const distinct=new Set();
  for(const b of data){
    for(const {first,second} of b.gaps){
      const [dx,dy]=b.shift, u=second[0]-first[0], v=second[1]-first[1];
      const dot=u*dx+v*dy,det=dx*v-dy*u;
      // Rotation sending (dx,dy) to (2,2) preserves both dot and determinant.
      const key=String([(dot-det)/4,(dot+det)/4]);
      result.offsets[key]=(result.offsets[key]||0)+1;
    }
    const candidates=fixed.filter(row=>row[0]===b.mask).map(([m,x,y])=>[x,y])
      .concat([[0,0],[1,0],[1,-1],[0,-1]]);
    if(b.rows.filter(r=>r[4].end===b.T+r[0]).length===1)result.atFirstBases++;
    for(const [x,y] of candidates){
      for(const [phase,p,q,read,r] of b.rows){
        for(const site of [p,q]){
          const n=(x-site[0])/b.shift[0];
          if(!Number.isInteger(n)||n<0||site[1]+n*b.shift[1]!==y)continue;
          result.meetings++;
          if(site===p)result.first++;else result.second++;
          if(n>0)result.late++;
          distinct.add([b.mask,phase,read,n].join());
          if(r.status!=='certified')result.gaps++;
        }
      }
    }
  }
  result.distinct=distinct.size;
  // Observation on a finite list only. No claim about deeper cases.
  for(const {mask,read,onset:a} of finite.rows){
    if(a[2]-2*a[1]+a[0]!==0)result.nonAffine++;
    if(a.slice(6).every((v,i)=>v-a[i]===3028))result.stepSix.push([mask,read]);
  }
  return result;
};
