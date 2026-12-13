"use strict";
// Exhaustive integer checks for the affine permutation and Hall inversion
// identities at four finite levels. This does not check the prime-ideal input.
const replay = M=>{
 const gcd=(a,b)=>{while(b){let x=a%b;a=b;b=x}return Math.abs(a)},divs=Array.from({length:M},(_,i)=>i+1).filter(k=>M%k===0),pr=divs.filter(k=>k>1&&divs.filter(i=>k%i===0).length===2),types=[];
 const gen=(u,v,cols)=>{let s=new Set([0]);for(let h of s)for(let [i,j]of cols)s.add(((Math.floor(h/v)+i)%u)*v+(h%v+j)%v);return s};
 for(let v of divs)for(let u of divs.filter(i=>v%i===0)){
  let maps=[];for(let a=0;a<u;a++)for(let b=0;b<u;b++)for(let c=0;c<v;c++)for(let d=0;d<v;d++)if(gen(u,v,[[a,c],[b,d]]).size===u*v)maps.push([a,b,c,d]);
  let zero=(i,j,t)=>(i*t[0]+j*t[1])%u===0&&(i*t[2]+j*t[3])%v===0;
  let aut=maps.filter(t=>zero(u,0,t)&&zero(0,v,t)).length;
  types.push({u,v,n:u*v,maps,aut,zero,sum:0})
 }
 const idx=(n,e)=>types.findIndex(t=>t.u===n/e&&t.v===e);
 const W=[],mu=[];for(let A of types){let {u,v,n}=A,seen=new Set(),S=types.map(()=>0),B=types.map(()=>0);
  for(let x=0;x<n;x++)for(let y=0;y<n;y++){
   let sub=gen(u,v,[x,y].map(a=>[Math.floor(a/v),a%v])),key=Array.from(sub).sort((a,b)=>a-b).join();
   if(seen.has(key))continue;seen.add(key);
   let e=divs.find(k=>[x,y].every(a=>k*Math.floor(a/v)%u===0&&k*(a%v)%v===0)),i=idx(sub.size,e);
   let w=divs.find(k=>sub.has((k%u)*v)&&sub.has(k%v)),q=n/sub.size,val=1;
   for(let p of pr){if(w%(p*p)===0)val=0;else if(q%(p*p)===0)val*=p;else if(q%p===0)val*=-1}
   S[i]++;B[i]+=val;
  }W.push(S);mu.push(B)
 }
 let num=0,shell=0,inversion=0,tail=0,fix=0;
 for(let a=0;a<M;a++)for(let b=0;b<M;b++)for(let c=0;c<M;c++)for(let d=0;d<M;d++)if(gcd(M,a*d-b*c)===1)for(let x=0;x<M;x++)for(let y=0;y<M;y++){
  let cols=[[(a-1+M)%M,c],[b,(d-1+M)%M],[x,y]],s=gen(M,M,cols),n=M*M/s.size,e=divs.find(k=>s.has((k%M)*M)&&s.has(k%M)),j=idx(n,e);num++;
  let Y=types.map((A,i)=>{let z=0;for(let t of A.maps)if(A.zero(cols[0][0],cols[0][1],t)&&A.zero(cols[1][0],cols[1][1],t)&&A.zero(x,y,t))z++;
   if(z!==A.aut*W[j][i])throw Error("fixed");A.sum+=z*A.n;fix++;return z/A.aut});
  for(let p of pr)for(let t=p;M%t===0;t*=p){let z=0;for(let i=0;i<types.length;i++){let A=types[i];if(A.n===t)z+=Y[i];if(A.n===p*t&&A.u>1)z-=p*Y[i]}
   if(z!==Number(n%t===0))throw Error("shell");shell++}
 }
 for(let A of types)if(A.sum!==num)throw Error("Burnside");
 const dot=(v,w)=>v.reduce((s,x,i)=>s+x*w[i],0);
 for(let mask=0;mask<2**types.length;mask++){
  let f=types.map((_,i)=>2*((mask>>i)&1)-1),a=mu.map(row=>dot(row,f)),B=W.map(row=>dot(row,a.map(Math.abs)));
  for(let j=0;j<types.length;j++){
   if(dot(W[j],a)!==f[j])throw Error("inverse");inversion++;
   for(let T=1;T<=M*M;T++){let u=0,b=2*Number(pr.some(p=>p>T*T&&types[j].n%p===0));
    for(let i=0;i<types.length;i++)if(types[i].n<=T)u+=W[j][i]*a[i];else if(types[i].n<=T*T)b+=W[j][i]*(2+B[i]);
    if(Math.abs(f[j]-u)>b)throw Error("tail");tail++
   }
  }
 }
 return {M,num,types:types.length,fix,shell,inversion,tail}
};
for (const M of [2,3,4,6]) console.log(JSON.stringify(replay(M)));
