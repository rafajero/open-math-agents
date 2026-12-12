// Run with Node, standard output CSV. No external packages.
function profile(N,m,a,k=5,c=0,e=0){
const M=2*N,p=2*e+1;
const L=M-1-m-Math.max(1,2*a-2);
let v=Infinity,j;
for(let h=0;h<=Math.ceil(Math.log2(M));h++){
let q=Math.floor((M*p+k*(k-1)/2)/k)+e+h*(c+1)+Math.floor((M-1-m)/2**h);
if(q<v){v=q;j=h}
}
return [v<=L,v,L,j]
}
function run(emit){
let counts={};function log(t,id,ok,data){let r=counts[t]??=[0,0];r[0]++;r[1]+=+ok;emit([t,id,+ok,...data].join(","))}
emit("kind,id,pass,p1,p2,p3,p4,p5,p6");
for(let n=1;n<=6;n++)for(let mask=0;mask<2**(n*(n-1)/2);mask++){
 let W=Array(n).fill(0),bit=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
 if(mask>>bit++&1)W[i]|=1<<j;else W[j]|=1<<i
 }
 let bad=0,common=0;
 for(let x=0;x<n;x++){
 let Q=0; for(let i=0;i<n;i++)if(W[i]>>x&1)Q|=1<<i;
 let hit=0; for(let i=0;i<n;i++)if(Q>>i&1)hit|=W[i];
 let missed=Q&~hit;
 if(missed&(missed-1))throw Error("two sources");
 bad+=+!!missed;common+=pop(Q&hit)
 }
 log("K",n+"-"+mask,bad<=n,[bad,common])
}
function pop(u){let z=0;for(;u;u&=u-1)z++;return z}
for(let N=9;N<=128;N++){
 let m=Math.floor((N-1)/2),a=N-m-1;
 let [ok,v,L,h]=profile(N,m,a);
 let fixed=Math.floor(2*N/5)+8+Math.floor((2*N-1-m)/64);
 if((!ok||fixed>L)&&N>=61)throw Error("threshold");
 log("budget",N,ok,[m,a,v,L,h,fixed]);
 for(let j=1;j<=m;j++){
 let b=Math.max(j,2*j-2),f=Math.max(m-j,2*(m-j)-2),H=2*N-2*b+1;
 let yes=f?H>=2*f+9:H>=5;
 if(!yes)throw Error("selection");
 log("arms",N+"-"+j,yes,[b,f,H,m,a]);
 }
}
for(let s=1;s<=100;s++){
 let N=256*s,m=128*s-1,a=127*s,c=2*s,e=4*s-1,k=64*s;
 let [ok,v,L,h]=profile(N,m,a,k,c,e);
 if(!ok)throw Error("side");
 log("side",s,ok,[N,m,a,v,L,h])
}
// Stress-test the construction after arbitrary removals of legal sizes.
// These removals need not be embeddings. The test is only for the reserved sets.
for(let seed=1;seed<=120;seed++){
 let state=seed;
 function next(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state}
 let s=seed>100?1:0,N=s?256:61+seed-1,M=2*N,m=Math.floor((N-1)/2),a=N-1-m-s;
 let k=s?64:5,u=s?m:1+next()%m, W=n=>Math.max(n,2*n-2);
 let b=s?Math.floor(1.5*m):W(u),f=W(m-u);
 let V=Array.from({length:M},(_,i)=>i);
 let T=V.map(()=>new Uint8Array(M));
 for(let x of V)for(let y=0;y<x;y++){
 let v=seed%3===0?1:seed%3===1?+(x-y<=N):next()>>>31;
 T[x][y]=v;T[y][x]=1-v
 }
 const win=(x,y)=>T[x][y],score=(x,S)=>S.reduce((v,y)=>v+win(x,y),0);
 let H=V.filter(x=>score(x,V)>=b),K=[];
 for(let i=0;i<k;i++){
 let best=Infinity,p;
 for(let x of H){let t=score(x,H);if(t<best){best=t;p=x}}
 K.push(p);H.splice(H.indexOf(p),1)
 }
 let r,I,miss,loss=Infinity;
 for(let z of K){
 let J=K.filter(y=>win(y,z)),bad=V.filter(x=>win(z,x)&&J.reduce((t,y)=>t+win(y,x),0)<=s);
 if(J.length+bad.length<loss){loss=J.length+bad.length;r=z;I=J;miss=bad}
 }
 let O=V.filter(x=>win(r,x)),F=V.filter(x=>win(x,r)&&!K.includes(x));
 if(O.length<b||F.length<f)throw Error("pool");
 let used=new Set([r,...O.slice(0,u),...F.slice(0,m-u)]),U=V.filter(x=>win(x,r)&&!used.has(x));
 let R=new Set(I),G=U.filter(x=>score(x,U)>=s),bad=U.filter(x=>!G.includes(x));
 for(let i=0;i<6&&G.length;i++){
  let best=-1,p;
  for(let x of G){let q=score(x,G);if(q>best){p=x;best=q}}
  R.add(p);
  if(s)R.add(U.find(x=>win(p,x)));
  G=G.filter(x=>win(x,p))
 }
 let remove=new Set([...used,...R,...miss,...G,...bad]);
 let Z=V.filter(x=>!remove.has(x));
 let Y=[...R].filter(y=>win(y,r)&&score(y,[...R])>=s);
 if(Z.length<W(a)||!Z.every(x=>Y.some(y=>win(y,x))))throw Error("uncovered "+seed);
 log("reserve",seed,true,[N,k,u,Z.length,W(a),Y.length])
}
return counts
}

run(line=>console.log(line));
